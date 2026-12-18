#!/usr/bin/env python3
"""
Exact zero-float verification suite for:
  Universal Grobner and Graver Bases of Parity and Signed Binomial Edge Ideals:
  Resolution of the Badiane-Burke-Skoldberg Conjecture (Lluis Eriksson, 2026).

Uses ONLY exact integer arithmetic and exact SymPy domains (QQ, GF(2)).
Self-audits its own AST for (0 float literals, 0 float/round calls, 0 float imports).
"""
import ast
import json
import os
from collections import deque
from itertools import combinations, permutations, product

import sympy as sp


# =============================================================================
# 0. Self AST Audit: strictly (0, 0, 0)
# =============================================================================
def ast_audit(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random"}
    banned_funcs = {"float", "round"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_funcs:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1
    return (float_lits, float_calls, float_imports)


# =============================================================================
# 1. Exact Signed-Graph Primitives & Swap-Graph Fiber Engine
# =============================================================================
def signed_components_and_balance(n, signed_edges, subset):
    """Return list of (comp_vertices, is_balanced, eps_dict) for G[subset]."""
    sub = set(subset)
    adj = {v: [] for v in sub}
    for u, v, s in signed_edges:
        if u in sub and v in sub:
            adj[u].append((v, s))
            adj[v].append((u, s))
    seen = set()
    out = []
    for start in sorted(sub):
        if start in seen:
            continue
        eps = {start: 1}
        q = deque([start])
        seen.add(start)
        comp = [start]
        balanced = True
        while q:
            u = q.popleft()
            for w, s in adj[u]:
                expected = eps[u] * s
                if w not in eps:
                    eps[w] = expected
                    seen.add(w)
                    q.append(w)
                    comp.append(w)
                else:
                    if eps[w] != expected:
                        balanced = False
        out.append((sorted(comp), balanced, eps if balanced else None))
    return out


def swap_components_signed(n, signed_edges, multideg):
    """Exact BFS on the swap graph of I_{G,sigma} at multidegree `multideg`."""
    ranges = [range(d + 1) for d in multideg]
    all_states = list(product(*ranges))
    visited = {}
    comps = []
    cid = 0
    for st in all_states:
        if st in visited:
            continue
        q = deque([st])
        visited[st] = cid
        comp = [st]
        while q:
            cur = q.popleft()
            for u, v, s in signed_edges:
                if s == -1:
                    if cur[u] >= 1 and cur[v] >= 1:
                        nxt = list(cur); nxt[u] -= 1; nxt[v] -= 1; nxt = tuple(nxt)
                        if nxt not in visited:
                            visited[nxt] = cid; q.append(nxt); comp.append(nxt)
                    if multideg[u] - cur[u] >= 1 and multideg[v] - cur[v] >= 1:
                        nxt = list(cur); nxt[u] += 1; nxt[v] += 1; nxt = tuple(nxt)
                        if nxt not in visited:
                            visited[nxt] = cid; q.append(nxt); comp.append(nxt)
                else:
                    if cur[u] >= 1 and multideg[v] - cur[v] >= 1:
                        nxt = list(cur); nxt[u] -= 1; nxt[v] += 1; nxt = tuple(nxt)
                        if nxt not in visited:
                            visited[nxt] = cid; q.append(nxt); comp.append(nxt)
                    if multideg[u] - cur[u] >= 1 and cur[v] >= 1:
                        nxt = list(cur); nxt[u] += 1; nxt[v] -= 1; nxt = tuple(nxt)
                        if nxt not in visited:
                            visited[nxt] = cid; q.append(nxt); comp.append(nxt)
        comps.append(comp)
        cid += 1
    return visited, comps


def theorem1_fiber_signature(n, signed_edges, multideg, a_vec):
    """Theoretical invariant from Theorem 1 for monomial x^a y^(d-a)."""
    supp = [v for v in range(n) if multideg[v] >= 1]
    comp_info = signed_components_and_balance(n, signed_edges, supp)
    sig = []
    for comp, balanced, eps in comp_info:
        if balanced:
            val = sum(a_vec[w] if eps[w] == 1 else (multideg[w] - a_vec[w]) for w in comp)
            sig.append(("B", val))
        else:
            val = sum(a_vec[w] for w in comp) % 2
            sig.append(("U", val))
    return tuple(sig)


def theorem1_hilbert_dim(n, signed_edges, multideg):
    supp = [v for v in range(n) if multideg[v] >= 1]
    comp_info = signed_components_and_balance(n, signed_edges, supp)
    dim = 1
    for comp, balanced, _ in comp_info:
        if balanced:
            dim *= 1 + sum(multideg[w] for w in comp)
        else:
            dim *= 2
    return dim


def verify_theorem1():
    """Verify Theorem 1 & Corollary 1 exactly across balanced, unbalanced, and disconnected signed graphs."""
    cases = [
        ("K3_parity", 3, [(0, 1, -1), (1, 2, -1), (2, 0, -1)], [(1, 1, 1), (2, 1, 1), (2, 2, 1)]),
        ("paw4_parity", 4, [(0, 1, -1), (1, 2, -1), (2, 0, -1), (2, 3, -1)], [(1, 1, 1, 1), (2, 1, 1, 1), (1, 1, 0, 2)]),
        ("C4_parity_bal", 4, [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 0, -1)], [(1, 1, 1, 1), (2, 1, 1, 1)]),
        ("C4_unbal_1neg", 4, [(0, 1, -1), (1, 2, 1), (2, 3, 1), (3, 0, 1)], [(1, 1, 1, 1), (2, 1, 1, 1), (1, 0, 1, 2)]),
        ("K4_mixed", 4, [(0, 1, -1), (1, 2, 1), (2, 3, -1), (3, 0, 1), (0, 2, -1), (1, 3, 1)], [(1, 1, 1, 1), (2, 1, 0, 2)]),
        ("C5_parity", 5, [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 4, -1), (4, 0, -1)], [(1, 1, 1, 1, 1), (2, 1, 1, 1, 1)]),
        ("disconn_K3_K2", 5, [(0, 1, -1), (1, 2, -1), (2, 0, -1), (3, 4, 1)], [(1, 1, 1, 1, 1), (2, 1, 1, 2, 1)]),
    ]
    checked = 0
    for name, n, se, mds in cases:
        for d in mds:
            vis, comps = swap_components_signed(n, se, d)
            by_sig = {}
            for st in vis:
                s = theorem1_fiber_signature(n, se, d, st)
                by_sig.setdefault(s, set()).add(st)
            comp_sets = {frozenset(c) for c in comps}
            sig_sets = {frozenset(v) for v in by_sig.values()}
            assert comp_sets == sig_sets, f"Theorem 1 fiber mismatch on {name} d={d}"
            pred_dim = theorem1_hilbert_dim(n, se, d)
            assert len(comps) == pred_dim, f"Corollary 1 Hilbert dim mismatch on {name} d={d}: {len(comps)} vs {pred_dim}"
            checked += 1
    return {"theorem1_cases_verified": checked, "status": "PASS"}


# =============================================================================
# 2. Minimal Signed-Path Signatures & Theorem 2 ({1,2,4}-Weight GB + Graver)
# =============================================================================
def minimal_signed_path_signatures(n, signed_edges):
    """
    Return all canonical minimal-path signatures (i, j, sg, frozenset(int_verts))
    with 0 <= i <= j < n, sg in {-1, +1}, excluding (i == j and sg == +1).
    """
    adj = [[] for _ in range(n)]
    for u, v, s in signed_edges:
        adj[u].append((v, s))
        adj[v].append((u, s))

    def has_walk_sign(i, j, allowed, target_sign):
        if i not in allowed or j not in allowed:
            return False
        vis = set()
        q = deque()
        for w, s in adj[i]:
            if w in allowed:
                if w == j and s == target_sign:
                    return True
                if (w, s) not in vis:
                    vis.add((w, s))
                    q.append((w, s))
        while q:
            u, cur_s = q.popleft()
            for w, s in adj[u]:
                if w in allowed:
                    ns = cur_s * s
                    if w == j and ns == target_sign:
                        return True
                    if (w, ns) not in vis:
                        vis.add((w, ns))
                        q.append((w, ns))
        return False

    res = []
    for i in range(n):
        for j in range(i, n):
            for sg in (1, -1):
                if i == j and sg == 1:
                    continue
                others = [v for v in range(n) if v != i and v != j]
                good = []
                for sz in range(len(others) + 1):
                    for sub in combinations(others, sz):
                        sset = frozenset(sub)
                        if any(g.issubset(sset) for g in good):
                            continue
                        if has_walk_sign(i, j, sset | {i, j}, sg):
                            good.append(sset)
                for g in good:
                    res.append((i, j, sg, g))
    return res


def build_S_binomials(n, sigs):
    """Return set of (u_exps, v_exps) in Z^{2n} x Z^{2n} (both orientations u-v and v-u)."""
    bins = set()
    for i, j, sg, intv in sigs:
        int_list = sorted(intv)
        for choices in product((0, 1), repeat=len(int_list)):
            base = [0] * (2 * n)
            for idx, v in enumerate(int_list):
                base[v + choices[idx] * n] += 1
            u = list(base)
            v = list(base)
            if sg == -1:
                u[i] += 1; u[j] += 1
                v[n + i] += 1; v[n + j] += 1
            else:
                u[i] += 1; u[n + j] += 1
                v[n + i] += 1; v[j] += 1
            bins.add((tuple(u), tuple(v)))
            bins.add((tuple(v), tuple(u)))
    return bins


def verify_theorem2_weight_gb():
    """
    Verify Theorem 2 directly via exact SymPy reduced Grobner bases over BOTH QQ and GF(2)
    using the sharp universal {1, 2, 3}-weight monomial order w_{pi, u, v} for EVERY element of S(I_{G,sigma}).
    """
    graphs = [
        ("paw4_parity", 4, [(0, 1, -1), (1, 2, -1), (2, 0, -1), (2, 3, -1)]),
        ("K4_minus_e_parity", 4, [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 0, -1), (0, 2, -1)]),
        ("C4_parity", 4, [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 0, -1)]),
        ("C4_unbal_1neg", 4, [(0, 1, -1), (1, 2, 1), (2, 3, 1), (3, 0, 1)]),
        ("paw4_mixed_bal", 4, [(0, 1, -1), (1, 2, -1), (2, 0, 1), (2, 3, -1)]),
        ("K4_mixed", 4, [(0, 1, -1), (1, 2, 1), (2, 3, -1), (3, 0, 1), (0, 2, -1), (1, 3, 1)]),
        ("K4_minus_e_signed_deg5", 4, [(0, 1, -1), (1, 2, 1), (2, 0, 1), (3, 0, 1), (3, 1, -1)]),
        ("C5_parity", 5, [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 4, -1), (4, 0, -1)]),
        ("bowtie5_parity", 5, [(0, 1, -1), (1, 2, -1), (2, 0, -1), (2, 3, -1), (3, 4, -1), (4, 2, -1)]),
        ("bowtie5_mixed", 5, [(0, 1, -1), (1, 2, 1), (2, 0, 1), (2, 3, -1), (3, 4, -1), (4, 2, -1)]),
    ]
    summary = {}
    for name, n, se in graphs:
        xs = sp.symbols(f"x0:{n}")
        ys = sp.symbols(f"y0:{n}")
        vars_all = list(xs) + list(ys)
        gens = [
            xs[u] * xs[v] - ys[u] * ys[v] if s == -1 else xs[u] * ys[v] - ys[u] * xs[v]
            for u, v, s in se
        ]
        sigs = minimal_signed_path_signatures(n, se)
        checked_qq = 0
        checked_gf2 = 0
        for i, j, sg, intv in sigs:
            int_list = sorted(intv)
            for choices in product((0, 1), repeat=len(int_list)):
                for flip in (0, 1):
                    t_prod = sp.Integer(1)
                    w = [1] * (2 * n)
                    for idx, v in enumerate(int_list):
                        if choices[idx] == 0:
                            t_prod *= xs[v]
                            w[v] = 1; w[n + v] = 3
                        else:
                            t_prod *= ys[v]
                            w[n + v] = 1; w[v] = 3
                    if sg == -1:
                        if flip == 0:
                            f = sp.expand((xs[i] * xs[j] - ys[i] * ys[j]) * t_prod)
                            w[i] = 2; w[j] = 2; w[n + i] = 1; w[n + j] = 1
                        else:
                            f = sp.expand((ys[i] * ys[j] - xs[i] * xs[j]) * t_prod)
                            w[n + i] = 2; w[n + j] = 2; w[i] = 1; w[j] = 1
                    else:
                        if flip == 0:
                            f = sp.expand((xs[i] * ys[j] - ys[i] * xs[j]) * t_prod)
                            w[i] = 2; w[n + j] = 2; w[n + i] = 1; w[j] = 1
                        else:
                            f = sp.expand((ys[i] * xs[j] - xs[i] * ys[j]) * t_prod)
                            w[n + i] = 2; w[j] = 2; w[i] = 1; w[n + j] = 1
                    w_tuple = tuple(w)

                    def w_order(monom, wt=w_tuple):
                        return (sum(a * b for a, b in zip(monom, wt)), monom)

                    G_qq = sp.groebner(gens, *vars_all, order=w_order, domain=sp.QQ)
                    G_qq_set = {frozenset(p.as_dict().items()) for p in G_qq.polys}
                    f_qq = frozenset(sp.Poly(f, *vars_all, domain=sp.QQ).as_dict().items())
                    assert f_qq in G_qq_set, f"QQ GB fail on {name}"
                    checked_qq += 1

                    if flip == 0:
                        G_f2 = sp.groebner(gens, *vars_all, order=w_order, domain=sp.GF(2))
                        G_f2_set = {
                            frozenset((k, int(v) % 2) for k, v in p.as_dict().items() if int(v) % 2 != 0)
                            for p in G_f2.polys
                        }
                        f_f2 = frozenset(
                            (k, int(v) % 2)
                            for k, v in sp.Poly(f, *vars_all, domain=sp.ZZ).as_dict().items()
                            if int(v) % 2 != 0
                        )
                        assert f_f2 in G_f2_set, f"GF(2) GB fail on {name}"
                        checked_gf2 += 1
        max_deg = max((2 + len(g) for _, _, _, g in sigs), default=0)
        summary[name] = {
            "n": n,
            "m": len(se),
            "signatures": len(sigs),
            "S_size_char_ne_2": checked_qq,
            "S_size_char_2": checked_gf2,
            "max_deg": max_deg,
        }
    return summary


def verify_theorem2_exact_graver_equality():
    """
    Independently compute ALL primitive binomials up to degree n+1 (all multidegrees
    with total degree <= n+1 and d_i <= 2) on four 4-vertex signed/parity graphs,
    verifying exact set equality Gr(I_{G,sigma}) == S(I_{G,sigma}).
    """
    cases = [
        ("paw4_parity", 4, [(0, 1, -1), (1, 2, -1), (2, 0, -1), (2, 3, -1)]),
        ("K4_minus_e_parity", 4, [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 0, -1), (0, 2, -1)]),
        ("C4_unbal_1neg", 4, [(0, 1, -1), (1, 2, 1), (2, 3, 1), (3, 0, 1)]),
        ("K4_minus_e_signed_deg5", 4, [(0, 1, -1), (1, 2, 1), (2, 0, 1), (3, 0, 1), (3, 1, -1)]),
    ]
    out = {}
    for name, n, se in cases:
        sigs = minimal_signed_path_signatures(n, se)
        S_bins = build_S_binomials(n, sigs)
        cache = {}

        def in_ideal(u, v):
            d = tuple(u[k] + u[n + k] for k in range(n))
            if d != tuple(v[k] + v[n + k] for k in range(n)):
                return False
            if d not in cache:
                cache[d] = swap_components_signed(n, se, d)[0]
            return cache[d][u[:n]] == cache[d][v[:n]]

        graver = set()
        for d in product(range(3), repeat=n):
            s_d = sum(d)
            if s_d < 2 or s_d > n + 1:
                continue
            vis, comps = swap_components_signed(n, se, d)
            cache[d] = vis
            for comp in comps:
                if len(comp) < 2:
                    continue
                for a in comp:
                    for b in comp:
                        if a == b:
                            continue
                        u = a + tuple(d[k] - a[k] for k in range(n))
                        v = b + tuple(d[k] - b[k] for k in range(n))
                        choices = []
                        for k in range(n):
                            ch = []
                            for dk in range(d[k] + 1):
                                for ax in range(max(0, dk - u[n + k]), min(dk, u[k]) + 1):
                                    for bx in range(max(0, dk - v[n + k]), min(dk, v[k]) + 1):
                                        ch.append((ax, dk - ax, bx, dk - bx))
                            choices.append(ch)
                        prim = True
                        for sub in product(*choices):
                            su = tuple(t[0] for t in sub) + tuple(t[1] for t in sub)
                            sv = tuple(t[2] for t in sub) + tuple(t[3] for t in sub)
                            if su == sv or (su == u and sv == v):
                                continue
                            if in_ideal(su, sv):
                                prim = False
                                break
                        if prim:
                            graver.add((u, v))
        assert graver == S_bins, f"Graver != S on {name}: |Gr|={len(graver)}, |S|={len(S_bins)}"
        out[name] = {"Gr_size": len(graver), "S_size": len(S_bins), "exact_match": True}
    return out


# =============================================================================
# 3. Theorem 3 Exhaustive Census of Connected Graphs on n = 3, 4, 5, 6
# =============================================================================
def enumerate_nonisomorphic_connected_graphs(n):
    """Exact pure-integer enumeration of all non-isomorphic connected simple graphs on n <= 6."""
    all_edges = list(combinations(range(n), 2))
    m_all = len(all_edges)
    seen_canon = set()
    graphs = []

    def is_connected(edges):
        if n <= 1:
            return True
        adj = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v); adj[v].append(u)
        vis = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in vis:
                    vis.add(w); q.append(w)
        return len(vis) == n

    def canonical_form(edges):
        deg = [0] * n
        for u, v in edges:
            deg[u] += 1; deg[v] += 1
        by_deg = {}
        for v in range(n):
            by_deg.setdefault(deg[v], []).append(v)
        groups = [by_deg[k] for k in sorted(by_deg)]
        best = None
        es_set = set(edges)
        for perm_groups in product(*(permutations(g) for g in groups)):
            flat = [v for g in perm_groups for v in g]
            mapped = []
            for a in range(n):
                for b in range(a + 1, n):
                    u, v = flat[a], flat[b]
                    if (u, v) in es_set or (v, u) in es_set:
                        mapped.append((a, b))
            t = tuple(mapped)
            if best is None or t < best:
                best = t
        return best

    for m in range(n - 1, m_all + 1):
        for edges in combinations(all_edges, m):
            if not is_connected(edges):
                continue
            cf = canonical_form(edges)
            if cf not in seen_canon:
                seen_canon.add(cf)
                graphs.append(list(cf))
    return graphs


def is_odd_tadpole(n, edges):
    """Check if connected graph (n, edges) is isomorphic to L_{2k+1, ell} with 2k+1+ell = n."""
    if len(edges) != n:
        return False
    deg = [0] * n
    adj = [[] for _ in range(n)]
    for u, v in edges:
        deg[u] += 1; deg[v] += 1
        adj[u].append(v); adj[v].append(u)
    degs = sorted(deg)
    if degs == [2] * n:
        return (n % 2 == 1)
    if degs != [1] + [2] * (n - 2) + [3]:
        return False
    cur_deg = list(deg)
    rem = set(range(n))
    while True:
        leaves = [v for v in rem if cur_deg[v] == 1]
        if not leaves:
            break
        v = leaves[0]
        rem.remove(v)
        for w in adj[v]:
            if w in rem:
                cur_deg[w] -= 1
    return (len(rem) >= 3) and (len(rem) % 2 == 1)


def verify_theorem3_census():
    """Verify exact classification of max_deg == n+1 parity graphs across ALL connected graphs n=3..6."""
    expected_conn = {3: 2, 4: 6, 5: 21, 6: 112}
    census = {}
    for n in range(3, 7):
        graphs = enumerate_nonisomorphic_connected_graphs(n)
        assert len(graphs) == expected_conn[n], f"Connected graph count mismatch at n={n}: {len(graphs)}"
        extremal = []
        for edges in graphs:
            adj = [[] for _ in range(n)]
            for u, v in edges:
                adj[u].append(v); adj[v].append(u)

            def has_odd_closed(i, allowed):
                if i not in allowed:
                    return False
                vis = set()
                q = deque()
                for w in adj[i]:
                    if w in allowed:
                        if (w, 1) not in vis:
                            vis.add((w, 1)); q.append((w, 1))
                while q:
                    u, p = q.popleft()
                    for w in adj[u]:
                        if w in allowed:
                            np_ = 1 - p
                            if w == i and np_ == 1:
                                return True
                            if (w, np_) not in vis:
                                vis.add((w, np_)); q.append((w, np_))
                return False

            all_v = set(range(n))
            hit = False
            for i in range(n):
                if has_odd_closed(i, all_v) and all(
                    not has_odd_closed(i, all_v - {k}) for k in range(n) if k != i
                ):
                    hit = True
                    break
            tad = is_odd_tadpole(n, edges)
            assert hit == tad, f"Theorem 3 mismatch at n={n}, edges={edges}: hit={hit}, tad={tad}"
            if hit:
                extremal.append(edges)
        assert len(extremal) == (n - 1) // 2, f"Count mismatch at n={n}: {len(extremal)}"
        census[str(n)] = {
            "total_connected": len(graphs),
            "extremal_deg_n_plus_1": len(extremal),
            "formula_floor_n_minus_1_over_2": (n - 1) // 2,
        }
    return census


# =============================================================================
# 4. Theorem 4 Exact Closed-Form Cardinality Verification
# =============================================================================
def verify_theorem4_families():
    results = {}

    def exact_counts(n, edges):
        sigs = minimal_signed_path_signatures(n, [(u, v, -1) for u, v in edges])
        gr_size = sum(2 * (2 ** len(g)) for _, _, _, g in sigs)
        max_deg = max((2 + len(g) for _, _, _, g in sigs), default=0)
        return len(sigs), gr_size, max_deg

    kn_tab = {}
    for n in range(2, 7):
        es = list(combinations(range(n), 2))
        nsig, ngr, md = exact_counts(n, es)
        formula = n * (n - 1) * (6 * n - 11)
        assert ngr == formula, f"K_{n}: {ngr} != {formula}"
        kn_tab[str(n)] = {"sigs": nsig, "Gr_size": ngr, "formula": formula, "max_deg": md}
    results["K_n"] = kn_tab

    pn_tab = {}
    for n in range(2, 8):
        es = [(i, i + 1) for i in range(n - 1)]
        nsig, ngr, md = exact_counts(n, es)
        formula = 2 * (2 ** n - n - 1)
        assert ngr == formula and md == n, f"P_{n}: {ngr} vs {formula}, md={md}"
        pn_tab[str(n)] = {"sigs": nsig, "Gr_size": ngr, "formula": formula, "max_deg": md}
    results["P_n"] = pn_tab

    kpq_tab = {}
    for p in range(1, 5):
        for q in range(p, 5):
            es = [(i, p + j) for i in range(p) for j in range(q)]
            nsig, ngr, md = exact_counts(p + q, es)
            formula = 2 * p * q * (p + q - 1)
            assert ngr == formula, f"K_{{{p},{q}}}: {ngr} != {formula}"
            kpq_tab[f"{p},{q}"] = {"sigs": nsig, "Gr_size": ngr, "formula": formula, "max_deg": md}
    results["K_pq"] = kpq_tab

    ceven_tab = {}
    for m in range(2, 5):
        n = 2 * m
        es = [(i, (i + 1) % n) for i in range(n)]
        nsig, ngr, md = exact_counts(n, es)
        formula = 4 * m * (2 ** (2 * m - 2) - 1)
        assert ngr == formula and md == n - 1, f"C_{n}: {ngr} != {formula}"
        ceven_tab[str(n)] = {"sigs": nsig, "Gr_size": ngr, "formula": formula, "max_deg": md}
    results["C_even"] = ceven_tab

    codd_tab = {}
    for m in range(1, 4):
        n = 2 * m + 1
        es = [(i, (i + 1) % n) for i in range(n)]
        nsig, ngr, md = exact_counts(n, es)
        formula = 2 * n * (2 ** n - 1)
        assert nsig == n * n and ngr == formula and md == n + 1, f"C_{n}: {ngr} != {formula}"
        codd_tab[str(n)] = {"sigs": nsig, "Gr_size": ngr, "formula": formula, "max_deg": md}
    results["C_odd"] = codd_tab

    lol_tab = {}
    for c in (3, 5):
        for ell in range(0, 5):
            n = c + ell
            es = [(i, (i + 1) % c) for i in range(c)] + [
                (0 if t == 0 else c - 1 + t, c + t) for t in range(ell)
            ]
            nsig, ngr, md = exact_counts(n, es)
            formula = (ell + 5) * (2 ** (c + ell)) + (2 * c - 5) * (2 ** c) - 4 * (2 ** ell) - 2 * (c + ell) + 4
            assert nsig == n * n and ngr == formula and md == n + 1, f"L_{{{c},{ell}}}: {ngr} != {formula}"
            lol_tab[f"{c},{ell}"] = {"n": n, "sigs": nsig, "Gr_size": ngr, "formula": formula, "max_deg": md}
    results["L_c_ell"] = lol_tab

    unicyclic_extra = [
        ("bull5", 5, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]),
        ("net6", 6, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]),
        ("C3_star2_5", 5, [(0, 1), (1, 2), (2, 0), (0, 3), (0, 4)]),
        ("C3_fork6", 6, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (3, 5)]),
        ("C5_2leaves7", 7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (2, 6)]),
    ]
    uni_tab = {}
    for name, n, es in unicyclic_extra:
        nsig, ngr, md = exact_counts(n, es)
        assert nsig == n * n, f"Unicyclic n^2 fail on {name}: {nsig} != {n*n}"
        uni_tab[name] = {"n": n, "sigs": nsig, "n_sq": n * n, "Gr_size": ngr, "max_deg": md}
    results["unicyclic_extra"] = uni_tab

    # Same-order balanced vs unbalanced signed n-cycles (n = 3..6)
    signed_cyc_tab = {}
    for n in range(3, 7):
        se_bal = [(i, (i + 1) % n, 1) for i in range(n)]
        se_unbal = [(0, 1, -1)] + [(i, (i + 1) % n, 1) for i in range(1, n)]
        sigs_b = minimal_signed_path_signatures(n, se_bal)
        sigs_u = minimal_signed_path_signatures(n, se_unbal)
        gr_b = sum(2 * (2 ** len(g)) for _, _, _, g in sigs_b)
        gr_u = sum(2 * (2 ** len(g)) for _, _, _, g in sigs_u)
        assert gr_b == 2 * n * (2 ** (n - 2) - 1), f"Balanced signed C_{n}: {gr_b}"
        assert gr_u == 2 * n * (2 ** n - 1), f"Unbalanced signed C_{n}: {gr_u}"
        signed_cyc_tab[str(n)] = {"bal_Gr_size": gr_b, "unbal_Gr_size": gr_u}
    results["signed_cycles"] = signed_cyc_tab
    return results


def main():
    this_file = os.path.abspath(__file__)
    audit = ast_audit(this_file)
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"

    res = {
        "ast_audit": list(audit),
        "theorem1": verify_theorem1(),
        "theorem2_weight_gb": verify_theorem2_weight_gb(),
        "theorem2_exact_graver": verify_theorem2_exact_graver_equality(),
        "theorem3_census": verify_theorem3_census(),
        "theorem4_families": verify_theorem4_families(),
    }
    out_path = os.path.join(os.path.dirname(this_file), "results.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(res, f, indent=2, sort_keys=True)
        f.write("\n")

    print(f"AST_AUDIT={audit}")
    print(f"THEOREM1_PASS ({res['theorem1']['theorem1_cases_verified']} multidegree fibers)")
    print(f"THEOREM2_WEIGHT_GB_PASS ({len(res['theorem2_weight_gb'])} signed/parity graphs, QQ & GF(2))")
    print(f"THEOREM2_EXACT_GRAVER_PASS ({len(res['theorem2_exact_graver'])} full Gr==S degree<=n+1 censuses)")
    print("THEOREM3_CENSUS_PASS (141 non-isomorphic connected graphs n=3..6)")
    print("THEOREM4_FAMILIES_PASS (K_n, P_n, K_{p,q}, C_{2m}, C_{2m+1}, L_{c,ell}, unicyclic n^2)")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
