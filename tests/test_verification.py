"""
Pytest verification suite with adversarial negative controls for:
  Universal Grobner and Graver Bases of Parity and Signed Binomial Edge Ideals.
"""
import json
import os
import subprocess
import sys

import sympy as sp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float():
    audit = vzf.ast_audit(os.path.join(REPO_ROOT, "verify", "verify_zero_float.py"))
    assert audit == (0, 0, 0)


def test_results_json_present_and_consistent():
    path = os.path.join(REPO_ROOT, "verify", "results.json")
    assert os.path.exists(path)
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    assert data["ast_audit"] == [0, 0, 0]
    assert data["theorem1"]["status"] == "PASS"
    assert data["theorem2_weight_gb"]["paw4_parity"]["S_size_char_ne_2"] == 92
    assert data["theorem2_weight_gb"]["paw4_parity"]["S_size_char_2"] == 46
    assert data["theorem2_weight_gb"]["K4_minus_e_signed_deg5"]["max_deg"] == 5
    assert data["theorem3_census"]["6"]["total_connected"] == 112
    assert data["theorem3_census"]["6"]["extremal_deg_n_plus_1"] == 2
    assert data["theorem4_families"]["K_pq"]["4,4"]["Gr_size"] == 224
    assert data["theorem4_families"]["K_n"]["6"]["Gr_size"] == 750
    assert data["theorem4_families"]["C_odd"]["7"]["Gr_size"] == 1778


def test_hp_check_passes():
    proc = subprocess.run(
        [sys.executable, os.path.join(REPO_ROOT, "verify", "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in proc.stdout


def test_negative_control_nonminimal_interior_excluded_from_gb():
    """
    Adversarial control: a walk whose interior strictly contains a same-sign interior
    never produces a reduced Grobner basis element (note that nonminimal walks sharing
    the exact same interior as a minimal walk, such as (0,1,0,1) on K_2, still produce
    the minimal walk's binomial).
    """
    # In parity K_3 (0-1-2-0), the odd (0,1)-walk (0,2,0,1) has length 3 and interior {2},
    # giving (x0*x1 - y0*y1)*x2, which is strictly divisible by the edge x0*x1 - y0*y1 (empty interior).
    x0, x1, x2, y0, y1, y2 = sp.symbols("x0 x1 x2 y0 y1 y2")
    vars_all = [x0, x1, x2, y0, y1, y2]
    gens = [x0 * x1 - y0 * y1, x1 * x2 - y1 * y2, x2 * x0 - y2 * y0]
    non_minimal = sp.Poly((x0 * x1 - y0 * y1) * x2, *vars_all, domain=sp.QQ)
    # Even under the sharp {1,2,3}-weight vector targeted at (0,1,int={2}), it cannot appear in G_{>_w}.
    wt = (2, 2, 1, 1, 1, 3)

    def w_order(monom):
        return (sum(a * b for a, b in zip(monom, wt)), monom)

    G = sp.groebner(gens, *vars_all, order=w_order, domain=sp.QQ)
    G_set = {frozenset(p.as_dict().items()) for p in G.polys}
    assert frozenset(non_minimal.as_dict().items()) not in G_set
    assert frozenset(sp.Poly(x0 * x1 - y0 * y1, *vars_all, domain=sp.QQ).as_dict().items()) in G_set


def test_negative_control_wrong_parity_not_in_ideal():
    """Adversarial control: on balanced K_2 with sigma=-1, x0*y1 - y0*x1 is NOT in I_{K_2}."""
    vis, _ = vzf.swap_components_signed(2, [(0, 1, -1)], (1, 1))
    assert vis[(1, 0)] != vis[(0, 1)]
    assert vis[(1, 1)] == vis[(0, 0)]


def test_negative_control_sharp_interior_weight_3_vs_2():
    """
    Adversarial control: w(t_bar) = 2 fails under lex tie-breaking on both P_3 and paw4 (L_{3,1}),
    whereas the sharp minimal integer w(t_bar) = 3 succeeds on both.
    """
    # 1. Minimal counterexample on P_3 (0-1-2): f = (x0*y2 - y0*x2)*x1
    x0, x1, x2, y0, y1, y2 = sp.symbols("x0 x1 x2 y0 y1 y2")
    vs3 = [x0, x1, x2, y0, y1, y2]
    gens3 = [x0 * x1 - y0 * y1, x1 * x2 - y1 * y2]
    target3 = frozenset(sp.Poly((x0 * y2 - y0 * x2) * x1, *vs3, domain=sp.QQ).as_dict().items())
    # Endpoint weights: w(x0)=2, w(y0)=1, w(y2)=2, w(x2)=1; interior: w(x1)=1, w(y1)=h
    wt3_bad = (2, 1, 1, 1, 2, 2)
    G3_bad = sp.groebner(gens3, *vs3, order=lambda m: (sum(a * b for a, b in zip(m, wt3_bad)), m), domain=sp.QQ)
    assert target3 not in {frozenset(p.as_dict().items()) for p in G3_bad.polys}

    wt3_good = (2, 1, 1, 1, 3, 2)
    G3_good = sp.groebner(gens3, *vs3, order=lambda m: (sum(a * b for a, b in zip(m, wt3_good)), m), domain=sp.QQ)
    assert target3 in {frozenset(p.as_dict().items()) for p in G3_good.polys}

    # 2. Paw4 (L_{3,1}): f = (x3^2 - y3^2)*x0*x1*x2
    x0, x1, x2, x3, y0, y1, y2, y3 = sp.symbols("x0 x1 x2 x3 y0 y1 y2 y3")
    vs4 = [x0, x1, x2, x3, y0, y1, y2, y3]
    gens4 = [x0 * x1 - y0 * y1, x1 * x2 - y1 * y2, x2 * x0 - y2 * y0, x2 * x3 - y2 * y3]
    target4 = frozenset(sp.Poly((x3 ** 2 - y3 ** 2) * x0 * x1 * x2, *vs4, domain=sp.QQ).as_dict().items())

    wt4_bad = (1, 1, 1, 2, 2, 2, 2, 1)
    G4_bad = sp.groebner(gens4, *vs4, order=lambda m: (sum(a * b for a, b in zip(m, wt4_bad)), m), domain=sp.QQ)
    assert target4 not in {frozenset(p.as_dict().items()) for p in G4_bad.polys}

    wt4_good = (1, 1, 1, 2, 3, 3, 3, 1)
    G4_good = sp.groebner(gens4, *vs4, order=lambda m: (sum(a * b for a, b in zip(m, wt4_good)), m), domain=sp.QQ)
    assert target4 in {frozenset(p.as_dict().items()) for p in G4_good.polys}


def test_negative_control_signed_chorded_graph_contrasts_parity():
    """Adversarial control: parity K4-e has max_deg=4 (< 5), while signed K4-e achieves max_deg=5."""
    par_sigs = vzf.minimal_signed_path_signatures(
        4, [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 0, -1), (0, 2, -1)]
    )
    sig_sigs = vzf.minimal_signed_path_signatures(
        4, [(0, 1, -1), (1, 2, 1), (2, 0, 1), (3, 0, 1), (3, 1, -1)]
    )
    assert max(2 + len(g) for _, _, _, g in par_sigs) == 4
    assert max(2 + len(g) for _, _, _, g in sig_sigs) == 5
