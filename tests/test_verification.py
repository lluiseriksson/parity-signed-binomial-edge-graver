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


def test_negative_control_nonminimal_path_excluded_from_gb():
    """Adversarial control: a non-minimal path binomial is NEVER in any reduced Grobner basis."""
    # In K_3 (0-1-2-0), the odd (0,1)-walk (0,2,1,0,1) has interior {2} -> (x0*x1 - y0*y1)*x2,
    # which is strictly divisible by the edge generator x0*x1 - y0*y1 (empty interior).
    x0, x1, x2, y0, y1, y2 = sp.symbols("x0 x1 x2 y0 y1 y2")
    vars_all = [x0, x1, x2, y0, y1, y2]
    gens = [x0 * x1 - y0 * y1, x1 * x2 - y1 * y2, x2 * x0 - y2 * y0]
    non_minimal = sp.Poly((x0 * x1 - y0 * y1) * x2, *vars_all, domain=sp.QQ)
    # Even under the {1,2,4}-weight vector targeted at (0,1,int={2}), it cannot appear in G_{>_w}!
    wt = (2, 2, 1, 1, 1, 4)

    def w_order(monom):
        return (sum(a * b for a, b in zip(monom, wt)), monom)

    G = sp.groebner(gens, *vars_all, order=w_order, domain=sp.QQ)
    G_set = {sp.Poly(p.as_expr(), *vars_all, domain=sp.QQ) for p in G.polys}
    assert non_minimal not in G_set
    assert sp.Poly(x0 * x1 - y0 * y1, *vars_all, domain=sp.QQ) in G_set


def test_negative_control_wrong_parity_not_in_ideal():
    """Adversarial control: on balanced K_2 with sigma=-1, x0*y1 - y0*x1 is NOT in I_{K_2}."""
    vis, _ = vzf.swap_components_signed(2, [(0, 1, -1)], (1, 1))
    # u = x0*y1 has a=(1,0); v = y0*x1 has a=(0,1)
    assert vis[(1, 0)] != vis[(0, 1)]
    # Whereas x0*x1 - y0*y1 IS in I_{K_2}: a=(1,1) vs a=(0,0)
    assert vis[(1, 1)] == vis[(0, 0)]


def test_negative_control_insufficient_interior_weight_fails():
    """
    Adversarial control: replacing w(t_bar)=4 with w(t_bar)=2 breaks the universal weight
    dominance bound (w(t_bar)-w(t)=1 < 2 endpoint drop), failing to realize (x3^2-y3^2)*x0*x1*x2 on paw4!
    """
    x0, x1, x2, x3, y0, y1, y2, y3 = sp.symbols("x0 x1 x2 x3 y0 y1 y2 y3")
    vars_all = [x0, x1, x2, x3, y0, y1, y2, y3]
    # paw4: triangle 0-1-2, pendant edge 2-3
    gens = [x0 * x1 - y0 * y1, x1 * x2 - y1 * y2, x2 * x0 - y2 * y0, x2 * x3 - y2 * y3]
    target = sp.Poly((x3 ** 2 - y3 ** 2) * x0 * x1 * x2, *vars_all, domain=sp.QQ)
    # Insufficient weight w(y0)=w(y1)=w(y2)=2 (instead of 4), while w(x3)=2, w(y3)=1:
    # Then x2*x3 has weight 1+2=3 == y2*y3 (2+1=3), and lex breaks x2*x3 > y2*y3, reducing target!
    wt_bad = (1, 1, 1, 2, 2, 2, 2, 1)

    def w_bad(monom):
        return (sum(a * b for a, b in zip(monom, wt_bad)), monom)

    G_bad = sp.groebner(gens, *vars_all, order=w_bad, domain=sp.QQ)
    G_bad_set = {sp.Poly(p.as_expr(), *vars_all, domain=sp.QQ) for p in G_bad.polys}
    assert target not in G_bad_set

    # Restoring w(y0)=w(y1)=w(y2)=4 immediately realizes target in G_{>_w}!
    wt_good = (1, 1, 1, 2, 4, 4, 4, 1)

    def w_good(monom):
        return (sum(a * b for a, b in zip(monom, wt_good)), monom)

    G_good = sp.groebner(gens, *vars_all, order=w_good, domain=sp.QQ)
    G_good_set = {sp.Poly(p.as_expr(), *vars_all, domain=sp.QQ) for p in G_good.polys}
    assert target in G_good_set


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
