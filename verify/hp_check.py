#!/usr/bin/env python3
"""
60-digit mpmath precision check of asymptotic Graver-basis ratios and exact rational identities.
"""
import json
import os
import mpmath as mp

mp.mp.dps = 60


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base, "results.json"), "r", encoding="utf-8") as f:
        data = json.load(f)

    # 1. Exact ratio |Gr(I_{K_n})| / |Gr(J_{K_n})| = 6n - 11
    for n_str, row in data["theorem4_families"]["K_n"].items():
        n = int(n_str)
        ratio = mp.mpf(row["Gr_size"]) / mp.mpf(n * (n - 1))
        expected = mp.mpf(6 * n - 11)
        assert abs(ratio - expected) < mp.mpf("1e-50"), f"K_{n} ratio mismatch"

    # 2. Adjacent cycle ratio |Gr(I_{C_{2m+1}})| / |Gr(I_{C_{2m}})| -> 8
    for m in (10, 50, 100):
        odd_sz = mp.mpf(2 * (2 * m + 1) * (2 ** (2 * m + 1) - 1))
        even_sz = mp.mpf(4 * m * (2 ** (2 * m - 2) - 1))
        r_adj = odd_sz / even_sz
        exact_r = (
            mp.mpf(8)
            * (1 + mp.mpf(1) / (2 * m))
            * (1 - mp.power(2, -(2 * m + 1)))
            / (1 - mp.power(2, -(2 * m - 2)))
        )
        assert abs(r_adj - exact_r) < mp.mpf("1e-50")
    assert abs(r_adj - mp.mpf(8)) < mp.mpf("0.05")

    # 3. Same-order unbalanced vs balanced signed n-cycle ratio (2^n - 1)/(2^{n-2} - 1) -> 4
    n_big = 200
    r_eq = mp.mpf(2 ** n_big - 1) / mp.mpf(2 ** (n_big - 2) - 1)
    assert abs(r_eq - mp.mpf(4)) < mp.mpf("1e-50")

    # 4. Odd tadpole L_{c, ell} exact normalized ratio and asymptotic limit as c, ell -> infinity
    for c in (3, 5, 7):
        ell = 180
        exact_lol = (
            (ell + 5) * (2 ** (c + ell))
            + (2 * c - 5) * (2 ** c)
            - 4 * (2 ** ell)
            - 2 * (c + ell)
            + 4
        )
        lead = (ell + 5) * (2 ** (c + ell))
        expected_ratio = (
            mp.mpf(1)
            - mp.mpf(4) / (mp.mpf(ell + 5) * mp.power(2, c))
            + (mp.mpf(2 * c - 5) * mp.power(2, c) - mp.mpf(2 * (c + ell) - 4)) / mp.mpf(lead)
        )
        assert abs(mp.mpf(exact_lol) / mp.mpf(lead) - expected_ratio) < mp.mpf("1e-50")
    # Simultaneous large c=175, ell=175 gives relative error < 1e-50
    c_big, ell_big = 175, 175
    exact_big = (
        (ell_big + 5) * (2 ** (c_big + ell_big))
        + (2 * c_big - 5) * (2 ** c_big)
        - 4 * (2 ** ell_big)
        - 2 * (c_big + ell_big)
        + 4
    )
    lead_big = (ell_big + 5) * (2 ** (c_big + ell_big))
    assert abs(mp.mpf(exact_big) / mp.mpf(lead_big) - mp.mpf(1)) < mp.mpf("1e-50")

    # 5. Exact paw4 (L_{3,1}) reference count 92 matching Badiane-Burke-Skoldberg Example 2
    assert data["theorem2_weight_gb"]["paw4_parity"]["S_size_char_ne_2"] == 92
    assert data["theorem2_weight_gb"]["paw4_parity"]["S_size_char_2"] == 46

    print("HP_ALL_PASS (dps=60)")


if __name__ == "__main__":
    main()
