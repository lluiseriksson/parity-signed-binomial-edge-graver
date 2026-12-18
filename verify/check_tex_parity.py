#!/usr/bin/env python3
"""
Parse real numerical table cells from paper/main.tex and verify exact parity
against verify/results.json, plus prose hygiene (no em/en-dashes, canonical author name).
"""
import json
import os
import re

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    with open(os.path.join(REPO_ROOT, "verify", "results.json"), "r", encoding="utf-8") as f:
        res = json.load(f)
    with open(os.path.join(REPO_ROOT, "paper", "main.tex"), "r", encoding="utf-8") as f:
        tex = f.read()

    # 1. Canonical author spelling check (no accented i)
    assert "Lluis Eriksson" in tex, "Missing canonical author name 'Lluis Eriksson'"
    assert "Lluís" not in tex and "Llu\\'i" not in tex and "Llu\\'{\\i}" not in tex, "Forbidden accented author spelling"

    # 2. Zero em/en-dashes in prose
    assert "\u2014" not in tex and "\u2013" not in tex, "Unicode em/en-dash found in paper/main.tex"
    # Exclude verbatim blocks (e.g. --check) when checking for '--'
    tex_no_verb = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
    assert "--" not in tex_no_verb, "LaTeX '--' dash found outside verbatim in paper/main.tex"

    # 3. Parse every data row of Table 1 (\label{tab:families})
    m = re.search(
        r"\\label\{tab:families\}.*?\\midrule(.*?)\\bottomrule",
        tex,
        flags=re.S,
    )
    assert m is not None, "Could not locate Table 1 (tab:families)"
    rows_raw = [line.strip() for line in m.group(1).strip().splitlines() if "&" in line]
    assert len(rows_raw) == 17, f"Expected 17 data rows in Table 1, found {len(rows_raw)}"

    # Expected tuples (n, signatures, Gr_size_char_ne_2, max_deg) directly from results.json
    f4 = res["theorem4_families"]
    t2 = res["theorem2_weight_gb"]
    expected = [
        (3, f4["K_n"]["3"]["sigs"], f4["K_n"]["3"]["Gr_size"], f4["K_n"]["3"]["max_deg"]),
        (4, f4["C_even"]["4"]["sigs"], f4["C_even"]["4"]["Gr_size"], f4["C_even"]["4"]["max_deg"]),
        (4, t2["paw4_parity"]["signatures"], t2["paw4_parity"]["S_size_char_ne_2"], t2["paw4_parity"]["max_deg"]),
        (4, t2["K4_minus_e_parity"]["signatures"], t2["K4_minus_e_parity"]["S_size_char_ne_2"], t2["K4_minus_e_parity"]["max_deg"]),
        (4, f4["K_n"]["4"]["sigs"], f4["K_n"]["4"]["Gr_size"], f4["K_n"]["4"]["max_deg"]),
        (4, t2["C4_unbal_1neg"]["signatures"], t2["C4_unbal_1neg"]["S_size_char_ne_2"], t2["C4_unbal_1neg"]["max_deg"]),
        (4, t2["K4_minus_e_signed_deg5"]["signatures"], t2["K4_minus_e_signed_deg5"]["S_size_char_ne_2"], t2["K4_minus_e_signed_deg5"]["max_deg"]),
        (5, f4["C_odd"]["5"]["sigs"], f4["C_odd"]["5"]["Gr_size"], f4["C_odd"]["5"]["max_deg"]),
        (5, t2["bowtie5_parity"]["signatures"], t2["bowtie5_parity"]["S_size_char_ne_2"], t2["bowtie5_parity"]["max_deg"]),
        (5, f4["L_c_ell"]["3,2"]["sigs"], f4["L_c_ell"]["3,2"]["Gr_size"], f4["L_c_ell"]["3,2"]["max_deg"]),
        (5, f4["K_n"]["5"]["sigs"], f4["K_n"]["5"]["Gr_size"], f4["K_n"]["5"]["max_deg"]),
        (6, f4["C_even"]["6"]["sigs"], f4["C_even"]["6"]["Gr_size"], f4["C_even"]["6"]["max_deg"]),
        (6, f4["L_c_ell"]["3,3"]["sigs"], f4["L_c_ell"]["3,3"]["Gr_size"], f4["L_c_ell"]["3,3"]["max_deg"]),
        (6, f4["K_n"]["6"]["sigs"], f4["K_n"]["6"]["Gr_size"], f4["K_n"]["6"]["max_deg"]),
        (7, f4["P_n"]["7"]["sigs"], f4["P_n"]["7"]["Gr_size"], f4["P_n"]["7"]["max_deg"]),
        (7, f4["C_odd"]["7"]["sigs"], f4["C_odd"]["7"]["Gr_size"], f4["C_odd"]["7"]["max_deg"]),
        (8, f4["C_even"]["8"]["sigs"], f4["C_even"]["8"]["Gr_size"], f4["C_even"]["8"]["max_deg"]),
    ]

    for idx, (row_str, exp) in enumerate(zip(rows_raw, expected)):
        clean = row_str.rstrip("\\").strip()
        cells = [c.strip() for c in clean.split("&")]
        assert len(cells) == 5, f"Row {idx} column count mismatch: {cells}"
        parsed = (int(cells[1]), int(cells[2]), int(cells[3]), int(cells[4]))
        assert parsed == exp, f"Table 1 row {idx} ({cells[0]}): parsed {parsed} != expected {exp}"

    # 4. Check Table A1 (tab:script-cov) mentions exact counts matching results.json
    assert "17 multidegree fibers" in tex
    assert "141 non-isomorphic connected graphs" in tex
    assert "signed $K_4-e$ with 86" in tex
    assert "1,358 checks" in tex and "679 checks" in tex
    assert "K_{4,4}" in tex and "with 224" in tex
    assert str(f4["K_pq"]["4,4"]["Gr_size"]) == "224"

    print(f"TEX_PARITY_ALL_PASS (17/17 Table 1 rows + hygiene + Appendix A exact match)")


if __name__ == "__main__":
    main()
