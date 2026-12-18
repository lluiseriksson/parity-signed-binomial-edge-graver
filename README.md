# Universal Grobner and Graver Bases of Parity and Signed Binomial Edge Ideals

**Author:** Lluis Eriksson
**License:** MIT

Companion verification and formalization repository for:
> *Universal Grobner and Graver Bases of Parity and Signed Binomial Edge Ideals: Resolution of the Badiane-Burke-Skoldberg Conjecture*

## Main Results

1. **Exact Characteristic-Free Fiber Theorem (Theorem 1 & Corollary 1):** Complete characterization of $u - v \in \mathcal{I}_{G,\sigma}$ for every finite simple signed graph $(G,\sigma)$ over every field $F$ (including $\operatorname{char} F = 2$) and over $\mathbb{Z}$, yielding the exact $\mathbb{N}^n$-graded Hilbert function of $S/\mathcal{I}_{G,\sigma}$.
2. **Resolution of Badiane-Burke-Skoldberg Conjecture 3.3 (Theorem 2):** Unconditional proof that $\mathcal{S}(\mathcal{I}_{G,\sigma}) = \mathcal{U}(\mathcal{I}_{G,\sigma}) = \mathrm{Gr}(\mathcal{I}_{G,\sigma})$ for every finite simple signed graph $(G,\sigma)$ and every field $F$, via a negative-cycle sign-transport contradiction and an explicit universal $\{1,2,4\}$-weight monomial order whose interior weight $4$ is sharp.
3. **Sharp Degree Bound and Extremal Classification (Theorem 3):** $\max\deg(\mathrm{Gr}(\mathcal{I}_{G,\sigma})) \le n + 1$ for all $n$-vertex signed graphs; for parity binomial edge ideals ($\sigma \equiv -1$, $n \ge 3$), equality holds if and only if $G$ is an odd tadpole graph $L_{2k+1,\ell}$ (exactly $\lfloor (n-1)/2 \rfloor$ extremal graphs per $n$), contrasted with a chorded signed $K_4 - e$ attaining degree $5 = n + 1$.
4. **Exact Closed-Form Cardinalities and Unicyclic $n^2$ Law (Theorem 4):** Exact formulas for $|\mathrm{Gr}(\mathcal{I}_G)|$ ($\operatorname{char} F \neq 2$; divide by $2$ in $\operatorname{char} F = 2$) on $K_n$, trees, $P_n$, $K_{p,q}$, $C_{2m}$, $C_{2m+1}$, and $L_{c,\ell}$, plus the $n^2$ minimal-path signature law for all connected unicyclic non-bipartite graphs.

## Verification Layers

| Layer | Artifact | Scope |
|---|---|---|
| Zero-Float Exact Algebra | `verify/verify_zero_float.py` | AST `(0,0,0)`; 17 fiber checks; 10 signed/parity graphs full `{1,2,4}`-weight reduced GB over `QQ` and `GF(2)`; 4 exact Graver censuses up to degree $n+1$; all 141 non-isomorphic connected graphs on $n = 3,4,5,6$; all Theorem 4 canonical families |
| High-Precision Checks | `verify/hp_check.py` | 60-digit `mpmath` checks of asymptotic ratios and exact identities (`HP_ALL_PASS`) |
| Unit & Adversarial Tests | `tests/test_verification.py` | 7 `pytest -W error` tests including 4 adversarial negative controls |
| TeX Parity Audit | `verify/check_tex_parity.py` | Exact digit-for-digit check of all 17 Table 1 rows in `paper/main.tex` against `verify/results.json` |
| Pure-`Init` Lean 4.36.0 | `lean/ParityBinomialEdgeGraver.lean` | 33 audited theorems (18 general all-$n$/all-$r$ structural & algebraic theorems + 15 exact reference certificates), `-DwarningAsError=true`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, `leanchecker` verified |

## Reproduce Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v tests/
python verify/check_tex_parity.py
sha256sum --check SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker ParityBinomialEdgeGraver
```
