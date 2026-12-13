# Imprimitive permanental dominance in small block degrees: giant kernels, nontrivial base characters, and nonsplit extensions

Qian Peng (corresponding author) and Peiwei Wu · December 13, 2026  
[qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [References](references.bib) · [Verification suite](verify.py) · [Certificate summary](certificates.json)

## Summary of results

We study Lieb's permanental dominance conjecture for imprimitive permutation groups $K \le L \wr T \le S_a \wr S_b$ acting on $b$ blocks of small size $a \in \{2, \dots, 19\}$ with arbitrary packet count $b \ge 1$ and arbitrary complex Gram rank $d \ge 1$.

- **All minimal-block actions with $a \ge 5$**: Every transitive imprimitive group with a minimal nonsingleton block of size $a \ge 5$ satisfies permanental dominance for every irreducible character. In $5 \le a \le 19$ this covers every primitive local action — all $90$ non-giant primitive actions and every giant action including $S_a^b$, $A_a^b$, arbitrary intermediate index-$2^r$ binary parity codes, arbitrary proper subdirect giant projections and repeated simple strips (including $A_6$ outer twists), arbitrary top images, and arbitrary nonsplit lifts. At $a = 5$, conditional averaging over supported parity classes replaces the scalar maximum by the entrywise $L_{3/2}$ power mean of $|\operatorname{per} A_{ij}|$ and $|\det A_{ij}|$.
- **Prescribed non-minimal block systems ($5 \le a \le 19$)**: All $10$ block degrees $a \in \{5, 6, 7, 8, 9, 10, 11, 13, 17, 19\}$ close directly, and a dedicated five-triple argument also resolves $a = 15$ unconditionally. For triples, an operator-level Fourier bound $0 \preceq \sum_{r \in S_3} F_\psi(r)\pi(r) \preceq \operatorname{per}(A)\,I$ resolves all coupled cubic tests and **100% of the ternary inner-wreath family at $a = 18$**. For eight and nine pairs, character bounds for all $A_8, A_9$ irreducibles (including split halves), all nontrivial $S_8$ irreducibles, and all $\ge 3$-row $S_9$ irreducibles resolve **5 of the 10 binary inner wreaths at $a = 16, 18$** (`V_8 ⋊ A_8`, `E_8 ⋊ A_8`, `J_8`, `V_9 ⋊ A_9`, `E_9 ⋊ A_9`) and reduce the remaining five symmetric-top binary rows (under the quadratic square comparison $\mathcal{Q}_2$ for linked orbits) to the single signed nine-pair inequality $\operatorname{per}[\operatorname{per} A_{ij}]_{i,j=1}^9 \le \operatorname{per} A$.
- **Reciprocal packet bounds ($2 \le a \le 19$)**: Uniform fractional-power inequalities $\operatorname{per}(W^{\circ q}) \le \operatorname{per}(A)^q$ for all $b, d \ge 1$ and all $a \ge 3$ at $q \ge 99/50$ (and down to $q = 13/10$ at $a = 19$ using pair constants), entrywise caps (`78`–`63` thousandths in $10 \le a \le 19$), matching-plus-cap bounds, block-orthogonal support bounds, bounded joint rank, bounded-degree support graphs ($\Delta \le 2$ at $a \ge 5$, $\Delta \le 3$ at $a \ge 19$), and reciprocal base-capacity nonsplit transfer (`4/15` unconditionally, up to `10/23` at $a = 18, 19$).
- **Exterior dominance, quartets ($D_8$ and complex $A_4$), and small-degree codes ($a \in \{2, 3, 4\}$)**: Detailed all-order exterior comparison $\operatorname{per}(|\det A_{ij}|) \le \operatorname{per}(A)$ for all $a \ge 2$ (filling the missing unrestricted range $a \in \{3, 4, 5\}$), decoupling theorem and $20/22$ small-degree nontrivial irreps, complete classification of the $9$ invariant $D_8$ inner spaces with reduction to signed $\operatorname{per} F^{00} \le P, \operatorname{per} F^{01} \le P$, upgraded complex $A_4$ scalar-line criterion to slope $4/5$ freely mixed with rank-$\le 2$ packets and rank-$3/4$ perturbations of James's tetrahedral matrix (with proof that diagonal equality is impossible in rank $3$), and small-degree subdirect code dimension closures ($\dim D \le 4b/7$ binary, $\dim U \le b/2$ cubic, $V_4$ and proper $U \ne V_4^b$ in $A_4$).

## Reproduction

The standalone verification script `verify.py` uses only the Python standard library with integer and exact rational arithmetic (`8` modules, `691` named negative controls, zero floating-point decisions, zero assertions, zero true-division operators):

```sh
python3 verify.py
python3 -O verify.py
python3 -I -B verify.py
python3 -I -B -O verify.py
```

All four modes exit `0` with identical canonical JSON output (SHA-256 `16c77ad9b65f5d983a5009cb719a2f7462d7af5011e327438bb59da3b16708d3`).

To rebuild the manuscript:

```sh
tectonic main.tex
python3 scripts/preflight_check.py
```

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
