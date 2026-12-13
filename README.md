# Imprimitive permanental dominance in small block degrees: giant kernels, nontrivial base characters, and nonsplit extensions

Qian Peng (corresponding author) and Peiwei Wu · December 13, 2026  
[qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [References](references.bib) · [Verification suite](verify.py)

## Summary of results

We study Lieb's permanental dominance conjecture for imprimitive permutation groups $K \le L \wr T \le S_a \wr S_b$ acting on $b$ blocks of small size $a \in \{2, \dots, 19\}$ with arbitrary packet count $b \ge 1$ and arbitrary complex Gram rank $d \ge 1$.

- **Giant projections across $5 \le a \le 19$**: Every subgroup $K \le S_a \wr S_b$ whose base kernel $D = K \cap S_a^b$ has every coordinate projection containing $A_a$ (including $S_a^b$, $A_a^b$, all intermediate index-$2^r$ binary parity codes, all proper subdirect giant projections / repeated simple strips including $A_6$ outer twists, arbitrary top images, and arbitrary nonsplit lifts) satisfies permanental dominance for every irreducible character. At $a = 5$, conditional averaging over supported parity classes replaces the scalar maximum by the entrywise $L_{3/2}$ power mean of $|\operatorname{per} A_{ij}|$ and $|\det A_{ij}|$.
- **All primitive local actions in $5 \le a \le 19$ and complete transitive imprimitive closure**: Every transitive imprimitive group with primitive local stabilizer $L \le S_a$ ($5 \le a \le 19$, including all $90$ non-giant primitive actions and all giant actions) satisfies permanental dominance. Combining this with inner-cell reductions closes **every transitive imprimitive group in the $10$ block degrees $a \in \{5, 6, 7, 8, 9, 10, 11, 13, 17, 19\}$** unconditionally from the companion baseline, and closes **$a \in \{12, 14, 15\}$** upon adjoining two explicit packet hypotheses ($\mathcal{W}_{3,4;5}$ and $\mathcal{Q}_2$), leaving in $5 \le a \le 19$ only specified imprimitive local families $(2,8)$ in $a = 16$ and $(2,9), (3,6)$ in $a = 18$.
- **Reciprocal packet bounds ($2 \le a \le 19$)**: Self-contained fractional-power inequalities $\operatorname{per}(W^{\circ p}) \le \operatorname{per}(A)^p$ for all $b, d \ge 1$ with $(p_2, p_3, p_4, p_5, p_{6..19}) = (49/20, 2, 9/5, 7/4, 17/10)$, raw bounds in bounded joint rank, on rank-one packets, on bounded-degree support graphs ($\Delta \le 2$ for $a \ge 5$, $\Delta \le 3$ for $a \ge 19$), and in matching-plus-cap regimes.
- **Exterior comparison, power means, and small degrees $a \in \{2, 3, 4\}$**: Self-contained all-order exterior comparison $\operatorname{per}(|\det A_{ij}|) \le \operatorname{per}(A)$ for every $a \ge 2$, power-mean comparisons at $(a,p) = (3,2), (4,3/2), (5,3/2)$, closure of all purely nontrivial full $S_a^b$ ($a = 2, 3, 4$) and all characters of full $A_3^b$, real and bounded-overlap complex $A_4$ scalar lines, and exact terminal reductions for $a \in \{2, 3, 4\}$.

## Reproduction

The standalone verification script `verify.py` uses only the Python standard library with integer and exact rational arithmetic (233 named negative controls, zero floating-point decisions, zero assertions):

```sh
python3 verify.py
python3 -O verify.py
python3 -I -B verify.py
python3 -I -B -O verify.py
```

All four modes exit `0` with identical canonical JSON output (SHA-256 `f94f17937fef84c4f0f381bb8a4c513e247acb9209418ad0334ed966b72305e2`).

To rebuild the manuscript:

```sh
tectonic main.tex
python3 scripts/preflight_check.py
```

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
