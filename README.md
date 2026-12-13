# Imprimitive permanental dominance in small block degrees: giant kernels, nontrivial base characters, and nonsplit extensions

Qian Peng (corresponding author) and Peiwei Wu · December 13, 2026  
[qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [References](references.bib) · [Lean 4 formalization](lean/) · [Verification suite](verify.py) · [Certificate summary](certificates.json) · [Zenodo concept DOI 10.5281/zenodo.25145919](https://doi.org/10.5281/zenodo.25145919) · [Citation](CITATION.cff)

> **Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`4/4` PASS):** Machine-checked structural reductions, algebraic bounds, explicit witnesses, and finite arithmetic certificates in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`LiebGap2`: `26` files, `5,062` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `31/31` audit targets = `15` headline theorems + `15` native Mathlib `rfl` Spec-Gates + `verified_bundle`, independently verified across `lake --wfail build LiebGap2`, `leanchecker --from-export` (`161.77s`), `leanchecker-paranoid --from-export` (`242.70s`), and Rust `nanoda_bin` checking `46,402` declarations in `40.70s` with `0` errors). The primitive-group, giant-kernel, and nonsplit-extension classifications, general Clifford module construction, global frame maximality, interval subdivisions, logarithmic and Gaussian entropy bounds, the external inputs $\mathrm{O},\mathrm{C},\mathrm{S},\mathrm{H},\mathrm{Q}$, and the hypotheses $(\mathcal{Q}_2)$, $(\mathcal{W}_{3;5})$, $(\mathcal{W}_{4;5})$ remain proved analytically in the manuscript and checked by the exact-rational Python suite (`verify.py`).

## Summary of results

We study Lieb's permanental dominance conjecture for imprimitive permutation groups $K \le L \wr T \le S_a \wr S_b$ acting on $b$ blocks of small size $a \in \{2, \dots, 19\}$ with arbitrary packet count $b \ge 1$ and arbitrary complex Gram rank $d \ge 1$.

- **All minimal-block actions with $a \ge 5$**: Every transitive imprimitive group with a minimal nonsingleton block of size $a \ge 5$ satisfies permanental dominance for every irreducible character. In $5 \le a \le 19$ this covers every primitive local action — all $90$ non-giant primitive actions and every giant action including $S_a^b$, $A_a^b$, arbitrary intermediate index-$2^r$ binary parity codes, arbitrary proper subdirect giant projections and repeated simple strips (including $A_6$ outer twists), arbitrary top images, and arbitrary nonsplit lifts. At $a = 5$, conditional averaging over supported parity classes replaces the scalar maximum by the entrywise $L_{3/2}$ power mean of $|\operatorname{per} A_{ij}|$ and $|\det A_{ij}|$.
- **Prescribed non-minimal block systems ($5 \le a \le 19$)**: All $10$ block degrees $a \in \{5, 6, 7, 8, 9, 10, 11, 13, 17, 19\}$ close directly, and a dedicated five-triple argument also resolves $a = 15$ unconditionally. For triples, an operator-level Fourier bound $0 \preceq \sum_{r \in S_3} F_\psi(r)\pi(r) \preceq \operatorname{per}(A)\,I$ resolves all coupled cubic tests and **100% of the ternary inner-wreath family at $a = 18$**. For eight and nine pairs, character bounds for all $A_8, A_9$ irreducibles (including split halves), all nontrivial $S_8$ irreducibles, and all $\ge 3$-row $S_9$ irreducibles resolve **5 of the 10 binary inner wreaths at $a = 16, 18$** (`V_8 ⋊ A_8`, `E_8 ⋊ A_8`, `J_8`, `V_9 ⋊ A_9`, `E_9 ⋊ A_9`) and reduce the remaining five symmetric-top binary rows (under the quadratic square comparison $\mathcal{Q}_2$ for linked orbits) to the single signed nine-pair inequality $\operatorname{per}[\operatorname{per} A_{ij}]_{i,j=1}^9 \le \operatorname{per} A$.
- **Reciprocal packet bounds ($2 \le a \le 19$)**: Uniform fractional-power inequalities $\operatorname{per}(W^{\circ q}) \le \operatorname{per}(A)^q$ for all $b, d \ge 1$ and all $a \ge 3$ at $q \ge 99/50$ (and down to $q = 13/10$ at $a = 19$ using pair constants), entrywise caps (`78`–`63` thousandths in $10 \le a \le 19$, with `79` thousandths at $a = 12$ in the exact certificate table), matching-plus-cap bounds, block-orthogonal support bounds, bounded joint rank, bounded-degree support graphs ($\Delta \le 2$ at $a \ge 5$, $\Delta \le 3$ at $a \ge 19$), and reciprocal base-capacity nonsplit transfer (`4/15` unconditionally, up to `10/23` at $a = 18, 19$).
- **Exterior dominance, quartets ($D_8$ and complex $A_4$), and small-degree codes ($a \in \{2, 3, 4\}$)**: Detailed all-order exterior comparison $\operatorname{per}(|\det A_{ij}|) \le \operatorname{per}(A)$ for all $a \ge 2$ (filling the missing unrestricted range $a \in \{3, 4, 5\}$), decoupling theorem and $20/22$ small-degree nontrivial irreps, complete classification of the $9$ invariant $D_8$ inner spaces with reduction to signed $\operatorname{per} F^{00} \le P, \operatorname{per} F^{01} \le P$, upgraded complex $A_4$ scalar-line criterion to slope $4/5$ freely mixed with rank-$\le 2$ packets and rank-$3/4$ perturbations of James's tetrahedral matrix (with proof that diagonal equality is impossible in rank $3$), and small-degree subdirect code dimension closures ($\dim D \le 4b/7$ binary, $\dim U \le b/2$ cubic, $V_4$ and proper $U \ne V_4^b$ in $A_4$).

## Lean 4 formalization and quadruple-kernel verification

The [`lean/`](lean/) directory contains the Lean 4.35.0 + Mathlib formalization package `LiebGap2` (`26` `.lean` files, `5,062` lines; see [`lean/README.md`](lean/README.md) for the complete theorem-by-theorem table and scope notes):

- **Core structural & representation-theoretic engines:** `dominance_hierarchy` (absolute $\Rightarrow$ vector $\Rightarrow$ normalized irreducible trace dominance, subgroup descent, relabeling invariance), `clifford_coset_averaging` (left-coset induced character averaging), `fourier_matrix_positivity` (mixed-word Gram positivity and Hilbert–Schmidt trace bound), `removing_invariant_set` (invariant-set projection and Lieb block reduction), `binary_parity_orthogonality` (shifted annihilator average), `alternating_submodule_dichotomy` ($m \ge 5$ invariant binary codes and functionals), `parity_class_power_mean` ($L_{m/(m-1)} \le L_{3/2}$ power-mean bound and sharpness exponent), and `giant_kernel_structural_theorems` (alternating centralizer, giant normal-subgroup dichotomy, and strip/trivial-kernel size bounds).
- **Transfer, inner-wreath, quartet, witness & finite-certificate theorems:** `nonsplit_base_capacity_transfer` (base-law permanent bound and two-column Gram inequality), `split_support_holder` (weighted Young permanent comparison), `cubic_operator_bounds` (even/odd energy split, complementary-word estimate, and normalized scalar diagonal bound with unnormalized counterexample at $d=2, s=12$), `binary_inner_wreaths_a16_a18` (occupation inequalities, rational root brackets, unit-vector path bound, `333` contraction, five subgroups in degrees $16$ and $18$, and signed padding from nine pairs to eight), `dihedral_nine_spaces_and_a4_rigidity` (classification of the nine invariant dihedral spaces, Minkowski slope bound, real deficit bound, and five-entry threshold), `exact_witnesses_and_tetrahedron` (James tetrahedral matrix and coset/Fourier sums, dihedral averaging loss, exterior cross block, and single-letter obstruction), and `finite_catalogue_and_certificates` (arithmetic of the $90$ primitive actions, proper inner cell sizes, $115$/$885$ transpose pairs, $44$ split shapes, $21$ color rows, and starting inequalities for exponents, caps, and code dimensions).
- **Native Mathlib Spec-Gates:** `15` definitional (`rfl`) specification gates (`LiebGap2.Audit.spec_gate_*`) displaying every headline proposition solely in native Mathlib notation, joined in `LiebGap2.Audit.verified_bundle`.

All `31/31` audited targets passed four independent kernels with `0 sorry`, `0` custom axioms, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Lean 4.35.0** (`cd lean && lake --wfail build LiebGap2`) — `0` errors, `0` warnings ([`lean/axioms_report.txt`](lean/axioms_report.txt)).
2. **`leanchecker --from-export`** — `PASS` in `161.77s` ([`lean/leanchecker_report.txt`](lean/leanchecker_report.txt), [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
3. **`leanchecker-paranoid --from-export`** — `PASS` in `242.70s` ([`lean/leanchecker_paranoid_report.txt`](lean/leanchecker_paranoid_report.txt), [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
4. **Rust `nanoda_bin`** — `PASS` in `40.70s` (`Checked 46402 declarations with no errors`, [`lean/nanoda_report.txt`](lean/nanoda_report.txt)).

The compressed proof export archive `lieb_gap2_export.ndjson.gz` (`47,986,229` bytes; compressed SHA-256 `93423875520d17d54362646f8491d51501bdf37d935e663f6853d5e77b56840b`; uncompressed NDJSON SHA-256 `b938765153251e42d11f7e6e11d965091bdcf65bcc3d5003dd0061f71cd09454`) is distributed as a release asset on GitHub and Zenodo.

## Reproduction

The standalone verification script `verify.py` uses only the Python standard library with integer and exact rational arithmetic (`8` modules, `691` named negative controls, zero floating-point decisions, zero assertions, zero true-division operators):

```sh
python3 verify.py
python3 -O verify.py
python3 -I -B verify.py
python3 -I -B -O verify.py
```

All four modes exit `0` with identical canonical JSON output (SHA-256 `16c77ad9b65f5d983a5009cb719a2f7462d7af5011e327438bb59da3b16708d3`).

To run the static Lean 4 source hygiene audit and rebuild the manuscript:

```sh
python3 lean/check_lean.py --static-only
tectonic main.tex
python3 scripts/preflight_check.py --pdf
```

To replay the full Lean 4 build and quadruple-kernel audit (requires Lean 4.35.0, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`):

```sh
cd lean
OMP_NUM_THREADS=1 python3 check_lean.py --threads 4
```

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.
