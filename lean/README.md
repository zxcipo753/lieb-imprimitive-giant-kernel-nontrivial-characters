# LiebGap2

Lean 4 sources accompanying Qian Peng and Peiwei Wu, [*Imprimitive permanental dominance in small block degrees: giant kernels, nontrivial base characters, and nonsplit extensions*](https://doi.org/10.5281/zenodo.25145919), v2.1.0.

**Verification status.** **4/4 quadruple-kernel PASS** on `leanprover/lean4:v4.35.0` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`): `26` Lean files, `5,062` lines, `0` forbidden constructs (`0 sorry / 0 admit / 0 custom axiom / 0 native_decide / 0 set_option linter.`), `lake --wfail build LiebGap2` exits `0` with `0` errors and `0` warnings, all `31` targets (`15` headline theorems + `15` native Mathlib `rfl` Spec-Gates + `verified_bundle`) depend solely on `[propext, Classical.choice, Quot.sound]`, and independent replay of export `b938765153251e42d11f7e6e11d965091bdcf65bcc3d5003dd0061f71cd09454` (`46,402` declarations, archived in `lieb_gap2_export.ndjson.gz`, SHA-256 `93423875520d17d54362646f8491d51501bdf37d935e663f6853d5e77b56840b`) passed `leanchecker --from-export` (`161.77s`), `leanchecker-paranoid --from-export` (`242.70s`), and Rust `nanoda_bin` (`40.70s`, `Checked 46402 declarations with no errors`). See `lean_audit_report.json`, `nanoda_report.txt`, `axioms_report.txt`, `leanchecker_report.txt`, and `leanchecker_paranoid_report.txt`.

## Reading the project

Start with `LiebGap2/SpecGates.lean` for the 15 propositions. `Main.lean` exports the corresponding theorems in the `LiebGap2` namespace. In `Audit.lean` each `spec_gate_*` uses definitional equality to display the proposition in native Mathlib notation. `LiebGap2.Audit.verified_bundle` joins the 15 statements. The audit requests the dependencies of all 31 declarations. The root import is `LiebGap2`.

The finite Gram, polarization, positive type, trace, constituent, block and exchange arguments in eleven modules are adapted from the supplied LiebTransitive sources. The remaining proof modules build on that core. Throughout, a monomial uses the row convention `∏ i, A i (g i)`. The permanent transport lemma reconciles it with Mathlib's column convention.

| Export | Paper location | Statement and proof method |
|---|---|---|
| `dominance_hierarchy` | §1.3 | Absolute dominance implies vector dominance, which implies normalized irreducible trace dominance. Vector dominance descends to subgroups. Both vector and trace tests are invariant under relabeling. The regular representation identifies the matrix test with the positive definite kernel test. |
| `clifford_coset_averaging` | §1, Clifford reduction | Relabeling preserves positivity and the permanent. The normalized sum for the explicit left-coset induced character formula equals the average of the subgroup values. The bound applies to any finite-dimensional representation of the subgroup. |
| `fourier_matrix_positivity` | §1, Fourier positivity | A mixed-word Gram factorization gives positivity with each block transposed, positivity of the individual diagonal Fourier blocks, and the squared Hilbert–Schmidt trace bound. |
| `removing_invariant_set` | §3, projection lemma | Construct the two restriction homomorphisms for a preserved partition. For any such restrictions, apply the vector bound on the image and the trace or vector bound on the kernel image, then the Lieb block inequality. The sum of index sets is transported by `finSumFinEquiv`. |
| `binary_parity_orthogonality` | §3, (s6.2) | The shifted annihilator average equals the modulated indicator. The sign exponent uses the value of the entire dot product in `ZMod 2`. |
| `alternating_submodule_dichotomy` | §3, binary modules | For length at least five, a nonconstant invariant code contains the even space. Every invariant linear functional on that space, given by an ambient functional, vanishes there. |
| `parity_class_power_mean` | §3, (s6.3) and Appendix C | The power inequality holds from length two. Restrictions omitting one coordinate separate parity words. Weighted Hölder, the comparison with the 3/2 mean from length five and the sharpness exponent inequality are included. |
| `giant_kernel_structural_theorems` | §§3–4, giant strips | Trivial alternating centralizer, the giant normal-subgroup dichotomy by alternating simplicity and commutators, and the three strip or trivial-kernel size inequalities. |
| `nonsplit_base_capacity_transfer` | §2, (frac27) and the two-column case | Exact inclusion probabilities and positive column scalings give the permanent sum bound. Uniform translates produce the law when the action is transitive and the base size times the exponent equals the degree. The two-column Gram inequality also allows arbitrary factors with `Uᴴ * V = 1`. |
| `split_support_holder` | §2, split support | A normalized weighted Young inequality proves the permanent comparison for both real exponents at least one and reciprocal sum at least one. Zero budgets and endpoint exponents are allowed. |
| `cubic_operator_bounds` | §5.1, (inner4)–(inner5) | The even and odd energies split into permanent and determinant energies. An explicit sum of squares implements the complementary-word estimate. The scalar diagonal inequality uses the normalized domain described below. |
| `binary_inner_wreaths_a16_a18` | §5, (inner18)–(inner25) | Occupation inequalities, two exact minima, four insertion estimates by rational root brackets, the unit-vector path bound, four squared prefactors and the 333 contraction given the nonnegative weighted trace. The five subgroups on each degree are constructed and counted. The gate includes the two-row identity, the two lists of five image labels and signed padding from nine pairs to eight. |
| `dihedral_nine_spaces_and_a4_rigidity` | §5, dihedral and quartet arguments | The two actions force membership in a unique one of nine spaces. Seven membership probes distinguish the descriptions. Minkowski gives the slope. Polynomial identities give the real deficit bound under the three regime inequalities, including the exceptional cubic elementary symmetric value, and the sorted five-entry threshold. |
| `exact_witnesses_and_tetrahedron` | §5 and Appendix C | The James matrix, its square, positivity, determinant, permanent, three explicit cosets and Fourier values. The dihedral generator relations, four cyclic monomials and Fourier sums, the strict averaging loss, the exterior cross block, and the single-letter obstruction are explicit. |
| `finite_catalogue_and_certificates` | §§2–5 and certificate tables | Arithmetic of 90 primitive actions, all proper inner cell sizes, 115 and 885 transpose pairs and 44 split shapes. All 21 color rows have dimension, frame, price and large-radius tests. The 19 independent exponents, 12 refined exponents and 17 caps have integer initial inequalities, along with split, base-ratio and code-dimension checks. |

## Scope and corrections

* For (inner5), a unit Gram triple gives `0 ≤ d ≤ 1`. The requested version with no upper bound fails at `d = 2, s = 12`. Its left side is 289 and its right side is 625/4. The gate includes both the normalized inequality and this counterexample.
* The supplied `certificates.json` and `verify.py` give 79000 millionths at degree 12. The degree 10–19 range is therefore 63000–79000 millionths. The gate preserves that entry.
* The catalogue counts and the radii subdivision counts are input data. The finite checks cover their arithmetic, the displayed frame evaluations, the price bounds and the large-radius inequalities. The classification of primitive groups, enumeration of shapes, global maximality of the frames, interval subdivisions, logarithmic estimates and iterative analytic enclosures remain in the paper and its companion verification suite. A separate local exact-arithmetic check recounted the partitions and compared the maxima with the staged JSON.
* The coset gate uses the induced-character formula directly. The dihedral example computes its loss from the two conjugate values. Neither gate develops general Clifford theory or constructs irreducible induced modules. The quartet gate starts with the scalar constraints and does not derive them from a rank hypothesis on a Gram matrix. The 333 trace positivity is an explicit premise. The five-image count records the paper's table and does not establish its five PDC statements.
* Full giant-kernel and nonsplit-extension classifications, the Gaussian entropy and continuous calculus bounds from PengWu2026Packets, and the paper's inputs $\mathcal Q_2$, $\mathcal W_{3;5}$, $\mathcal W_{4;5}$, O, C, S, H and Q remain outside this bundle. The bundle makes no general claim of permanental dominance for every imprimitive group. The precise hypotheses of each included implication are visible in the gates.

## Reproduction

The toolchain is `leanprover/lean4:v4.35.0`. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The supplied reference manifest was copied byte for byte. Its original root name remains in the JSON. The package and build target are specified in `lakefile.toml`.

For the source-only audit, run the following from the project root.

```sh
OMP_NUM_THREADS=1 python3 check_lean.py --static-only
```

This checks the pins, manifest digest, headers, import graph, source exclusions, declaration inventory and explicit print targets. It does not invoke a compiler.

In a Lean 4.35.0 environment with the pinned dependencies, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` available, run the full audit:

```sh
OMP_NUM_THREADS=1 python3 check_lean.py --threads 4
```

The full audit runs `lake --wfail build LiebGap2`, queries all 31 declarations, checks that the exported proof terms are present and that the only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`, and replays the same export with leanchecker, leanchecker-paranoid and nanoda_bin. It compares the Rust declaration count with the export inventory. The reports are `lean_audit_report.json`, `axioms_report.txt`, `leanchecker_report.txt`, `leanchecker_paranoid_report.txt` and `nanoda_report.txt`. Use `--archive proofs.ndjson.gz` to retain the export or `--fresh` for an additional fresh Lean checker pass.
