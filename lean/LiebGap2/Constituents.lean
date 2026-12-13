module

public import LiebGap2.TraceTests

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset
open scoped Matrix ComplexOrder Classical

variable {D G V : Type} [Fintype D] [DecidableEq D] [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- Repeating an eigenvector in every column gives a nonzero endomorphism
whose entire image consists of eigenvectors and zero. -/
theorem eigenvector_lift (b : Module.Basis D ℂ V) (T : Module.End ℂ V)
    (U : (Matrix D D ℂ)ˣ) {r : ℝ} (w : D → ℂ) (hw : w ≠ 0)
    (he : (U.val * LinearMap.toMatrix b b T * U.inv) *ᵥ w = (r : ℂ) • w) :
    ∃ x : V, x ≠ 0 ∧ T x = (r : ℂ) • x := by
  let C : Matrix D D ℂ := fun i _ => w i
  have hc : C ≠ 0 := fun h => hw (funext fun i => congrFun (congrFun h i) i)
  have hh : (U.val * LinearMap.toMatrix b b T * U.inv) * C = (r : ℂ) • C :=
    Matrix.ext fun i _ => congrFun he i
  obtain ⟨L,hL⟩ := (LinearMap.toMatrix b b).surjective (U.inv * C)
  have hn : L ≠ 0 := by
    intro hz
    apply hc
    have h := congrArg (fun X : Matrix D D ℂ => U.val * X) hL
    simpa only [hz, map_zero, mul_zero, ← mul_assoc, U.val_inv, one_mul] using h.symm
  have ht : T * L = (r : ℂ) • L := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_mul, map_smul, hL]
    calc
      _ = U.inv * ((U.val * LinearMap.toMatrix b b T * U.inv) * C) := by
        simp only [← mul_assoc, U.inv_val, one_mul]
      _ = _ := by rw [hh, mul_smul_comm]
  by_contra! h
  apply hn
  apply LinearMap.ext
  intro x
  by_contra hx
  exact h (L x) hx (DFunLike.congr_fun ht x)

theorem unitary_fourier_hermitian (R : G →* Matrix D D ℂ)
    (hu : ∀ g, (R g)ᴴ * R g = 1) {f : G → ℂ} (hi : ∀ g, f g⁻¹ = star (f g)) :
    (∑ g, f g • R g).IsHermitian := by
  have hr (g : G) : R g⁻¹ = (R g)ᴴ := by
    calc
      _ = (R g)ᴴ * R g * R g⁻¹ := by rw [hu, one_mul]
      _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, star_sum, star_mul]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => f g * R g i j)]
  exact sum_congr rfl fun g _ => by
    change _ = f g⁻¹ * R g⁻¹ i j
    rw [hi, hr, Matrix.conjTranspose_apply, mul_comm]

theorem ConstituentTests.central_trace {ρ : Representation ℂ G V} {f : G → ℂ}
    (ht : ConstituentTests ρ f) (hc : Central f) (hi : ∀ g, f g⁻¹ = star (f g)) :
    0 ≤ (eval ρ.character f).re := by
  let b := Module.finBasis ℂ V
  let T := matrixRep b ρ
  obtain ⟨U,hU⟩ := metric_factor T
  let A := U.val * LinearMap.toMatrix b b (fourier ρ f) * U.inv
  have he : A = ∑ g, f g • unitaryChange T U g := by
    unfold A fourier
    rw [map_sum, mul_sum, sum_mul]
    apply sum_congr rfl
    intro g _
    rewrite [map_smul, mul_smul_comm, smul_mul_assoc]
    rfl
  have hh : A.IsHermitian := by
    rw [he]
    exact unitary_fourier_hermitian _ (change_unitary T U hU) hi
  have hp : A.PosSemidef := by
    apply hh.posSemidef_iff_eigenvalues_nonneg.mpr
    intro j
    let w : Fin (Module.finrank ℂ V) → ℂ := ⇑(hh.eigenvectorBasis j)
    have hn : w ≠ 0 := by
      intro hz
      apply hh.eigenvectorBasis.orthonormal.ne_zero j
      ext i : 1
      exact congrFun hz i
    obtain ⟨x,hx,hlam⟩ := eigenvector_lift b (fourier ρ f) U
      (r := hh.eigenvalues j) w hn (hh.mulVec_eigenvectorBasis j)
    exact ht.on_vector hc _ x hx hlam
  have htr : A.trace = eval ρ.character f := by
    unfold A
    rw [Matrix.trace_mul_comm, ← mul_assoc, U.inv_val, one_mul,
      ← LinearMap.trace_eq_matrix_trace ℂ b, fourier_trace]
  rw [← htr]
  obtain ⟨v,hv⟩ := gram_vectors hp
  change 0 ≤ (∑ i, A i i).re
  rw [Complex.re_sum]
  apply sum_nonneg
  intro i _
  rw [hv, Complex.re_sum]
  exact sum_nonneg fun k _ => by rw [norm_square, Complex.ofReal_re]; exact sq_nonneg _

theorem ConstituentTests.trace {ρ : Representation ℂ G V} {f : G → ℂ}
    (ht : ConstituentTests ρ f) (hi : ∀ g, f g⁻¹ = star (f g)) :
    0 ≤ (eval ρ.character f).re := by
  have ha : ConstituentTests ρ (averageClass f) := by
    intro W _ _ _ σ hσ ι hι he
    rw [average_eval (character_central σ), ← Complex.ofReal_natCast, real_mul_re]
    exact mul_nonneg (by positivity) (ht W σ hσ ι hι he)
  have hi' (g : G) : averageClass f g⁻¹ = star (averageClass f g) := by
    rw [averageClass, averageClass, star_sum]
    exact sum_congr rfl fun t _ => by rw [← hi, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have h := ha.central_trace (average_center f) hi'
  rw [average_eval (character_central ρ), ← Complex.ofReal_natCast, real_mul_re] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

end LiebGap2

end
