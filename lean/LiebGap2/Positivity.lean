module

public import LiebGap2.PositiveType

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset SpecGate
open scoped Classical Matrix ComplexOrder

variable {G D V : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def metric (R : G →* Matrix D D ℂ) : Matrix D D ℂ := ∑ g, (R g)ᴴ * R g

theorem metric_invariant (R : G →* Matrix D D ℂ) (g : G) :
    (R g)ᴴ * metric R * R g = metric R := by
  unfold metric
  rw [mul_sum, sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun t => (R t)ᴴ * R t))
  apply sum_congr rfl
  intro t _
  change _ = (R (t * g))ᴴ * R (t * g)
  rw [map_mul, Matrix.conjTranspose_mul]
  simp only [mul_assoc]

theorem metric_pos (R : G →* Matrix D D ℂ) : (metric R).PosDef := by
  have hs (s : Finset G) : (∑ g ∈ s, (R g)ᴴ * R g).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [sum_insert ha]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).add ih
  rw [metric, ← add_sum_erase _ _ (mem_univ (1 : G)), map_one, Matrix.conjTranspose_one, one_mul]
  exact Matrix.PosDef.one.add_posSemidef (hs _)

theorem metric_factor (R : G →* Matrix D D ℂ) :
    ∃ U : (Matrix D D ℂ)ˣ, U.valᴴ * U.val = metric R := by
  have hp := metric_pos R
  obtain ⟨T,hT⟩ := gram_factor hp.posSemidef
  have hd := hp.isUnit
  rw [hT, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hd
  have ht : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd.ne_zero))
  exact ⟨ht.unit,hT.symm⟩

def unitaryChange (R : G →* Matrix D D ℂ) (U : (Matrix D D ℂ)ˣ) :
    G →* Matrix D D ℂ where
  toFun g := U.val * R g * U.inv
  map_one' := by simp
  map_mul' g h := by simp [mul_assoc]

theorem change_unitary (R : G →* Matrix D D ℂ) (U : (Matrix D D ℂ)ˣ)
    (hu : U.valᴴ * U.val = metric R) (g : G) :
    (unitaryChange R U g)ᴴ * unitaryChange R U g = 1 := by
  change (U.val * R g * U.inv)ᴴ * (U.val * R g * U.inv) = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = U.invᴴ * ((R g)ᴴ * (U.valᴴ * U.val) * R g) * U.inv := by
      simp only [mul_assoc]
    _ = (U.val * U.inv)ᴴ * (U.val * U.inv) := by
      rw [hu, metric_invariant, ← hu, Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    _ = _ := by simp

def matrixRep (b : Module.Basis D ℂ V) (ρ : Representation ℂ G V) :
    G →* Matrix D D ℂ where
  toFun g := LinearMap.toMatrix b b (ρ g)
  map_one' := by rw [map_one, LinearMap.toMatrix_one]
  map_mul' g h := by rw [map_mul, LinearMap.toMatrix_mul]

theorem unitarize (ρ : Representation ℂ G V) :
    ∃ R : G →* Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ,
      (∀ g, (R g)ᴴ * R g = 1) ∧ ∀ g, ρ.character g = (R g).trace := by
  let b := Module.finBasis ℂ V
  let T := matrixRep b ρ
  obtain ⟨U,hU⟩ := metric_factor T
  refine ⟨unitaryChange T U, change_unitary T U hU, fun g => ?_⟩
  change LinearMap.trace ℂ V (ρ g) = (U.val * T g * U.inv).trace
  rw [Matrix.trace_mul_comm, ← mul_assoc, U.inv_val, one_mul]
  exact LinearMap.trace_eq_matrix_trace ℂ b (ρ g)

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem character_central (ρ : Representation ℂ G V) : Central ρ.character := by
  intro t g
  unfold Representation.character
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, mul_inv_cancel_left]

omit [Fintype G] in
theorem trace_gram (R : G →* Matrix D D ℂ) (hR : ∀ g, (R g)ᴴ * R g = 1)
    (x y : G) : (R (x⁻¹ * y)).trace =
      ∑ t : D × D, star (R x t.2 t.1) * R y t.2 t.1 := by
  have hi : R (x⁻¹ * y) = (R x)ᴴ * R y := by
    calc
      _ = ((R x)ᴴ * R x) * R (x⁻¹ * y) := by rw [hR, one_mul]
      _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
  rewrite [hi, Fintype.sum_prod_type]
  rfl

theorem character_state (ρ : Representation ℂ G V) : State ρ.character := by
  refine ⟨?_, character_central ρ⟩
  obtain ⟨R,hR,ht⟩ := unitarize ρ
  let D := Fin (Module.finrank ℂ V)
  exact PD.of_gram (fun g t => R g t.2 t.1 : G → D × D → ℂ)
    (fun x y => (ht _).trans (trace_gram R hR x y))

theorem sum_squares {T : Type} [Fintype T] (u : G → T → ℂ) (f : G → ℂ)
    (he : ∀ x y, f (x⁻¹ * y) = ∑ i, star (u x i) * u y i) :
    (Fintype.card G : ℂ) * (∑ g, f g) =
      ∑ i, ((‖∑ g, u g i‖ ^ 2 : ℝ) : ℂ) := by
  have hr (x : G) : ∑ y, f (x⁻¹ * y) = ∑ y, f y := Equiv.sum_comp (Equiv.mulLeft x⁻¹) f
  calc
    _ = ∑ x, ∑ y, f (x⁻¹ * y) := by simp only [hr, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ x, ∑ i, ∑ y, star (u x i) * u y i := by
      simp only [he]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← norm_square, star_sum, sum_mul]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

variable {n : ℕ} (H : Subgroup (Perm (Fin n))) (ρ : Representation ℂ H V)
    {A : Matrix (Fin n) (Fin n) ℂ}

omit [FiniteDimensional ℂ V] in
/-- The conjugate word realizes the convention with the inverse on the left.
The factor on the left counts the translates of each relative group element. -/
theorem immanant_squares (v : Fin n → Fin n → ℂ)
    (hv : ∀ i j, A i j = ∑ k, star (v i k) * v j k)
    (R : H →* Matrix D D ℂ) (hR : ∀ g, (R g)ᴴ * R g = 1)
    (ht : ∀ g, ρ.character g = (R g).trace) :
    (Fintype.card H : ℂ) * (∑ g : H, ρ.character g * permMonomial A g.1) =
      ∑ w : Fin n → Fin n, ∑ t : D × D,
        ((‖∑ g : H, star (word v (w ∘ g.1)) * R g t.2 t.1‖ ^ 2 : ℝ) : ℂ) := by
  let u (g : H) (i : (Fin n → Fin n) × (D × D)) :=
    star (word v (i.1 ∘ g.1)) * R g i.2.2 i.2.1
  refine (sum_squares u (fun g => ρ.character g * permMonomial A g.1) ?_).trans (by
    rewrite [Fintype.sum_prod_type]
    rfl)
  intro x y
  change ρ.character (x⁻¹ * y) * mono A (x.1⁻¹ * y.1) = _
  rw [ht, trace_gram R hR, mono_words v hv]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [sum_mul]
  exact sum_congr rfl fun t _ => by simp only [u, star_mul, star_star]; ring

theorem immanant_nonneg (h : A.PosSemidef) : 0 ≤ normalizedImmanant H ρ A := by
  have he := (character_state ρ).pos.pair (mono_PD h H.subtype)
  have hd : 0 ≤ (Module.finrank ℂ V : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
    exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _), rfl⟩
  exact mul_nonneg hd he

theorem normalizedImmanant_im_eq_zero (h : A.PosSemidef) :
    (normalizedImmanant H ρ A).im = 0 :=
  (Complex.nonneg_iff.mp (immanant_nonneg H ρ h)).2.symm

theorem normalizedImmanant_re_nonneg (h : A.PosSemidef) :
    0 ≤ (normalizedImmanant H ρ A).re :=
  (Complex.nonneg_iff.mp (immanant_nonneg H ρ h)).1

theorem immanant_le_iff (h : A.PosSemidef) :
    normalizedImmanant H ρ A ≤ A.permanent ↔
      (normalizedImmanant H ρ A).re ≤ A.permanent.re := by
  simp [Complex.le_def, normalizedImmanant_im_eq_zero H ρ h, permanent_im_eq_zero h]

theorem trace_iff_complex : HasTraceDominance H ↔
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ H W), Representation.IsIrreducible σ →
      ∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef →
        normalizedImmanant H σ X ≤ X.permanent := by
  constructor
  · exact fun h W _ _ _ σ hσ X hX => (immanant_le_iff H σ hX).mpr (h W σ hσ X hX)
  · exact fun h W _ _ _ σ hσ X hX => (immanant_le_iff H σ hX).mp (h W σ hσ X hX)

theorem normalized_re :
    (normalizedImmanant H ρ A).re = (Module.finrank ℂ V : ℝ)⁻¹ *
      (eval ρ.character (fun g : H => mono A g.1)).re := by
  unfold normalizedImmanant
  rewrite [← Complex.ofReal_natCast, ← Complex.ofReal_inv, real_mul_re]
  rfl

end LiebGap2

end
