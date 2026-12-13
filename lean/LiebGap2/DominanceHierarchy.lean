module

public import LiebGap2.Dominance

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset SpecGate
open scoped Classical Matrix ComplexOrder

variable {I G : Type} [Fintype I] [Group G] [Fintype G]

theorem dot_cs (x y : I → ℂ) : ‖star x ⬝ᵥ y‖ ^ 2 ≤ mass x * mass y := by
  have h : ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    unfold dotProduct
    simpa only [Pi.star_apply, norm_mul, norm_star] using
      norm_sum_le (univ : Finset I) (fun i => star (x i) * y i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem PD.norm_le {k : G → ℂ} (hk : PD k) (g : G) : ‖k g‖ ≤ (k 1).re := by
  obtain ⟨v,hv⟩ := hk.gram
  have hm (a : G) : mass (v a) = (k 1).re := by
    have ht := hv a a
    rw [inv_mul_cancel] at ht
    rewrite [← Complex.ofReal_re (mass (v a)), mass_cast, ht]
    rfl
  have he : star (v 1) ⬝ᵥ v g = k g := by
    unfold dotProduct
    simpa only [Pi.star_apply, inv_one, one_mul] using (hv 1 g).symm
  have h := dot_cs (v 1) (v g)
  rw [he, hm, hm] at h
  rw [← pow_two] at h
  exact le_of_sq_le_sq h (Complex.nonneg_iff.mp hk.one).1

def Strong (H : Subgroup (Perm I)) [DecidableEq I] : Prop :=
  ∀ A : Matrix I I ℂ, A.PosSemidef → ∀ k : H → ℂ, PD k →
    (eval k (fun g => mono A g.1)).re ≤ (k 1).re * A.permanent.re

omit [Fintype G] in
theorem unitary_rel [DecidableEq I] (R : G →* Matrix I I ℂ)
    (hu : ∀ g, (R g)ᴴ * R g = 1) (g h : G) :
    (R g)ᴴ * R h = R (g⁻¹ * h) := by
  calc
    _ = (R g)ᴴ * (R g * R (g⁻¹ * h)) := by rw [← map_mul, mul_inv_cancel_left]
    _ = _ := by rw [← mul_assoc, hu, one_mul]

theorem vector_pd [DecidableEq I] (R : G →* Matrix I I ℂ)
    (hu : ∀ g, (R g)ᴴ * R g = 1) (x : I → ℂ) :
    PD (fun g => star x ⬝ᵥ (R g *ᵥ x)) := by
  apply PD.of_gram (fun g => R g *ᵥ x)
  intro g h
  change star x ⬝ᵥ (R (g⁻¹ * h) *ᵥ x) = star (R g *ᵥ x) ⬝ᵥ (R h *ᵥ x)
  rw [← unitary_rel R hu, ← Matrix.mulVec_mulVec, adjoint_dot,
    Matrix.conjTranspose_conjTranspose]

theorem vector_eval [DecidableEq I] (R : G →* Matrix I I ℂ) (f : G → ℂ) (x : I → ℂ) :
    star x ⬝ᵥ ((∑ g, f g • R g) *ᵥ x) =
      eval (fun g => star x ⬝ᵥ (R g *ᵥ x)) f := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, eval, mul_comm]

def shift {d : ℕ} (e : Fin d ≃ G) (g : G) : Perm (Fin d) :=
  (e.trans (Equiv.mulRight g)).trans e.symm

/-- Right translation on the enumerated regular representation. -/
def regular {d : ℕ} (e : Fin d ≃ G) : G →* Matrix (Fin d) (Fin d) ℂ where
  toFun g := (shift e g).permMatrix ℂ
  map_one' := by
    have he : shift e 1 = 1 := by apply Equiv.ext; intro i; simp [shift]
    rw [he, Matrix.permMatrix_one]
  map_mul' g h := by
    have he : shift e (g*h) = shift e h * shift e g := by
      apply Equiv.ext
      intro i
      simp [shift, mul_assoc]
    rw [he, Matrix.permMatrix_mul]

omit [Fintype G] in
theorem regular_unitary {d : ℕ} (e : Fin d ≃ G) (g : G) :
    (regular e g)ᴴ * regular e g = 1 := by
  change ((shift e g).permMatrix ℂ)ᴴ * (shift e g).permMatrix ℂ = 1
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

omit [Fintype G] in
theorem regular_apply {d : ℕ} (e : Fin d ≃ G) (x : G → ℂ) (g : G) (i : Fin d) :
    (regular e g *ᵥ (x ∘ e)) i = x (e i * g) := by
  change ((shift e g).permMatrix ℂ *ᵥ (x ∘ e)) i = _
  rw [Matrix.permMatrix_mulVec]
  change x (e (e.symm (e i * g))) = _
  rw [e.apply_symm_apply]

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

theorem vector_iff_strong : HasVectorDominance H ↔ Strong H := by
  constructor
  · intro hb A ha k hk
    obtain ⟨v,hv⟩ := hk.gram
    let e := (Fintype.equivFin H).symm
    let x (t : H) (i : H) := v i t
    let F (t g : H) := star (x t ∘ e) ⬝ᵥ (regular e g *ᵥ (x t ∘ e))
    have hf (g : H) : ∑ t, F t g = (Fintype.card H : ℂ) * k g := by
      simp only [F, dotProduct, Pi.star_apply, Function.comp_apply, regular_apply]
      rw [sum_comm]
      have he (i : Fin (Fintype.card H)) :
          ∑ t, star (x t (e i)) * x t (e i * g) = k g := by
        simpa only [inv_mul_cancel_left] using (hv (e i) (e i * g)).symm
      simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    let f := fun g : H => mono A g.1
    have h (t : H) : (eval (F t) f).re ≤ (F t 1).re * A.permanent.re := by
      have ht := hb A ha _ (regular e) (regular_unitary e) (x t ∘ e)
      rw [vector_eval, mul_comm A.permanent.re] at ht
      have h1 : (F t 1).re = mass (x t ∘ e) := by
        unfold F
        rw [map_one, Matrix.one_mulVec, ← mass_cast, Complex.ofReal_re]
      rw [h1]
      exact ht
    have hs := sum_le_sum (s := univ) (fun t _ => h t)
    rw [← Complex.re_sum, ← sum_mul, ← Complex.re_sum, hf] at hs
    have hv' : ∑ t, eval (F t) f = (Fintype.card H : ℂ) * eval k f := by
      unfold eval
      rw [sum_comm, mul_sum]
      simp only [← sum_mul, hf, mul_assoc]
    rw [hv', ← Complex.ofReal_natCast, real_mul_re, real_mul_re, mul_assoc] at hs
    exact le_of_mul_le_mul_left hs (by positivity)
  · intro hb A ha d R hu x
    have h := hb A ha _ (vector_pd R hu x)
    rw [map_one, Matrix.one_mulVec, ← mass_cast, Complex.ofReal_re, mul_comm (mass x)] at h
    rw [vector_eval]
    exact h

theorem absolute_strong (h : HasAbsoluteDominance H) : Strong H := by
  intro A ha k hk
  rw [eval, Complex.re_sum]
  calc
    _ ≤ ∑ g : H, (k 1).re * ‖mono A g.1‖ := by
      apply sum_le_sum
      intro g _
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hk.norm_le g) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h A ha) (Complex.nonneg_iff.mp hk.one).1

theorem Strong.trace (h : Strong H) : HasTraceDominance H :=
  trace_iff_bound.mpr fun A ha k hk => h A ha k hk.pos

theorem Strong.sub {K : Subgroup (Perm (Fin n))} (hle : K ≤ H) (h : Strong H) : Strong K := by
  intro A ha k hk
  let p := Subgroup.inclusion hle
  have hi : Function.Injective p := Subgroup.inclusion_injective hle
  have hs := h A ha _ (hk.transfer p)
  rw [eval_transfer, transfer_inj p hi] at hs
  exact hs

theorem conj_mono (σ g : Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℂ) :
    mono A (σ * g * σ⁻¹) = mono (A.submatrix σ σ) g :=
  mono_transport σ (fun _ _ => rfl) (by intro i; simp)

theorem conjugate_test (σ : Perm (Fin n)) {A : Matrix (Fin n) (Fin n) ℂ}
    {k : H.map (MulAut.conj σ).toMonoidHom → ℂ} (hk : PD k)
    (hb : ∀ f : H → ℂ, PD f → (Central k → Central f) →
      (eval f (fun g => mono (A.submatrix σ σ) g.1)).re ≤ (f 1).re * A.permanent.re) :
    (eval k (fun g => mono A g.1)).re ≤ (k 1).re * A.permanent.re := by
  let p : H →* H.map (MulAut.conj σ).toMonoidHom :=
    ((MulAut.conj σ).toMonoidHom.comp H.subtype).codRestrict _
      (fun g => Subgroup.mem_map_of_mem _ g.2)
  have hi : Function.Injective p := fun _ _ h =>
    Subtype.ext ((MulAut.conj σ).injective (congrArg Subtype.val h))
  have hs : Function.Surjective p := by
    rintro ⟨_,g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩
  have ht := hb _ (hk.pull p) (by
    intro hc t g
    dsimp only
    rw [map_mul, map_mul, map_inv, hc])
  rw [map_one] at ht
  unfold eval
  rw [← Equiv.sum_comp (Equiv.ofBijective p ⟨hi,hs⟩) (fun g => k g * mono A g.1)]
  have he (x : H) : mono A (p x).1 = mono (A.submatrix σ σ) x.1 := conj_mono σ x.1 A
  change (∑ x : H, k (p x) * mono A (p x).1).re ≤ _
  simp only [he]
  exact ht

theorem hierarchy : SpecGate.dominance_hierarchy := by
  intro n H
  refine ⟨fun h => vector_iff_strong.mpr (absolute_strong h),
    fun h => (vector_iff_strong.mp h).trace,
    fun _ hle h => vector_iff_strong.mpr ((vector_iff_strong.mp h).sub hle), ?_⟩
  intro σ
  constructor
  · intro h
    apply trace_iff_bound.mpr
    intro A ha k hk
    apply conjugate_test (H := H) (A := A) σ hk.pos
    intro f hf hc
    rw [per_transport (A := A.submatrix σ σ) (B := A) σ (fun _ _ => rfl)]
    exact bound_of_trace h _ (ha.submatrix σ) f ⟨hf,hc hk.center⟩
  · intro h
    apply vector_iff_strong.mpr
    intro A ha k hk
    apply conjugate_test (H := H) (A := A) σ hk
    intro f hf _
    rw [per_transport (A := A.submatrix σ σ) (B := A) σ (fun _ _ => rfl)]
    exact vector_iff_strong.mp h _ (ha.submatrix σ) f hf

theorem averaging : SpecGate.clifford_coset_averaging := by
  intro n J K h r _ A ha V _ _ _ ρ
  let Q := K ⧸ J.subgroupOf K
  let B (i : Q) := A.submatrix (r i).1 (r i).1
  have hp (i : Q) : (B i).PosSemidef ∧ (B i).permanent = A.permanent :=
    ⟨ha.submatrix _, (per_transport (A := B i) (B := A) (r i).1 (fun _ _ => rfl)).symm⟩
  let p (i : Q) (y : J) : K := r i * Subgroup.inclusion h y * (r i)⁻¹
  have he (i : Q) (y : J) :
      (∑ x : K, (if (r i).1 * y.1 * (r i).1⁻¹ = x.1 then ρ.character y else 0) *
        permMonomial A x.1) = ρ.character y * permMonomial (B i) y.1 := by
    rw [sum_eq_single (p i y)]
    · simp only [show (r i).1 * y.1 * (r i).1⁻¹ = (p i y).1 from rfl, ite_true]
      exact congrArg (ρ.character y * ·) (conj_mono (r i).1 y.1 A)
    · intro x _ hx
      simp only [show (r i).1 * y.1 * (r i).1⁻¹ ≠ x.1 from fun hxy => hx (Subtype.ext hxy.symm),
        ite_false, zero_mul]
    · simp
  have hs : (∑ x : K, (∑ i : Q, ∑ y : J,
        if (r i).1 * y.1 * (r i).1⁻¹ = x.1 then ρ.character y else 0) * permMonomial A x.1) =
      ∑ i : Q, ∑ y : J, ρ.character y * permMonomial (B i) y.1 := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun y _ => he i y
  refine ⟨hp, ?_, ?_⟩
  · rw [hs]
    exact congrArg ((Fintype.card Q : ℂ)⁻¹ * ·)
      (mul_sum univ (fun i : Q => ∑ y : J, ρ.character y * permMonomial (B i) y.1)
        (Module.finrank ℂ V : ℂ)⁻¹)
  · intro hb
    rw [hs]
    change (((Fintype.card Q : ℂ)⁻¹) * _).re ≤ _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, real_mul_re]
    apply (inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card Q : ℝ))).mpr
    rw [mul_sum, Complex.re_sum]
    calc
      _ ≤ ∑ _ : Q, A.permanent.re := by
        apply sum_le_sum
        intro i _
        exact ((bound_of_trace hb).all_reps V ρ (B i) (hp i).1).trans_eq
          (congrArg Complex.re (hp i).2)
      _ = _ := by simp

end LiebGap2

end
