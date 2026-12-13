module

public import LiebGap2.Constituents

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset SpecGate
open scoped Classical Matrix ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I]
  [Group G] [Fintype G]

def Bound (H : Subgroup (Perm I)) : Prop :=
  ∀ A : Matrix I I ℂ, A.PosSemidef → ∀ k : H → ℂ, State k →
    (eval k (fun g => mono A g.1)).re ≤ (k 1).re * A.permanent.re

def deficit (f : G → ℂ) (p : ℝ) (x : G) : ℂ := (if x = 1 then (p : ℂ) else 0) - f x

theorem deficit_eval (k f : G → ℂ) (p : ℝ) :
    (eval k (deficit f p)).re = (k 1).re * p - (eval k f).re := by
  simp [deficit, eval, mul_sub, sum_sub_distrib, mul_ite]

omit [Fintype G] in
theorem deficit_star {f : G → ℂ} {p : ℝ} (hf : ∀ x, f x⁻¹ = star (f x)) (x : G) :
    deficit f p x⁻¹ = star (deficit f p x) := by
  rw [deficit, deficit, hf, star_sub]
  by_cases hx : x = 1 <;> simp [hx]

theorem state_bound {f : G → ℂ} {p : ℝ} (hf : ∀ x, f x⁻¹ = star (f x))
    (ht : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Representation.IsIrreducible ρ →
      (eval ρ.character f).re ≤ (Module.finrank ℂ V : ℝ) * p)
    {k : G → ℂ} (hk : State k) :
    (eval k f).re ≤ (k 1).re * p := by
  have hs : Tests (deficit f p) := by
    intro V _ _ _ ρ hρ
    rw [deficit_eval, Representation.char_one, Complex.natCast_re, sub_nonneg]
    exact ht V ρ hρ
  have he := hs.state (deficit_star hf) hk
  rwa [deficit_eval, sub_nonneg] at he

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

theorem unnormalize_le {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ H V}
    {A : Matrix (Fin n) (Fin n) ℂ} (hb : (normalizedImmanant H ρ A).re ≤ A.permanent.re) :
    (eval ρ.character (fun g : H => mono A g.1)).re ≤
      (Module.finrank ℂ V : ℝ) * A.permanent.re := by
  rw [normalized_re] at hb
  by_cases hp : 0 < Module.finrank ℂ V
  · exact (inv_mul_le_iff₀ (by exact_mod_cast hp : 0 < (Module.finrank ℂ V : ℝ))).mp hb
  have hn : Module.finrank ℂ V = 0 := Nat.eq_zero_of_not_pos hp
  let _ : Subsingleton V := Module.finrank_zero_iff.mp hn
  have hz (x : H) : ρ.character x = 0 := by
    unfold Representation.character
    rw [show ρ x = 0 from Subsingleton.elim _ _, map_zero]
  simp [eval, hz, hn]

theorem bound_of_trace (h : HasTraceDominance H) : Bound H := by
  intro A ha k hk
  refine state_bound (f := fun g : H => mono A g.1) (fun x => mono_inv ha.isHermitian x.1) ?_ hk
  exact fun V _ _ _ ρ hρ => unnormalize_le (h V ρ hρ A ha)

theorem Bound.all_reps (h : Bound H) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V)
    (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.PosSemidef) :
    (normalizedImmanant H ρ A).re ≤ A.permanent.re := by
  rw [normalized_re]
  have hb := h A ha ρ.character (character_state ρ)
  rw [Representation.char_one, Complex.natCast_re] at hb
  by_cases hp : 0 < Module.finrank ℂ V
  · exact (inv_mul_le_iff₀ (by exact_mod_cast hp : 0 < (Module.finrank ℂ V : ℝ))).mpr hb
  rw [Nat.eq_zero_of_not_pos hp, Nat.cast_zero, inv_zero, zero_mul]
  exact permanent_re_nonneg ha

theorem trace_iff_bound : HasTraceDominance H ↔ Bound H :=
  ⟨bound_of_trace, fun h V _ _ _ ρ _ => h.all_reps V ρ⟩

/-- A strict violation is witnessed inside the original representation.
The last conjunct supplies the injective intertwiner. -/
theorem irreducible_failure {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V)
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosSemidef)
    (hv : A.permanent.re < (normalizedImmanant H ρ A).re) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (σ : Representation ℂ H W), Representation.IsIrreducible σ ∧
        A.permanent.re < (normalizedImmanant H σ A).re ∧
        ∃ ι : W →ₗ[ℂ] V, Function.Injective ι ∧ ∀ g w, ι (σ g w) = ρ g (ι w) := by
  by_contra h
  let f := fun g : H => mono A g.1
  have ht : ConstituentTests ρ (deficit f A.permanent.re) := by
    intro W _ _ _ σ hs ι hι he
    rw [deficit_eval, Representation.char_one, Complex.natCast_re, sub_nonneg]
    exact unnormalize_le (ρ := σ) (A := A) (le_of_not_gt fun hσ =>
      h ⟨W, inferInstance, inferInstance, inferInstance, σ, hs, hσ, ι, hι, he⟩)
  have hi (g : H) : f g⁻¹ = star (f g) := mono_inv ha.isHermitian g.1
  have hb := ht.trace (deficit_star hi)
  rw [deficit_eval, Representation.char_one, Complex.natCast_re, sub_nonneg] at hb
  apply hv.not_ge
  rw [normalized_re]
  by_cases hp : 0 < Module.finrank ℂ V
  · exact (inv_mul_le_iff₀ (by exact_mod_cast hp : 0 < (Module.finrank ℂ V : ℝ))).mpr hb
  rw [Nat.eq_zero_of_not_pos hp, Nat.cast_zero, inv_zero, zero_mul]
  exact permanent_re_nonneg ha

theorem Bound.on_range (p : G →* Perm I) (hb : Bound p.range)
    {A : Matrix I I ℂ} (ha : A.PosSemidef) {k : G → ℂ} (hk : State k) :
    (eval k (fun g => mono A (p g))).re ≤
      (Fintype.card p.ker : ℝ) * (k 1).re * A.permanent.re := by
  let q := p.rangeRestrict
  have hq : Function.Surjective q := by
    rintro ⟨y,x,hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have he := hb A ha (transfer q k) ⟨hk.pos.transfer q, transfer_center hq hk.center⟩
  have he' : (eval k (fun g => mono A (p g))).re ≤ (transfer q k 1).re * A.permanent.re := by
    have htr := eval_transfer q k (fun g : p.range => mono A g.1)
    convert he using 2
    convert htr.symm
    rfl
  have hc : q.ker = p.ker := by
    ext x
    change q x = 1 ↔ p x = 1
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hl' : (transfer q k 1).re ≤ (Fintype.card p.ker : ℝ) * (k 1).re := by
    have hl := transfer_bound q hk.pos
    have hcard : Fintype.card q.ker = Fintype.card p.ker :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => by rw [hc])
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (Complex.nonneg_iff.mp hk.pos.one).1)
    exact Nat.cast_le.mpr (by convert hcard.le)
  exact he'.trans (mul_le_mul_of_nonneg_right hl' (permanent_re_nonneg ha))

theorem Bound.injective (p : G →* Perm I) (hb : Bound p.range)
    (hp : Function.Injective p) {A : Matrix I I ℂ} (ha : A.PosSemidef)
    {k : G → ℂ} (hk : State k) :
    (eval k (fun g => mono A (p g))).re ≤ (k 1).re * A.permanent.re := by
  have he := Bound.on_range p hb ha hk
  have hc : Fintype.card p.ker = 1 := Fintype.card_eq_one_iff.mpr
    ⟨1, fun x => Subtype.ext (hp ((show p x.1 = 1 from x.2).trans (map_one p).symm))⟩
  rwa [hc, Nat.cast_one, one_mul] at he

end LiebGap2

end
