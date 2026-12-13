module

public import LiebGap2.Positivity

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset SpecGate
open scoped Matrix ComplexOrder Classical

variable {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Tests for an unnormalised Hermitian function. -/
def Tests (f : G → ℂ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W), Representation.IsIrreducible ρ →
      0 ≤ (eval ρ.character f).re

/-- Restrict the trace tests to representations embedded in the given one. -/
def ConstituentTests (ρ : Representation ℂ G V) (f : G → ℂ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W), Representation.IsIrreducible σ →
    ∀ ι : W →ₗ[ℂ] V, Function.Injective ι →
      (∀ g w, ι (σ g w) = ρ g (ι w)) → 0 ≤ (eval σ.character f).re

omit [FiniteDimensional ℂ V] in
theorem ConstituentTests.restrict {ρ : Representation ℂ G V} {f : G → ℂ}
    (h : ConstituentTests ρ f) (S : Subrepresentation ρ) :
    ConstituentTests S.toRepresentation f := by
  intro W _ _ _ σ hσ ι hi he
  refine h W σ hσ (S.toSubmodule.subtype.comp ι) (Subtype.val_injective.comp hi) ?_
  intro g w
  exact congrArg Subtype.val (he g w)

def fourier (ρ : Representation ℂ G V) (f : G → ℂ) : Module.End ℂ V :=
  ∑ g, f g • ρ g

omit [FiniteDimensional ℂ V] in
theorem fourier_apply (ρ : Representation ℂ G V) (f : G → ℂ) (v : V) :
    fourier ρ f v = ∑ g, f g • ρ g v := by
  simp only [fourier, LinearMap.sum_apply, LinearMap.smul_apply]

omit [FiniteDimensional ℂ V] in
theorem fourier_trace (ρ : Representation ℂ G V) (f : G → ℂ) :
    LinearMap.trace ℂ V (fourier ρ f) = eval ρ.character f := by
  simp only [fourier, map_sum, map_smul, smul_eq_mul, eval, Representation.character,
    mul_comm]

omit [FiniteDimensional ℂ V] in
theorem fourier_restrict (ρ : Representation ℂ G V) (S : Subrepresentation ρ)
    (f : G → ℂ) (r : ℝ) (h : ∀ x : S.toSubmodule, fourier ρ f x = (r : ℂ) • (x : V)) :
    fourier S.toRepresentation f = (r : ℂ) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [fourier_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
    LinearMap.id_apply]
  exact (fourier_apply ρ f v).symm.trans (h v)

omit [FiniteDimensional ℂ V] [Fintype G] in
theorem simple_of_no_proper [Nontrivial V] (ρ : Representation ℂ G V)
    (h : ∀ S : Subrepresentation ρ, S = ⊥ ∨ S = ⊤) :
    Representation.IsIrreducible ρ := by
  have hn : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro he
    have ht := congrArg (fun S : Subrepresentation ρ => S.toSubmodule) he
    exact (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤) ht
  let _ : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥,⊤,hn⟩⟩
  have hs : IsSimpleOrder (Subrepresentation ρ) := { eq_bot_or_eq_top := h }
  exact hs

/-- Descend inside a scalar eigenspace. Each restriction has the very same scalar. -/
theorem ConstituentTests.scalar {f : G → ℂ} (r : ℝ)
    (ρ : Representation ℂ G V) [Nontrivial V] (hf : ConstituentTests ρ f)
    (hs : fourier ρ f = (r : ℂ) • LinearMap.id) : 0 ≤ r := by
  suffices ∀ n (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [Nontrivial W],
      Module.finrank ℂ W = n → ConstituentTests σ f →
      fourier σ f = (r : ℂ) • LinearMap.id → 0 ≤ r from
    this (Module.finrank ℂ V) V ρ rfl hf hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ σ _ hdim hf hs
    by_cases h : ∀ S : Subrepresentation σ, S = ⊥ ∨ S = ⊤
    · have ht := hf W σ (simple_of_no_proper σ h) LinearMap.id
        (fun _ _ hxy => hxy) (fun _ _ => rfl)
      rw [← fourier_trace, hs, map_smul, LinearMap.trace_id, smul_eq_mul,
        real_mul_re, Complex.natCast_re] at ht
      have hp : 0 < (Module.finrank ℂ W : ℝ) := by exact_mod_cast Module.finrank_pos
      exact nonneg_of_mul_nonneg_left ht hp
    push Not at h
    obtain ⟨S,hb,ht⟩ := h
    have hne : S.toSubmodule ≠ ⊥ := by
      intro he
      apply hb
      ext x
      change x ∈ S.toSubmodule ↔ x ∈ (⊥ : Submodule ℂ W)
      rw [he]
    have hlt : S.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr (by
      intro he
      apply ht
      ext x
      change x ∈ S.toSubmodule ↔ x ∈ (⊤ : Submodule ℂ W)
      rw [he])
    let _ : Nontrivial S.toSubmodule := (Submodule.nontrivial_iff_ne_bot.mpr hne)
    have hlt' : Module.finrank ℂ S.toSubmodule < Module.finrank ℂ W := by
      simpa using Submodule.finrank_lt_finrank_of_lt hlt
    exact ih (Module.finrank ℂ S.toSubmodule) (hdim ▸ hlt')
      S.toSubmodule S.toRepresentation rfl (hf.restrict S)
      (fourier_restrict σ S f r (fun x => by rewrite [hs]; rfl))

def shifts (G : Type) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g :=
    { toFun := fun w i => w (i * g)
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  map_one' := by
    apply LinearMap.ext
    intro w
    funext i
    change w (i * 1) = w i
    rw [mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro w
    funext i
    exact congrArg w (mul_assoc i g h).symm

theorem fourier_shifts (f : G → ℂ) (w : G → ℂ) :
    fourier (shifts G) f w = kernelMatrix f *ᵥ w := by
  rw [fourier_apply]
  funext i
  rw [Finset.sum_apply]
  change (∑ g, f g * w (i * g)) = ∑ j, f (i⁻¹ * j) * w j
  rw [← Equiv.sum_comp (Equiv.mulLeft i) (fun j => f (i⁻¹ * j) * w j)]
  exact sum_congr rfl fun g _ => by simp

omit [FiniteDimensional ℂ V] in
theorem fourier_comm (ρ : Representation ℂ G V) {f : G → ℂ} (hc : Central f)
    (t : G) : fourier ρ f * ρ t = ρ t * fourier ρ f := by
  unfold fourier
  rw [sum_mul, mul_sum]
  let e := (Equiv.mulLeft t⁻¹).trans (Equiv.mulRight t)
  rw [← Equiv.sum_comp e (fun x => ρ t * (f x • ρ x))]
  apply sum_congr rfl
  intro g _
  change _ = ρ t * (f (t⁻¹ * g * t) • ρ (t⁻¹ * g * t))
  rw [hc, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ← mul_assoc,
    mul_inv_cancel_left]

theorem ConstituentTests.on_vector {f : G → ℂ} {ρ : Representation ℂ G V}
    (ht : ConstituentTests ρ f) (hc : Central f) (r : ℝ) (x : V) (hx : x ≠ 0)
    (he : fourier ρ f x = (r : ℂ) • x) : 0 ≤ r := by
  let S : Subrepresentation ρ :=
    ⟨LinearMap.ker (fourier ρ f - (r : ℂ) • LinearMap.id), by
        intro g y hy
        change fourier ρ f y - (r : ℂ) • y = 0 at hy
        change fourier ρ f (ρ g y) - (r : ℂ) • ρ g y = 0
        have h := DFunLike.congr_fun (fourier_comm ρ hc g) y
        change fourier ρ f (ρ g y) = ρ g (fourier ρ f y) at h
        rw [h, sub_eq_zero.mp hy, map_smul, sub_self]⟩
  have hm : x ∈ S.toSubmodule := sub_eq_zero.mpr he
  let _ : Nontrivial S.toSubmodule := ⟨⟨⟨x,hm⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  exact ConstituentTests.scalar r S.toRepresentation (ht.restrict S)
    (fourier_restrict ρ S f r fun v => sub_eq_zero.mp v.2)

theorem Tests.positive {f : G → ℂ} (ht : Tests f) (hc : Central f)
    (hi : ∀ g, f g⁻¹ = star (f g)) : PD f := by
  have hh : (kernelMatrix f).IsHermitian := by
    apply Matrix.ext
    intro i j
    change star (f (j⁻¹ * i)) = f (i⁻¹ * j)
    rw [← hi, mul_inv_rev, inv_inv]
  apply hh.posSemidef_iff_eigenvalues_nonneg.mpr
  intro j
  let w : G → ℂ := ⇑(hh.eigenvectorBasis j)
  have hn : w ≠ 0 := by
    intro hz
    apply hh.eigenvectorBasis.orthonormal.ne_zero j
    ext i : 1
    exact congrFun hz i
  have hs : ConstituentTests (shifts G) f := fun W _ _ _ σ hσ _ _ _ => ht W σ hσ
  refine hs.on_vector hc (hh.eigenvalues j) w hn ?_
  rw [fourier_shifts]
  exact hh.mulVec_eigenvectorBasis j

def averageClass (f : G → ℂ) (g : G) := ∑ t, f (t⁻¹ * g * t)

theorem average_center (f : G → ℂ) : Central (averageClass f) := by
  intro a g
  unfold averageClass
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun t => f (t⁻¹ * g * t))]
  apply sum_congr rfl
  intro t _
  change _ = f ((a * t)⁻¹ * g * (a * t))
  congr 1
  group

theorem average_eval {k : G → ℂ} (hc : Central k) (f : G → ℂ) :
    eval k (averageClass f) = (Fintype.card G : ℂ) * eval k f := by
  have ht (t : G) : ∑ g, k g * f (t⁻¹ * g * t) = eval k f := by
    let e := (Equiv.mulLeft t⁻¹).trans (Equiv.mulRight t)
    unfold eval
    rw [← Equiv.sum_comp e (fun g => k g * f g)]
    exact sum_congr rfl fun g _ => congrArg (fun z => z * f (t⁻¹ * g * t)) (hc t g).symm
  calc
    eval k (averageClass f) = ∑ g, ∑ t, k g * f (t⁻¹ * g * t) := by
      simp only [eval, averageClass, mul_sum]
    _ = ∑ t, ∑ g, k g * f (t⁻¹ * g * t) := sum_comm
    _ = (Fintype.card G : ℂ) * eval k f := by
      simp only [ht, sum_const, card_univ, nsmul_eq_mul]

theorem Tests.state {f k : G → ℂ} (ht : Tests f) (hi : ∀ g, f g⁻¹ = star (f g))
    (hk : State k) : 0 ≤ (eval k f).re := by
  have ht' : Tests (averageClass f) := by
    intro W _ _ _ ρ hρ
    rw [average_eval (character_central ρ), ← Complex.ofReal_natCast, real_mul_re]
    exact mul_nonneg (by positivity) (ht W ρ hρ)
  have hi' (g : G) : averageClass f g⁻¹ = star (averageClass f g) := by
    rw [averageClass, averageClass, star_sum]
    exact sum_congr rfl fun t _ => by rw [← hi, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have hs := (Complex.nonneg_iff.mp (hk.pos.pair (ht'.positive (average_center f) hi'))).1
  rw [average_eval hk.center, ← Complex.ofReal_natCast, real_mul_re] at hs
  exact nonneg_of_mul_nonneg_right hs (by positivity)

end LiebGap2

end
