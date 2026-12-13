module

public import LiebGap2.FiniteSums

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset
open scoped Classical Matrix ComplexOrder

variable {G H I : Type} [Group G] [Group H]

def kernelMatrix (k : G → ℂ) : Matrix G G ℂ := fun x y => k (x⁻¹ * y)

def PD (k : G → ℂ) : Prop := (kernelMatrix k).PosSemidef

def Central (k : G → ℂ) : Prop := ∀ t g, k (t⁻¹ * g * t) = k g

structure State (k : G → ℂ) : Prop where
  pos : PD k
  center : Central k

def eval [Fintype G] (k f : G → ℂ) : ℂ := ∑ x, k x * f x

theorem PD.gram [Fintype G] {k : G → ℂ} (h : PD k) :
    ∃ v : G → G → ℂ, ∀ x y, k (x⁻¹ * y) = ∑ t, star (v x t) * v y t :=
  gram_vectors h

theorem PD.of_gram [Fintype G] {k : G → ℂ} [Fintype I] (v : G → I → ℂ)
    (h : ∀ x y, k (x⁻¹ * y) = ∑ t, star (v x t) * v y t) : PD k :=
  LiebGap2.of_gram v h

theorem PD.one [Fintype G] {k : G → ℂ} (h : PD k) : 0 ≤ k 1 := by
  obtain ⟨v,hv⟩ := h.gram
  have he := hv 1 1
  rw [inv_mul_cancel] at he
  rw [he]
  exact sum_nonneg fun i _ => by
    rw [norm_square, Complex.nonneg_iff]
    exact ⟨sq_nonneg _, rfl⟩

theorem PD.re_le [Fintype G] {k : G → ℂ} (h : PD k) (g : G) :
    (k g).re ≤ (k 1).re := by
  obtain ⟨v,hv⟩ := h.gram
  have he := mass_tangent (v 1) (v g) 1
  have hm (a : G) : mass (v a) = (k 1).re := by
    have ht := hv a a
    rw [inv_mul_cancel] at ht
    rewrite [← Complex.ofReal_re (mass (v a)), mass_cast, ht]
    rfl
  have hc : star (v 1) ⬝ᵥ v g = k g := by
    unfold dotProduct
    simpa only [Pi.star_apply, one_mul, inv_one] using (hv 1 g).symm
  rw [hc, hm, hm] at he
  linarith

theorem PD.prod [Fintype G] {k f : G → ℂ} (hk : PD k) (hf : PD f) :
    PD (fun g => k g * f g) := by
  obtain ⟨v,hv⟩ := hk.gram
  obtain ⟨w,hw⟩ := hf.gram
  apply PD.of_gram (fun x t => v x t.1 * w x t.2 : G → G × G → ℂ)
  intro x y
  rw [hv, hw, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [star_mul]; ring

theorem PD.pair [Fintype G] {k f : G → ℂ} (hk : PD k) (hf : PD f) :
    0 ≤ eval k f := double_nonneg (f := fun x => k x * f x) (hk.prod hf)

theorem PD.tensor [Fintype G] [Fintype I] [DecidableEq I] {k : G → ℂ} (h : PD k) :
    PD (fun x : I → G => ∏ i, k (x i)) := by
  obtain ⟨v,hv⟩ := h.gram
  apply PD.of_gram (fun x t => ∏ i, v (x i) (t i) : (I → G) → (I → G) → ℂ)
  intro x y
  simp only [Pi.mul_apply, Pi.inv_apply, hv, Fintype.prod_sum, prod_mul_distrib, star_prod]

theorem PD.sum [Fintype G] [Fintype I] {f : I → G → ℂ} (h : ∀ i, PD (f i)) :
    PD (fun g => ∑ i, f i g) := by
  choose v hv using fun i => (h i).gram
  apply PD.of_gram (fun x t => v t.1 x t.2 : G → I × G → ℂ)
  intro x y
  simp only [Fintype.sum_prod_type, hv]

theorem PD.pull [Fintype G] [Fintype H] {f : G → ℂ} (h : PD f) (p : H →* G) :
    PD (fun g => f (p g)) := by
  obtain ⟨v,hv⟩ := h.gram
  apply PD.of_gram (fun x => v (p x))
  intro x y
  rw [map_mul, map_inv, hv]

theorem mono_PD [Fintype G] [Fintype I] {A : Matrix I I ℂ} (ha : A.PosSemidef)
    (p : G →* Perm I) : PD (fun g => mono A (p g)) := by
  obtain ⟨v,hv⟩ := gram_vectors ha
  apply PD.of_gram (fun g w => star (word v (w ∘ p g)) : G → (I → I) → ℂ)
  intro x y
  rw [map_mul, map_inv, mono_words v hv]
  exact sum_congr rfl fun w _ => by rw [star_star, mul_comm]

theorem eval_real [Fintype G] {k f : G → ℂ} (hk : PD k) (hf : PD f) :
    (eval k f).im = 0 := (Complex.nonneg_iff.mp (hk.pair hf)).2.symm

def transfer [Fintype G] (p : G →* H) (k : G → ℂ) : H → ℂ := extendZero p k

theorem eval_transfer [Fintype G] [Fintype H] (p : G →* H) (k : G → ℂ) (f : H → ℂ) :
    eval (transfer p k) f = eval k (fun x => f (p x)) := by
  simp only [eval, transfer, extendZero, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem transfer_inj [Fintype G] (p : G →* H) (hi : Function.Injective p)
    (k : G → ℂ) : transfer p k 1 = k 1 := by
  unfold transfer
  simpa only [map_one] using extendZero_at hi k 1

theorem transfer_center [Fintype G] {p : G →* H} (hp : Function.Surjective p)
    {k : G → ℂ} (hk : Central k) : Central (transfer p k) := by
  intro t g
  obtain ⟨a,rfl⟩ := hp t
  unfold transfer extendZero
  let e := (Equiv.mulLeft a⁻¹).trans (Equiv.mulRight a)
  rw [← Equiv.sum_comp e (fun x => if p x = (p a)⁻¹ * g * p a then k x else 0)]
  apply sum_congr rfl
  intro i _
  change (if p (a⁻¹ * i * a) = _ then k (a⁻¹ * i * a) else _) = _
  simp only [map_mul, map_inv, mul_left_inj, mul_right_inj]
  rw [hk a i]

theorem transfer_bound [Fintype G] (p : G →* H) {k : G → ℂ} (hk : PD k) :
    (transfer p k 1).re ≤ (Fintype.card p.ker : ℝ) * (k 1).re := by
  unfold transfer extendZero
  rw [sum_support (fun x : p.ker => x.1) Subtype.val_injective]
  · simp only [show ∀ x : p.ker, p x.1 = 1 from fun x => x.2, ite_true, Complex.re_sum]
    calc
      _ ≤ ∑ _ : p.ker, (k 1).re := sum_le_sum fun x _ => hk.re_le x.1
      _ = _ := by simp
  · intro x hx
    exact ⟨⟨x, show p x = 1 from by by_contra h; exact hx (ite_eq_right h)⟩, rfl⟩

/-- Sum over a fibre of a homomorphism, with zero extension outside its image.
The extra coordinate records the common translate of the two group elements. -/
theorem PD.transfer [Fintype G] [Fintype H] {k : G → ℂ} (hk : PD k) (p : G →* H) :
    PD (LiebGap2.transfer p k) := by
  obtain ⟨v,hv⟩ := hk.gram
  let w : H → H × G → ℂ := fun x t =>
    ∑ a : G, if x * p a = t.1 then v a⁻¹ t.2 else 0
  have hw (x y : H) : (∑ t, star (w x t) * w y t) =
      (Fintype.card G : ℂ) * LiebGap2.transfer p k (x⁻¹ * y) := by
    let z (a b : G) (t : H × G) :=
      star (if x * p a = t.1 then v a⁻¹ t.2 else 0) *
        (if y * p b = t.1 then v b⁻¹ t.2 else 0)
    have hz (a b : G) : ∑ t, z a b t =
        if p (a * b⁻¹) = x⁻¹ * y then k (a * b⁻¹) else 0 := by
      have hc : p (a * b⁻¹) = x⁻¹ * y ↔ y * p b = x * p a := by
        rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
        exact eq_comm
      have ht : k (a * b⁻¹) = ∑ i, star (v a⁻¹ i) * v b⁻¹ i := by
        simpa only [inv_inv] using hv a⁻¹ b⁻¹
      rw [Fintype.sum_prod_type, sum_eq_single (x * p a)]
      · rw [hc]
        by_cases h : y * p b = x * p a <;> simp [z, h, ht]
      · intro u _ hu; simp [z, Ne.symm hu]
      · simp
    have hr (b : G) : ∑ a, ∑ t, z a b t = LiebGap2.transfer p k (x⁻¹ * y) := by
      simp only [hz]
      exact Equiv.sum_comp (Equiv.mulRight b⁻¹)
        (fun g => if p g = x⁻¹ * y then k g else 0)
    calc
      _ = ∑ t, ∑ b, ∑ a, z a b t := by
        simp only [w, star_sum, mul_sum]
        simp only [sum_mul, z]
      _ = ∑ b, ∑ a, ∑ t, z a b t := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp only [hr, sum_const, card_univ, nsmul_eq_mul]
  let r := Real.sqrt (Fintype.card G : ℝ)
  have hr : (r : ℂ) * r = (Fintype.card G : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card G : ℝ))]
    simp
  apply PD.of_gram (fun x t => w x t / (r : ℂ))
  intro x y
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    ← sum_div, hr]
  change _ = (∑ t, star (w x t) * w y t) / _
  rw [hw, mul_div_cancel_left₀ _ hn]

end LiebGap2

end
