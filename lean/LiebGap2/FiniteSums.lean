module

public import LiebGap2.Gram

@[expose] public section

noncomputable section

namespace LiebGap2

open scoped Classical Matrix
open Finset Equiv

variable {I J R : Type} [Fintype I] [Fintype J]

theorem sum_support [AddCommMonoid R] (e : I → J) (he : Function.Injective e)
    (f : J → R) (h : ∀ j, f j ≠ 0 → ∃ i, e i = j) :
    ∑ j, f j = ∑ i, f (e i) := by
  refine Eq.trans (b := ∑ j ∈ univ.image e, f j) ?_ (sum_image he.injOn)
  refine (sum_subset (subset_univ _) ?_).symm
  intro j _ hj
  by_contra hn
  obtain ⟨i, rfl⟩ := h j hn
  exact hj (mem_image_of_mem _ (mem_univ _))

def extendZero (e : I → J) (x : I → ℂ) (j : J) : ℂ :=
  ∑ i, if e i = j then x i else 0

omit [Fintype J] in
theorem extendZero_at {e : I → J} (he : Function.Injective e) (x : I → ℂ) (i : I) :
    extendZero e x (e i) = x i := by
  simp [extendZero, he.eq_iff]

omit [Fintype J] in
theorem extendZero_support (e : I → J) (x : I → ℂ) (j : J)
    (h : extendZero e x j ≠ 0) : ∃ i, e i = j := by
  by_contra! he
  exact h (by simp [extendZero, he])

def mass (x : I → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem mass_extend {e : I → J} (he : Function.Injective e) (x : I → ℂ) :
    mass (extendZero e x) = mass x := by
  unfold mass
  rw [sum_support e he]
  · simp only [extendZero_at he]
  · intro j hj
    exact extendZero_support e x j (fun h => hj (by simp [h]))

theorem form_extend {e : I → J} (he : Function.Injective e)
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (h : ∀ i k, B (e i) (e k) = A i k)
    (x : I → ℂ) :
    star (extendZero e x) ⬝ᵥ (B *ᵥ extendZero e x) = star x ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
  rw [sum_support e he]
  · apply sum_congr rfl
    intro i _
    rw [extendZero_at he]
    congr 1
    rw [sum_support e he]
    · simp only [h, extendZero_at he]
    · exact fun j hj => extendZero_support e x j (fun hz => hj (by rw [hz, mul_zero]))
  · exact fun j hj => extendZero_support e x j (fun hz => hj (by rw [hz, star_zero, zero_mul]))

theorem mass_cast (x : I → ℂ) : (mass x : ℂ) = star x ⬝ᵥ x := by
  simp only [mass, Complex.ofReal_sum, dotProduct, Pi.star_apply, norm_square]

theorem adjoint_dot (B : Matrix I J ℂ) (x : I → ℂ) (y : J → ℂ) :
    star x ⬝ᵥ (B *ᵥ y) = star (Bᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_star, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem gram_form (B : Matrix I J ℂ) (x : I → ℂ) :
    (star x ⬝ᵥ ((B * Bᴴ) *ᵥ x)).re = mass (Bᴴ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, adjoint_dot, ← mass_cast, Complex.ofReal_re]

theorem mass_tangent (x y : I → ℂ) (c : ℝ) :
    2 * c * (star x ⬝ᵥ y).re ≤ mass x + c ^ 2 * mass y := by
  rw [dotProduct, Complex.re_sum, mass, mass, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg ((x i).re - c * (y i).re), sq_nonneg ((x i).im - c * (y i).im)]

theorem rayleigh_transfer (B : Matrix I J ℂ) (y : J → ℂ) {c : ℝ}
    (hc : 0 ≤ c) (h : c * mass y ≤ mass (B *ᵥ y)) :
    c * mass (B *ᵥ y) ≤ (star (B *ᵥ y) ⬝ᵥ ((B * Bᴴ) *ᵥ (B *ᵥ y))).re := by
  have ht := mass_tangent (Bᴴ *ᵥ (B *ᵥ y)) y c
  rw [← adjoint_dot, ← mass_cast, Complex.ofReal_re] at ht
  rw [gram_form]
  nlinarith [mul_le_mul_of_nonneg_left h hc]

end LiebGap2

end
