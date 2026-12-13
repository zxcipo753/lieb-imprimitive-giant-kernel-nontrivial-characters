module

public import LiebGap2.SpecGates

@[expose] public section

noncomputable section

namespace LiebGap2.Cover

open Finset
open scoped Classical

variable {I J X Y : Type}

theorem pow_prod (s : Finset I) (a : I → ℝ) (p : ℝ) (h : ∀ i, 0 ≤ a i) :
    (∏ i ∈ s, a i) ^ p = ∏ i ∈ s, a i ^ p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (h i) (prod_nonneg fun j _ => h j), ih]

/-- Weighted Hölder with arbitrary upper masses. Zero weights impose no restriction. -/
theorem holder [Fintype J] [Fintype X] (w : J → ℝ) (a : X → J → ℝ) (z : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (ha : ∀ x j, 0 ≤ a x j) (hz : ∀ j, 0 ≤ z j)
    (hb : ∀ j, 0 < w j → ∑ x, a x j ≤ z j) :
    (∑ x, ∏ j, a x j ^ w j) ≤ ∏ j, z j ^ w j := by
  let u := fun x j => a x j / z j
  have hu (x : X) (j : J) : 0 ≤ u x j := div_nonneg (ha x j) (hz j)
  have he (x : X) (j : J) : a x j ^ w j = u x j ^ w j * z j ^ w j := by
    rw [← Real.mul_rpow (hu x j) (hz j)]
    rcases (hw j).eq_or_lt with h|h
    · simp [← h]
    by_cases h0 : z j = 0
    · have hl := (single_le_sum (s := univ) (f := fun y => a y j)
        (fun y _ => ha y j) (mem_univ x)).trans (hb j h)
      rw [h0] at hl
      rw [h0, mul_zero, le_antisymm hl (ha x j)]
    · rw [show u x j * z j = a x j from div_mul_cancel₀ _ h0]
  have hs (j : J) : w j * ∑ x, u x j ≤ w j := by
    rcases (hw j).eq_or_lt with h|h
    · simp [← h]
    apply mul_le_of_le_one_right (hw j)
    unfold u
    rw [← sum_div]
    rcases (hz j).eq_or_lt with h0|h0
    · simp [← h0]
    exact (div_le_one h0).mpr (hb j h)
  have hh : ∑ x, ∏ j, u x j ^ w j ≤ 1 := by
    calc
      _ ≤ ∑ x, ∑ j, w j * u x j := sum_le_sum fun x _ =>
        Real.geom_mean_le_arith_mean_weighted univ w (u x) (fun j _ => hw j) ht
          (fun j _ => hu x j)
      _ = ∑ j, w j * ∑ x, u x j := by rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ j, w j := sum_le_sum fun j _ => hs j
      _ = 1 := ht
  calc
    _ = (∑ x, ∏ j, u x j ^ w j) * ∏ j, z j ^ w j := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by rw [← prod_mul_distrib]; exact prod_congr rfl fun j _ => he x j
    _ ≤ _ := mul_le_of_le_one_left (prod_nonneg fun j _ => Real.rpow_nonneg (hz j) _) hh

theorem marginal [Fintype I] [DecidableEq I] [Fintype J] (B : J → Finset I) (w : J → ℝ) (r : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hm : ∀ i, ∑ j, (if i ∈ B j then w j else 0) = r)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∏ j, (∏ i ∈ B j, a i) ^ w j) = (∏ i, a i) ^ r := by
  have he (j : J) : (∏ i ∈ B j, a i) ^ w j =
      ∏ i, a i ^ (if i ∈ B j then w j else 0) := by
    rw [pow_prod _ _ _ ha]
    symm
    refine (prod_subset (subset_univ (B j)) (f := fun i => a i ^
      (if i ∈ B j then w j else 0)) (fun i _ hi => by simp [hi])).symm.trans ?_
    exact prod_congr rfl fun i hi => by simp [hi]
  simp only [he]
  rw [prod_comm, pow_prod _ _ _ ha]
  apply prod_congr rfl
  intro i _
  rw [← Real.rpow_sum_of_nonneg (ha i) (f := fun j => if i ∈ B j then w j else 0)
    (by intro j _; split <;> [exact hw j; exact le_rfl]), hm]

theorem injective_sum [Fintype X] [Fintype Y] (B : Finset I) (g : X → I → Y)
    (a : I → Y → ℝ) (ha : ∀ i y, 0 ≤ a i y)
    (hi : ∀ x y, (∀ i ∈ B, g x i = g y i) → x = y) :
    (∑ x, ∏ i ∈ B, a i (g x i)) ≤ ∏ i ∈ B, ∑ y, a i y := by
  let e : X → (B → Y) := fun x i => g x i.1
  have hinj : Function.Injective e :=
    fun x y h => hi x y fun i hbi => congrFun h ⟨i,hbi⟩
  let F : (B → Y) → ℝ := fun v => ∏ i : B, a i.1 (v i)
  calc
    _ = ∑ x, F (e x) := sum_congr rfl fun x _ =>
      (prod_coe_sort B (fun i => a i (g x i))).symm
    _ = ∑ v ∈ univ.image e, F v := (sum_image hinj.injOn).symm
    _ ≤ ∑ v, F v := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun v _ _ => prod_nonneg fun i _ => ha i.1 (v i)
    _ = _ := by
      rewrite [← prod_coe_sort B (fun i => ∑ y, a i y), Fintype.prod_sum]
      rfl

theorem estimate [Fintype I] [DecidableEq I] [Fintype J] [Fintype X] [Fintype Y]
    (B : J → Finset I) (w : J → ℝ) (r : ℝ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hm : ∀ i, ∑ j, (if i ∈ B j then w j else 0) = r)
    (g : X → I → Y) (hi : ∀ j, 0 < w j → ∀ x y, (∀ i ∈ B j, g x i = g y i) → x = y)
    (a : I → Y → ℝ) (ha : ∀ i y, 0 ≤ a i y) :
    (∑ x, (∏ i, a i (g x i)) ^ r) ≤ (∏ i, ∑ y, a i y) ^ r := by
  have he (x : X) := marginal B w r hw hm (fun i => a i (g x i)) (fun i => ha i _)
  have hz (i : I) : 0 ≤ ∑ y, a i y := sum_nonneg fun y _ => ha i y
  rw [← marginal B w r hw hm _ hz]
  simp only [← he]
  exact holder w (fun x j => ∏ i ∈ B j, a i (g x i)) (fun j => ∏ i ∈ B j, ∑ y, a i y)
    hw ht (fun _ _ => prod_nonneg fun _ _ => ha _ _) (fun _ => prod_nonneg fun i _ => hz i)
    (fun j hj => injective_sum (B j) g a ha (hi j hj))

end LiebGap2.Cover

end
