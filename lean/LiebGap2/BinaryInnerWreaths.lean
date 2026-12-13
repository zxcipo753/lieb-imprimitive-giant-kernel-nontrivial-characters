module

public import LiebGap2.ParityFilter
public import LiebGap2.Blocks
public import LiebGap2.ReciprocalTransfer

@[expose] public section

noncomputable section

namespace LiebGap2.Binary

open Equiv Finset
open scoped Matrix Classical ComplexOrder

variable {n : ℕ}

def signBit (σ : Perm (Fin n)) : F := if Perm.sign σ = 1 then 0 else 1

theorem sign_mul (σ τ : Perm (Fin n)) : signBit (σ * τ) = signBit σ + signBit τ := by
  unfold signBit
  rw [map_mul]
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;>
    rcases Int.units_eq_one_or (Perm.sign τ) with k|k <;> rewrite [h,k] <;> decide

def act (σ : Perm (Fin n)) (v : Vec n) : Perm (Fin n × F) where
  toFun p := (σ p.1, p.2 + v p.1)
  invFun p := (σ.symm p.1, p.2 - v (σ.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

def rowGroup (L : Subgroup (Perm (Fin n))) (c e : F) : Subgroup (Perm (Fin n × F)) where
  carrier := {g | ∃ (σ : L) (v : Vec n), c * (∑ i, v i) = e * signBit σ.1 ∧
    ∀ i x, g (i,x) = (σ.1 i, x + v i)}
  one_mem' := ⟨1,0,by simp [signBit],by intro i x; simp⟩
  mul_mem' := by
    rintro g h ⟨σ,v,hv,hg⟩ ⟨τ,w,hw,hh⟩
    refine ⟨σ*τ,w + (v ∘ τ.1),?_,?_⟩
    · change c * (∑ i, (w i + v (τ.1 i))) = e * signBit (σ.1 * τ.1)
      rw [sum_add_distrib, Equiv.sum_comp τ.1 v, mul_add, hw, hv, sign_mul, mul_add, add_comm]
    · intro i x
      rw [Perm.mul_apply, hh, hg]
      simp [add_assoc]
  inv_mem' := by
    rintro g ⟨σ,v,hv,hg⟩
    refine ⟨σ⁻¹,fun i => -v (σ.1⁻¹ i),?_,?_⟩
    · rw [sum_neg_distrib, Equiv.sum_comp σ.1⁻¹ v, mul_neg, hv]
      have h : signBit (σ⁻¹ : L).1 = -signBit σ.1 := by
        apply eq_neg_of_add_eq_zero_left
        rw [← sign_mul, Subgroup.coe_inv, inv_mul_cancel]
        simp [signBit]
      rw [h, mul_neg]
    · intro i x
      apply g.injective
      rw [Perm.inv_def, Equiv.apply_symm_apply, hg]
      apply Prod.ext
      · exact (Equiv.apply_symm_apply σ.1 i).symm
      · dsimp only
        rw [Subgroup.coe_inv, add_assoc, neg_add_cancel, add_zero]

abbrev fiber (c e : F) (σ : Perm (Fin n)) :=
  {v : Vec n // c * (∑ i, v i) = e * signBit σ}

theorem card_row (L : Subgroup (Perm (Fin n))) (c e : F) :
    Fintype.card (rowGroup L c e) = ∑ σ : L, Fintype.card (fiber c e σ.1) := by
  let P := Σ σ : L, fiber c e σ.1
  let p : P → rowGroup L c e := fun a =>
    ⟨act a.1.1 a.2.1, a.1, a.2.1, a.2.2, fun _ _ => rfl⟩
  have hi : Function.Injective p := by
    rintro ⟨σ,v⟩ ⟨τ,w⟩ h
    have he (i : Fin n) : (σ.1 i, (0 : F)+v.1 i) = (τ.1 i, (0 : F)+w.1 i) :=
      congrArg (fun g : rowGroup L c e => g.1 (i,0)) h
    have hs : σ = τ := Subtype.ext (Equiv.ext fun i => congrArg Prod.fst (he i))
    subst τ
    have hv : v = w := Subtype.ext (funext fun i => add_left_cancel (congrArg Prod.snd (he i)))
    subst w
    rfl
  have hs : Function.Surjective p := by
    rintro ⟨g,σ,v,hv,hg⟩
    exact ⟨⟨σ,⟨v,hv⟩⟩,Subtype.ext (Equiv.ext fun i => (hg i.1 i.2).symm)⟩
  exact (Fintype.card_congr (Equiv.ofBijective p ⟨hi,hs⟩)).symm.trans Fintype.card_sigma

theorem vec_card (n : ℕ) : Fintype.card (Vec n) = 2^n := by
  change Fintype.card (Fin n → ZMod 2) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem free_card (L : Subgroup (Perm (Fin n))) :
    Fintype.card (rowGroup L 0 0) = 2^n * Nat.card L := by
  have he (σ : Perm (Fin n)) : Fintype.card (fiber 0 0 σ) = 2^n := by
    let e : fiber 0 0 σ ≃ Vec n := {
      toFun v := v.1
      invFun w := ⟨w, by rw [zero_mul,zero_mul]⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    exact (Fintype.card_congr e).trans (vec_card n)
  rw [card_row, Nat.card_eq_fintype_card, sum_const_nat (fun (σ : L) _ => he σ.1), card_univ, mul_comm]

def fill (e : F) (σ : Perm (Fin (n+1))) : Vec n ≃ fiber 1 e σ where
  toFun w := ⟨Fin.cases (e * signBit σ - ∑ i, w i) w, by simp [Fin.sum_univ_succ]⟩
  invFun v i := v.1 i.succ
  left_inv w := by funext i; simp
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      have h := v.2
      rw [one_mul, Fin.sum_univ_succ] at h
      simp [← h]
    | succ j => simp

theorem constrained_card (L : Subgroup (Perm (Fin (n+1)))) (e : F) :
    Fintype.card (rowGroup L 1 e) = 2^n * Nat.card L := by
  have he (σ : Perm (Fin (n+1))) : Fintype.card (fiber 1 e σ) = 2^n := by
    rw [← Fintype.card_congr (fill e σ)]
    exact vec_card n
  rw [card_row, Nat.card_eq_fintype_card, sum_const_nat (fun (σ : L) _ => he σ.1), card_univ, mul_comm]

def Row (L : Subgroup (Perm (Fin n))) (c e : F) (N : ℕ) :=
  ∃ G : Subgroup (Perm (Fin n × F)), Fintype.card G = N ∧
    ∀ g, g ∈ G ↔ ∃ (σ : L) (v : Vec n), c*(∑ i, v i) = e*signBit σ.1 ∧
      ∀ i x, g (i,x) = (σ.1 i, x+v i)

theorem rows (n : ℕ) (hn : n = 7 ∨ n = 8) :
    let f := Nat.factorial (n+1)
    Row (alternatingGroup (Fin (n+1))) 0 0 (2^(n+1)*(f/2)) ∧
    Row (alternatingGroup (Fin (n+1))) 1 0 (2^n*(f/2)) ∧
    Row (⊤ : Subgroup (Perm (Fin (n+1)))) 1 1 (2^n*f) ∧
    Row (⊤ : Subgroup (Perm (Fin (n+1)))) 1 0 (2^n*f) ∧
    Row (⊤ : Subgroup (Perm (Fin (n+1)))) 0 0 (2^(n+1)*f) := by
  have : Nontrivial (Fin (n+1)) := by rcases hn with rfl|rfl <;> infer_instance
  have ha : Nat.card (alternatingGroup (Fin (n+1))) = Nat.factorial (n+1)/2 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hs : Nat.card (⊤ : Subgroup (Perm (Fin (n+1)))) = Nat.factorial (n+1) := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  let L := alternatingGroup (Fin (n+1))
  refine ⟨⟨rowGroup L 0 0,?_,fun _ => Iff.rfl⟩, ⟨rowGroup L 1 0,?_,fun _ => Iff.rfl⟩,
    ⟨rowGroup ⊤ 1 1,?_,fun _ => Iff.rfl⟩, ⟨rowGroup ⊤ 1 0,?_,fun _ => Iff.rfl⟩,
    ⟨rowGroup ⊤ 0 0,?_,fun _ => Iff.rfl⟩⟩
  · rw [free_card, show Nat.card L = _ from ha]
  · rw [constrained_card, show Nat.card L = _ from ha]
  · rw [constrained_card, hs]
  · rw [constrained_card, hs]
  · rw [free_card, hs]

def price (n : ℕ) (A : Matrix (Fin (n*2)) (Fin (n*2)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => Matrix.permanent (fun r s : Fin 2 => A (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s)))

def Signed (n : ℕ) := ∀ A : Matrix (Fin (n*2)) (Fin (n*2)) ℂ, A.PosSemidef →
    (price n A).permanent.re ≤ A.permanent.re

theorem padding (h : Signed 9) : Signed 8 := by
  intro A ha
  let e : Fin 16 ⊕ Fin 2 ≃ Fin 18 := finSumFinEquiv
  let f : Fin 8 ⊕ Fin 1 ≃ Fin 9 := finSumFinEquiv
  let B := block A (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let D := B.submatrix e.symm e.symm
  have hb : B.PosSemidef := block_positive ha Matrix.PosSemidef.one
  have he (i j) : D (e i) (e j) = B i j := by simp [D]
  have hp := per_transport e he
  have h1 (i : Fin 8) (r : Fin 2) :
      finProdFinEquiv (f (.inl i),r) = e (.inl (finProdFinEquiv (i,r))) := rfl
  have h2 (i : Fin 1) (r : Fin 2) :
      finProdFinEquiv (f (.inr i),r) = e (.inr r) := by
    fin_cases i
    fin_cases r <;> rfl
  have h3 (i j : Fin 8 ⊕ Fin 1) :
      price 9 D (f i) (f j) = block (price 8 A) (1 : Matrix (Fin 1) (Fin 1) ℂ) i j := by
    have hz : Matrix.permanent (fun _ _ : Fin 2 => (0 : ℂ)) = 0 := Matrix.permanent_zero
    cases i <;> cases j
    · rename_i i j
      change Matrix.permanent (fun r s : Fin 2 =>
        D (finProdFinEquiv (f (.inl i),r)) (finProdFinEquiv (f (.inl j),s))) = price 8 A i j
      unfold price
      apply congrArg Matrix.permanent
      apply Matrix.ext
      intro r s
      rewrite [h1,h1,he]
      rfl
    · simp only [price, h1, h2, he]
      exact hz
    · simp only [price, h1, h2, he]
      exact hz
    · simp only [price, h2, he]
      rename_i i j
      fin_cases i
      fin_cases j
      exact Matrix.permanent_one
  have ht := h D (hb.submatrix e.symm)
  rw [per_transport f h3, hp, per_block, Matrix.permanent_one, mul_one] at ht
  unfold B at ht
  rwa [per_block, Matrix.permanent_one, mul_one] at ht

end LiebGap2.Binary

end

noncomputable section

namespace LiebGap2.Binary

open Finset
open scoped Classical Matrix

theorem occupation (m : ℕ) (v : ℝ) (hv : 0 ≤ v) (b : Fin (m+1) → ℝ) (hb : ∀ h, 0 ≤ b h) :
    let N := ∑ h : Fin (m+1), (1 + (h.val : ℝ)) * b h
    let P := ∑ h : Fin (m+1), (1 + v) ^ h.val * b h
    v * N + (1-v) * ∑ h, b h ≤ P ∧
    ∀ α d : ℝ, α ≤ 1 → d ≤ b 0 →
      (∀ h : Fin (m+1), α * (1 + (h.val : ℝ)) ≤ (1+v)^h.val) → α*N + (1-α)*d ≤ P := by
  constructor
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro h _
    linarith only [mul_le_mul_of_nonneg_right (one_add_mul_le_pow
      (show -2 ≤ v by linarith) h.val) (hb h)]
  · intro α d hα hd he
    rw [mul_sum, ← add_sum_erase _ _ (mem_univ (0 : Fin (m+1))),
      ← add_sum_erase _ (fun h : Fin (m+1) => (1+v)^h.val * b h) (mem_univ (0 : Fin (m+1))),
      add_right_comm]
    apply add_le_add
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero, one_mul, pow_zero]
      linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hα)]
    · apply sum_le_sum
      intro h _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he h) (hb h)

def weight (m : ℕ) (x : ℝ) :=
  (∑ j ∈ range m, (1 + 4*(m : ℝ)*x) ^ ((j : ℝ) / m)) / (4*(m : ℝ))

def upper (m : ℕ) (u : ℝ) := (∑ j ∈ range m, u^j) / (4*(m : ℝ))

theorem bracket (m : ℕ) (x lo hi : ℝ) (hm : m ≠ 0) (hx : 0 ≤ x) (hl : 0 ≤ lo)
    (hu : 0 ≤ hi) (h : lo^m ≤ 1+4*(m : ℝ)*x ∧ 1+4*(m : ℝ)*x ≤ hi^m) :
    lo ≤ (1+4*(m : ℝ)*x)^((m : ℝ)⁻¹) ∧ weight m x ≤ upper m hi := by
  let a : ℝ := 1+4*(m : ℝ)*x
  have ha : 0 ≤ a := by unfold a; positivity
  have he := Real.rpow_inv_natCast_pow ha hm
  have hp := Real.rpow_nonneg ha (m : ℝ)⁻¹
  have hh := (pow_le_pow_iff_left₀ hp hu hm).mp (he.trans_le h.2)
  refine ⟨(pow_le_pow_iff_left₀ hl hp hm).mp (h.1.trans_eq he.symm), ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  change a ^ ((j : ℝ) / m) ≤ hi ^ j
  rw [div_eq_mul_inv, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]
  exact pow_le_pow_left₀ hp hh j

set_option maxHeartbeats 1200000 in
theorem insertion :
    weight 7 (1/2) + weight 7 (1/2) ≤ 1/(47/100) ∧
    weight 7 (49/218) + weight 7 (169/218) ≤ 1/(484/1000) ∧
    weight 8 (1/2) + weight 8 (1/2) ≤ 1/(42/100) ∧
    weight 8 (49/218) + weight 8 (169/218) ≤ 1/(435/1000) := by
  have h70 := (bracket 7 (1/2) (14723567001/10000000000) (14723567002/10000000000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h71 := (bracket 7 (49/218) (13282420737/10000000000) (13282420738/10000000000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h72 := (bracket 7 (169/218) (15621960283/10000000000) (15621960284/10000000000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h80 := (bracket 8 (1/2) (14249712926/10000000000) (14249712927/10000000000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h81 := (bracket 8 (49/218) (13007029346/10000000000) (13007029347/10000000000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h82 := (bracket 8 (169/218) (15013014507/10000000000) (15013014508/10000000000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  refine ⟨(add_le_add h70 h70).trans ?_, (add_le_add h71 h72).trans ?_,
    (add_le_add h80 h80).trans ?_, (add_le_add h81 h82).trans ?_⟩ <;>
    norm_num [upper, sum_range_succ]

theorem path (d : ℕ) (x y z : Fin d → ℂ) (hx : mass x = 1) (hy : mass y = 1)
    (hz : mass z = 1) :
    let p := ‖star x ⬝ᵥ y‖ ^ 2
    let q := ‖star y ⬝ᵥ z‖ ^ 2
    4*p*q ≤ (p+q)^2 ∧ (p+q)^2 ≤ p+q+2*((star x ⬝ᵥ y)*(star y ⬝ᵥ z)*(star z ⬝ᵥ x)).re := by
  let a := star x ⬝ᵥ y
  let b := star z ⬝ᵥ y
  let t := star z ⬝ᵥ x
  let u := a • x + b • z
  have hv : star y ⬝ᵥ z = star b := Matrix.star_dotProduct y z
  have hstar (c : ℂ) (v : Fin d → ℂ) : star (c • v) = star c • star v := by
    funext i
    simp
  have h₁ : star u ⬝ᵥ y = ((‖a‖^2 + ‖b‖^2 : ℝ) : ℂ) := by
    unfold u
    rw [star_add, hstar, hstar, add_dotProduct, smul_dotProduct, smul_dotProduct]
    change star a * a + star b * b = _
    rw [norm_square, norm_square, Complex.ofReal_add]
  have h₂ : mass u = ‖a‖^2 + ‖b‖^2 + 2*(a*star b*t).re := by
    have he : star u ⬝ᵥ u =
        star a*a + star b*b + (a*star b*t + star (a*star b*t)) := by
      unfold u
      rw [star_add, hstar, hstar, add_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, ← mass_cast, ← mass_cast, hx, hz, Complex.ofReal_one,
        Matrix.star_dotProduct x z]
      simp only [t, smul_eq_mul, star_mul, star_star]
      ring
    rewrite [← Complex.ofReal_re (mass u), mass_cast, he, norm_square, norm_square]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
    ring
  have h := dot_cs u y
  rw [h₁, Complex.norm_of_nonneg (by positivity), h₂, hy, mul_one] at h
  constructor
  · nlinarith only [sq_nonneg (‖star x ⬝ᵥ y‖ ^ 2 - ‖star y ⬝ᵥ z‖ ^ 2)]
  · rw [hv, norm_star]
    exact h

theorem binary_bounds : SpecGate.binary_inner_wreaths_a16_a18 := by
  refine ⟨occupation, ?_, ?_, ?_, insertion, path, ?_, ?_, rows, ?_, padding⟩
  · intro h; fin_cases h <;> norm_num
  · intro h; fin_cases h <;> norm_num
  · norm_num
  · norm_num [Nat.factorial]
  · intro x y z δ s _ h
    linarith only [h]
  · exact ⟨fun _ => by ring, by decide⟩

end LiebGap2.Binary

end
