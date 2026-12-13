module

public import LiebGap2.GiantStrips
public import LiebGap2.FractionalCover

@[expose] public section

noncomputable section

namespace LiebGap2.Binary

open Finset Equiv
open scoped Classical

abbrev F := ZMod 2
abbrev Vec (m : ℕ) := Fin m → F
variable {m : ℕ}

theorem bits (x : F) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x

def unitVec (i : Fin m) : Vec m := fun j => if j = i then 1 else 0
def edge (i j : Fin m) := unitVec i - unitVec j
def evenSpace (m : ℕ) : Submodule F (Vec m) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x i + y i) = 0
    rw [sum_add_distrib, hx, hy, zero_add]
  smul_mem' := by
    intro a x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, a * x i = 0
    rw [← mul_sum, hx, mul_zero]

theorem expand (v : Vec m) : ∑ i, v i • unitVec i = v := by
  funext j
  simp [Finset.sum_apply, unitVec, mul_ite]

theorem separate {C : Submodule F (Vec m)} {v : Vec m} (hv : v ∉ C) :
    ∃ u : Vec m, (∀ c ∈ C, ∑ i, u i * c i = 0) ∧ ∑ i, u i * v i ≠ 0 := by
  obtain ⟨f,hf,h0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have he (w : Vec m) : ∑ i, f (unitVec i) * w i = f w := by
    conv_rhs => rw [← expand w]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => f (unitVec i), ?_, by rw [he]; exact hf⟩
  intro c hc
  rw [he]
  have hh : f c ∈ C.map f := ⟨c,hc,rfl⟩
  rwa [h0, Submodule.mem_bot] at hh

def dual (C : Submodule F (Vec m)) : Submodule F (Vec m) where
  carrier := {u | ∀ c ∈ C, ∑ i, u i * c i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv c hc
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hu c hc, hv c hc, zero_add]
  smul_mem' := by
    intro a u hu c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hu c hc, mul_zero]

def phase (v u : Vec m) : ℝ := (-1 : ℝ) ^ (∑ i, u i * v i).val

theorem phase_add (v u w : Vec m) : phase v (u+w) = phase v u * phase v w := by
  have h (a b : F) : (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
    rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
      simp only [add_zero, zero_add, show (1+1 : ZMod 2) = 0 by decide,
        ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide, pow_zero, pow_one] <;> norm_num
  simp only [phase, Pi.add_apply, add_mul, sum_add_distrib, h]

theorem orthogonality : SpecGate.binary_parity_orthogonality := by
  intro m C v α s
  let D := {ε : Vec m // ∀ c ∈ C, (∑ i, ε i * c i) = 0}
  have : Nonempty D := ⟨⟨0, by simp⟩⟩
  change (if s-v ∈ C then phase (s-v) α else 0) =
    (Fintype.card D : ℝ)⁻¹ * ∑ ε : D, phase (s-v) (α + ε.1)
  by_cases h : s-v ∈ C
  · have he (u : D) : phase (s-v) u.1 = 1 := by
      rw [phase, u.2 _ h]
      simp
    have hn : (Fintype.card D : ℝ) ≠ 0 := by positivity
    simp only [h, ite_true, phase_add, he, mul_one, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn]
  · obtain ⟨u,hu,hn⟩ := separate h
    let t : D ≃ D := {
      toFun w := ⟨w.1 + u,(dual C).add_mem w.2 hu⟩
      invFun w := ⟨w.1 - u,(dual C).sub_mem w.2 hu⟩
      left_inv w := Subtype.ext (add_sub_cancel_right w.1 u)
      right_inv w := Subtype.ext (sub_add_cancel w.1 u) }
    have he : phase (s-v) u = -1 := by
      rw [phase, (bits _).resolve_left hn, show (1 : ZMod 2).val = 1 by decide, pow_one]
    let f := fun w : D => phase (s-v) (α + w.1)
    have hf (w : D) : f (t w) = -f w := by
      change phase (s-v) (α + (w.1 + u)) = -phase (s-v) (α+w.1)
      rw [← add_assoc, phase_add, he, mul_neg_one]
    have hz := Equiv.sum_comp t f
    simp only [hf, sum_neg_distrib] at hz
    have hz' : ∑ w, f w = 0 := by linarith
    simp only [h, ite_false]
    change (0 : ℝ) = _ * ∑ w, f w
    rw [hz', mul_zero]

theorem edge_zero (i j : Fin m) : ∑ a, edge i j a = 0 := by
  simp [edge, unitVec, sum_sub_distrib]

theorem edge_expand (w : Vec m) (hw : ∑ i, w i = 0) (j : Fin m) :
    ∑ i, w i • edge i j = w := by
  simp only [edge, smul_sub, sum_sub_distrib, expand, ← sum_smul, hw, zero_smul, sub_zero]

theorem transport_edge (hm : 5 ≤ m) {i j a b : Fin m} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ g : alternatingGroup (Fin m), edge i j ∘ g.1 = edge a b := by
  obtain ⟨g,hg,hh⟩ := move_pair hm hab hij
  refine ⟨g,?_⟩
  funext t
  simp [edge, unitVec, ← hg, ← hh, g.1.injective.eq_iff]

theorem edge_mem (C : Submodule F (Vec m))
    (hc : ∀ g : alternatingGroup (Fin m), ∀ v ∈ C, v ∘ g.1 ∈ C)
    (hm : 5 ≤ m) (v : Vec m) (hv : v ∈ C) {i j : Fin m} (hij : v i ≠ v j) : edge i j ∈ C := by
  have hn : i ≠ j := fun h => hij (congrArg v h)
  obtain ⟨k,hki,hkj⟩ := third_letter hm i j
  have h : ∃ a, k ≠ a ∧ v k = v a := by
    by_cases he : v k = v i
    · exact ⟨i,hki,he⟩
    refine ⟨j,hkj,?_⟩
    rcases bits (v k) with h|h <;> rcases bits (v i) with h'|h' <;>
      rcases bits (v j) with h''|h'' <;> grind
  obtain ⟨a,hka,he⟩ := h
  let g : alternatingGroup (Fin m) := ⟨swap k a * swap i j, by
    rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hka, Perm.sign_swap hn]
    simp⟩
  have hs (t : Fin m) : v (swap k a t) = v t := by
    by_cases ht : t = k
    · subst t; rw [swap_apply_left, he]
    by_cases ha : t = a
    · subst t; rw [swap_apply_right, he]
    rw [swap_apply_of_ne_of_ne ht ha]
  have heq : (v ∘ g.1) - v = (v j - v i) • edge i j := by
    funext t
    change v (swap k a (swap i j t)) - v t = (v j - v i) * edge i j t
    rw [hs]
    by_cases ht : t = i
    · subst t; simp [edge, unitVec, hn]
    by_cases hj : t = j
    · subst t
      simp only [swap_apply_right, edge, unitVec, Pi.sub_apply, ite_true,
        show ¬j = i from hn.symm, ite_false, zero_sub, mul_neg_one, neg_sub]
    simp [swap_apply_of_ne_of_ne ht hj, edge, unitVec, ht, hj]
  have hmem := C.smul_mem (v j - v i)⁻¹ (C.sub_mem (hc g v hv) hv)
  rwa [heq, inv_smul_smul₀ (sub_ne_zero.mpr hij.symm)] at hmem

theorem dichotomy : SpecGate.alternating_submodule_dichotomy := by
  intro m hm
  constructor
  · intro C hc
    rw [or_iff_not_imp_left]
    intro h
    push Not at h
    obtain ⟨v,hv,i,j,hij⟩ := h
    have he := edge_mem C hc hm v hv hij
    intro w hw
    rw [← edge_expand w hw j]
    apply C.sum_mem
    intro a _
    apply C.smul_mem
    by_cases ha : a = j
    · simp [ha, edge]
    obtain ⟨g,hg⟩ := transport_edge hm (fun h => hij (congrArg v h)) ha
    exact hg ▸ hc g _ he
  · intro φ hφ w hw
    have he (i j : Fin m) : φ (edge i j) = 0 := by
      obtain ⟨k,hk,hl⟩ := third_letter hm i j
      obtain ⟨g,hg⟩ := transport_edge hm hk hl
      have h := hφ g _ (edge_zero k i)
      rw [hg] at h
      rw [show edge i j = edge k j - edge k i by unfold edge; abel, map_sub, h, sub_self]
    let j : Fin m := ⟨0,by omega⟩
    rw [← edge_expand w hw j, map_sum]
    simp [he]

theorem mean_mono (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hle : p ≤ 3/2) :
    ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤
      ((a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) := by
  let r := (3/2 : ℝ) / p
  have hr : 1 ≤ r := (one_le_div hp).mpr hle
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ : Fin 2 => (1/2 : ℝ))
    ![a ^ p, b ^ p] (by intros; norm_num) (by norm_num [Fin.sum_univ_two])
    (by intro i _; fin_cases i <;> simp <;> positivity) hr
  have hpr : p * r = 3/2 := by unfold r; field_simp
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, hpr, ← mul_add] at h
  have hn : 0 ≤ (a ^ p + b ^ p) / 2 := by positivity
  rw [show 1 / p = r * (2/3) by unfold r; ring, Real.rpow_mul hn]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using h

theorem mean_bound (hm : 2 ≤ m) (b : F) (f : Fin m → F → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    let p := (m : ℝ) / ((m : ℝ)-1)
    ((∑ ε : {w : Vec m // ∑ i, w i = b}, ∏ i, f i (ε.1 i)) / (2 : ℝ) ^ (m-1)) ^ m ≤
      ∏ i, ((f i 0 ^ p + f i 1 ^ p) / 2) ^ (m-1) := by
  let p := (m : ℝ) / ((m : ℝ)-1)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have hd : 0 < (m : ℝ)-1 := by linarith
  have hp : 0 < p := div_pos hpos hd
  let B (j : Fin m) := univ.erase j
  let w := fun _ : Fin m => (m : ℝ)⁻¹
  have ht : ∑ j, w j = 1 := by
    unfold w
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hi (i : Fin m) : ∑ j, (if i ∈ B j then w j else 0) = p⁻¹ := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have he : ∑ j ∈ univ.erase i, (if i ∈ B j then w j else 0) =
        ∑ j ∈ univ.erase i, w j := sum_congr rfl fun j hj => by
      simp [B, (mem_erase.mp hj).1.symm]
    rw [he]
    simp only [show i ∉ B i from notMem_erase i univ, ite_false, zero_add]
    unfold w p
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, inv_div, div_eq_mul_inv]
  let E := {v : Vec m // ∑ i, v i = b}
  have hj (j : Fin m) (_ : 0 < w j) (x y : E) (he : ∀ i ∈ B j, x.1 i = y.1 i) : x = y := by
    have h := x.2.trans y.2.symm
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ y.1 (mem_univ j),
      sum_congr (rfl : univ.erase j = _) he] at h
    apply Subtype.ext
    funext i
    by_cases hh : i = j
    · subst i; exact add_right_cancel h
    exact he i (mem_erase.mpr ⟨hh,mem_univ _⟩)
  have hz := Cover.estimate B w p⁻¹ (fun _ => inv_nonneg.mpr hpos.le) ht hi
    (fun x : E => x.1) hj (fun i x => f i x ^ p) (fun i x => Real.rpow_nonneg (hf i x) p)
  have hu : (univ : Finset F) = {0,1} := by decide
  have hsum (i : Fin m) : ∑ x, f i x ^ p = f i 0 ^ p + f i 1 ^ p := by
    rw [hu, sum_pair (by decide : (0 : F) ≠ 1)]
  have he (x : E) : (∏ i, f i (x.1 i) ^ p) ^ p⁻¹ = ∏ i, f i (x.1 i) := by
    rw [← Cover.pow_prod _ (fun i => f i (x.1 i)) p (fun _ => hf _ _),
      Real.rpow_rpow_inv (prod_nonneg fun i _ => hf i (x.1 i)) hp.ne']
  simp only [he, hsum] at hz
  let z := fun i => f i 0 ^ p + f i 1 ^ p
  have hn : 0 ≤ ∏ i, z i := prod_nonneg fun i _ =>
    add_nonneg (Real.rpow_nonneg (hf i 0) _) (Real.rpow_nonneg (hf i 1) _)
  have hpow := pow_le_pow_left₀ (sum_nonneg fun (x : E) _ =>
    prod_nonneg fun i _ => hf i (x.1 i)) hz m
  have hr : ((∏ i, z i) ^ p⁻¹) ^ m = (∏ i, z i) ^ (m-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn, ← Real.rpow_natCast,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    congr 1
    rw [show p⁻¹ = ((m : ℝ)-1) / m by unfold p; rw [inv_div]]
    exact div_mul_cancel₀ _ hpos.ne'
  change (∑ x : E, ∏ i, f i (x.1 i)) ^ m ≤ ((∏ i, z i)^p⁻¹)^m at hpow
  rw [hr] at hpow
  change ((_ : ℝ) / 2 ^ (m-1)) ^ m ≤ ∏ i, (z i / 2) ^ (m-1)
  have hdv : ((2 : ℝ)^(m-1))^m = (2^m)^(m-1) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [div_pow, prod_pow, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    div_pow, hdv]
  exact div_le_div_of_nonneg_right hpow (by positivity)

theorem power_mean : SpecGate.parity_class_power_mean := by
  intro m hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m : ℝ)-1 := by linarith
  refine ⟨mean_bound hm, ?_, ?_⟩
  · intro h5
    have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast h5
    have h : (m : ℝ) / ((m:ℝ)-1) ≤ 5/4 := (div_le_iff₀ hd).mpr (by linarith)
    refine ⟨h,by norm_num,fun a b ha hb => mean_mono a b _ ha hb
      (div_pos (by linarith) hd) (by linarith)⟩
  · intro q hq hlt
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    apply (div_lt_iff₀ hq).mpr
    linarith [(lt_div_iff₀ hd).mp hlt]

end LiebGap2.Binary

end
