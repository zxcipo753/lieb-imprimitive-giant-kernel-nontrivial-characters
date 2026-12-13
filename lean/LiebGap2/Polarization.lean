module

public import LiebGap2.FiniteSums

@[expose] public section

noncomputable section

namespace LiebGap2.Polarization

open scoped Classical
open Equiv Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def bit (b : Bool) : ℤ := if b then 1 else 0

def parity (s : I → Bool) : ℤ := ∏ i, (if s i then 1 else -1)

def select (s : I → Bool) (f : I → I) : ℤ := ∏ i, bit (s (f i))

def toggle (a : I) : Perm (I → Bool) where
  toFun s i := if i = a then !(s i) else s i
  invFun s i := if i = a then !(s i) else s i
  left_inv s := by funext i; by_cases h : i = a <;> simp [h]
  right_inv s := by funext i; by_cases h : i = a <;> simp [h]

theorem toggle_parity (a : I) (s : I → Bool) : parity (toggle a s) = -parity s := by
  unfold parity
  rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ (fun i => if s i then
    (1 : ℤ) else -1) (mem_univ a)]
  have hs : (∏ i ∈ univ.erase a, if toggle a s i then (1 : ℤ) else -1) =
      ∏ i ∈ univ.erase a, if s i then (1 : ℤ) else -1 := by
    apply prod_congr rfl
    intro i hi
    simp [toggle, (mem_erase.mp hi).1]
  rw [hs]
  cases h : s a <;> simp [toggle, h]

theorem indicator (f : I → I) :
    ∑ s : I → Bool, parity s * select s f = if Function.Bijective f then 1 else 0 := by
  split
  next hf =>
    let p := Equiv.ofBijective f hf
    have hs (s : I → Bool) : select s f = ∏ i, bit (s i) :=
      Equiv.prod_comp p (fun i => bit (s i))
    rw [sum_eq_single (fun _ => true)]
    · simp [hs, parity, bit]
    · intro s _ hn
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      have hz : bit (s i) = 0 := by simp [bit, hi]
      rw [hs, prod_eq_zero (f := fun j => bit (s j)) (mem_univ i) hz, mul_zero]
    · simp
  next hf =>
    have hns : ¬ Function.Surjective f := fun h => hf (Finite.surjective_iff_bijective.mp h)
    unfold Function.Surjective at hns
    push Not at hns
    obtain ⟨a, ha⟩ := hns
    have hs (s : I → Bool) : select (toggle a s) f = select s f := by
      unfold select
      exact prod_congr rfl fun i _ => by simp [toggle, ha i]
    have he := Equiv.sum_comp (toggle a) (fun s => parity s * select s f)
    simp only [hs, toggle_parity, neg_mul, sum_neg_distrib] at he
    omega

/-- Inclusion–exclusion, valid for arbitrary weights on maps, including coupled pairs. -/
theorem sum_perms (F : (I → I) → ℂ) :
    ∑ p : Perm I, F p = ∑ s : I → Bool, (parity s : ℂ) *
      ∑ f : I → I, (select s f : ℂ) * F f := by
  have hj : Function.Injective (fun p : Perm I => (p : I → I)) :=
    fun _ _ h => Equiv.ext (congrFun h)
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, ← Int.cast_mul, ← Int.cast_sum, indicator]
  rw [sum_support (fun p : Perm I => (p : I → I)) hj]
  · exact sum_congr rfl fun p _ => by simp
  · intro f hf
    by_cases h : Function.Bijective f
    · exact ⟨Equiv.ofBijective f h, rfl⟩
    · rw [ite_eq_right h] at hf
      exact (hf (by simp)).elim

theorem ryser (A : Matrix I I ℂ) :
    A.permanent = ∑ s : I → Bool, (parity s : ℂ) *
      ∏ j, ∑ i, (bit (s i) : ℂ) * A i j := by
  unfold Matrix.permanent
  rw [sum_perms (fun f => ∏ j, A (f j) j)]
  simp only [Fintype.prod_sum, prod_mul_distrib, select, Int.cast_prod]

def splitBit (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) where
  toFun p := Fin.cases p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by simp
  right_inv f := by funext i; cases i using Fin.cases <;> simp

def cube : (n : ℕ) → ((Fin n → Bool) → ℤ) → ℤ
  | 0, f => f (fun _ => false)
  | n+1, f => cube n (fun s => f (Fin.cases false s)) + cube n (fun s => f (Fin.cases true s))

theorem cube_eq (n : ℕ) (f : (Fin n → Bool) → ℤ) : cube n f = ∑ s, f s := by
  induction n with
  | zero =>
    rw [cube, sum_eq_single (fun _ : Fin 0 => false)]
    · intro s _ hn; exact (hn (Subsingleton.elim _ _)).elim
    · exact fun h => (h (mem_univ _)).elim
  | succ n ih =>
    rw [cube, ih, ih, ← Equiv.sum_comp (splitBit n) f, Fintype.sum_prod_type,
      Fintype.sum_bool]
    exact add_comm _ _

end LiebGap2.Polarization

end
