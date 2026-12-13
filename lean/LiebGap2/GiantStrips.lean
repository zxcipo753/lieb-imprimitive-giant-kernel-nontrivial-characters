module

public import LiebGap2.SpecGates

@[expose] public section

namespace LiebGap2

open Equiv Finset
open scoped Classical

variable {m : ℕ}

theorem third_letter (hm : 5 ≤ m) (i j : Fin m) : ∃ k, k ≠ i ∧ k ≠ j := by
  have h : ({i,j} : Finset (Fin m)).card < (univ : Finset (Fin m)).card := by
    have hc := card_insert_le i ({j} : Finset (Fin m))
    rw [card_singleton] at hc
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hc (by omega)
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨k,by simpa using hk⟩

theorem move_pair (hm : 5 ≤ m) {i j a b : Fin m} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ g : alternatingGroup (Fin m), g.1 i = a ∧ g.1 j = b := by
  have h : 5 ≤ Nat.card (Fin m) := by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hm
  let := alternatingGroup.isMultiplyPretransitive (Fin m)
  have h₂ : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card (Fin m) - 2)
      (by omega) (Nat.sub_le _ _)
  exact (MulAction.is_two_pretransitive_iff.mp h₂) hij hab

theorem central_trivial (hm : 5 ≤ m) (σ : Perm (Fin m))
    (hc : ∀ g : alternatingGroup (Fin m), σ * g.1 = g.1 * σ) : σ = 1 := by
  apply Equiv.ext
  intro i
  change σ i = i
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := third_letter hm i (σ i)
  obtain ⟨g,hi,hj⟩ := move_pair hm (Ne.symm hn) (Ne.symm hk)
  have h : σ (g.1 i) = g.1 (σ i) := congrArg (fun p : Perm (Fin m) => p i) (hc g)
  rw [hi, hj] at h
  exact hk' h.symm

theorem giant_structure : SpecGate.giant_kernel_structural_theorems := by
  intro a ha
  refine ⟨central_trivial ha, ?_, ?_, ?_, ?_⟩
  · intro L h N hn
    let : N.Normal := hn
    let p := Subgroup.inclusion h
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top
        (N := N.comap p) (by simpa using ha) with hb | ht
    · left
      ext x
      simp only [Subgroup.mem_bot]
      refine ⟨fun hx => ?_, fun hx => hx ▸ N.one_mem⟩
      apply Subtype.ext
      apply central_trivial ha
      intro g
      let c := x.1 * g.1 * x.1⁻¹ * g.1⁻¹
      have hm : c ∈ alternatingGroup (Fin a) := by
        rw [Perm.mem_alternatingGroup]
        unfold c
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, Perm.mem_alternatingGroup.mp g.2]
        simp
      have hc : (⟨c,hm⟩ : alternatingGroup (Fin a)) ∈ N.comap p := by
        change x * p g * x⁻¹ * (p g)⁻¹ ∈ N
        rw [mul_assoc x (p g), mul_assoc x]
        exact N.mul_mem hx (hn.conj_mem _ (N.inv_mem hx) (p g))
      rw [hb, Subgroup.mem_bot] at hc
      have he : x.1 * g.1 * x.1⁻¹ * g.1⁻¹ = 1 := congrArg Subtype.val hc
      exact (mul_inv_eq_one.mp he |> mul_inv_eq_iff_eq_mul.mp)
    · right
      intro g
      show g ∈ N.comap p
      rw [ht]
      exact Subgroup.mem_top _
  · intro h hh
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [← Nat.add_assoc, Nat.add_right_comm, Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_right r ha]
  · intro h hh
    rcases hh with rfl | rfl <;> omega
  · intro b _
    nlinarith [Nat.sub_le b 1, Nat.mul_le_mul_right b ha]

end LiebGap2
