module

public import LiebGap2.Blocks

@[expose] public section

noncomputable section

namespace LiebGap2.Exchange

open Equiv Finset
open scoped Classical

variable {I J L M N D : Type}

/-- Cross the two copies of M, leaving the other two parts fixed. -/
def shuffle : Perm ((L ⊕ M) ⊕ (N ⊕ M)) :=
  let f : (L ⊕ M) ⊕ (N ⊕ M) → (L ⊕ M) ⊕ (N ⊕ M) :=
    Sum.elim (Sum.elim (fun l => .inl (.inl l)) (fun m => .inr (.inr m)))
      (Sum.elim (fun n => .inr (.inl n)) (fun m => .inl (.inr m)))
  have h : Function.LeftInverse f f := by
    rintro ((l | m) | (n | m)) <;> rfl
  ⟨f, f, h, h⟩

def exchange (e : L ⊕ M ≃ I) (f : N ⊕ M ≃ J) : Perm (I ⊕ J) :=
  Equiv.permCongr (Equiv.sumCongr e f) shuffle

theorem exch_apply (e : L ⊕ M ≃ I) (f : N ⊕ M ≃ J) (x : (L ⊕ M) ⊕ (N ⊕ M)) :
    exchange e f (Equiv.sumCongr e f x) = Equiv.sumCongr e f (shuffle x) := by
  simp [exchange]

theorem crossing_card [Fintype I] [Fintype J] (g : Perm (I ⊕ J))
    (P : I → Prop) (Q : J → Prop)
    (hp : ∀ i, P i ↔ ∃ u, g (.inl i) = .inl u)
    (hq : ∀ j, Q j ↔ ∃ v, g (.inr j) = .inr v) :
    Fintype.card {i // ¬ P i} = Fintype.card {j // ¬ Q j} := by
  let r : {i // P i} ⊕ {j // ¬ Q j} → I ⊕ J := Sum.elim (fun i => .inl i.1) (fun j => .inr j.1)
  have hr : Function.Injective r := by
    rintro (x | x) (y | y) he
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · simp [r] at he
    · simp [r] at he
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
  have he (x) : ∃ u, g (r x) = .inl u := by
    rcases x with i | j
    · exact (hp i).mp i.2
    · change ∃ u, g (.inr j.1) = .inl u
      cases h : g (.inr j.1) with
      | inl u => exact ⟨u, rfl⟩
      | inr v => exact (j.2 ((hq j).mpr ⟨v, h⟩)).elim
  choose t ht using he
  have hb : Function.Bijective t := by
    constructor
    · exact fun x y h => hr (g.injective (by rw [ht, ht, h]))
    · intro u
      obtain ⟨i | j, h⟩ := g.surjective (.inl u)
      · let x : {i // P i} ⊕ {j // ¬ Q j} := .inl ⟨i, (hp i).mpr ⟨u, h⟩⟩
        exact ⟨x, Sum.inl.inj ((ht x).symm.trans h)⟩
      · have hj : ¬ Q j := by
          intro hy
          obtain ⟨v, hv⟩ := (hq j).mp hy
          rw [h] at hv
          contradiction
        let x : {i // P i} ⊕ {j // ¬ Q j} := .inr ⟨j, hj⟩
        exact ⟨x, Sum.inl.inj ((ht x).symm.trans h)⟩
  have h₁ := Fintype.card_congr (Equiv.ofBijective t hb)
  have h₂ := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at h₁ h₂
  exact Nat.add_left_cancel (h₂.trans h₁.symm)

theorem decompose [Fintype I] [Fintype J] (g : Perm (I ⊕ J)) :
    ∃ (L M N : Type) (_ : Fintype L) (_ : Fintype M) (_ : Fintype N)
      (e : L ⊕ M ≃ I) (f : N ⊕ M ≃ J) (p : Perm I × Perm J),
        g = joinPerm p * exchange e f := by
  let P : I → Prop := fun i => ∃ u, g (.inl i) = .inl u
  let Q : J → Prop := fun j => ∃ v, g (.inr j) = .inr v
  let d := @Fintype.equivOfCardEq {i // ¬ P i} {j // ¬ Q j} _ _
    (by convert crossing_card g P Q (fun _ => Iff.rfl) (fun _ => Iff.rfl))
  let e := Equiv.sumCompl P
  let f := (Equiv.sumCongr (Equiv.refl {j // Q j}) d).trans (Equiv.sumCompl Q)
  let t := exchange e f
  have he (x) : t (Equiv.sumCongr e f x) = Equiv.sumCongr e f (shuffle x) := exch_apply e f x
  obtain ⟨p, hp⟩ := restrict_perm (Sum.inl : I → I ⊕ J) (fun _ _ h => Sum.inl.inj h) (g * t) (by
    intro i
    obtain ⟨l | m, rfl⟩ := e.surjective i
    · rw [Perm.mul_apply, show t (.inl (e (.inl l))) = .inl l.1 from he (.inl (.inl l))]
      obtain ⟨u,hu⟩ := l.2
      exact ⟨u,hu.symm⟩
    · rw [Perm.mul_apply, show t (.inl (e (.inr m))) = .inr (d m).1 from he (.inl (.inr m))]
      cases h : g (.inr (d m).1) with
      | inl u => exact ⟨u, rfl⟩
      | inr v => exact ((d m).2 ⟨v, h⟩).elim)
  obtain ⟨q, hq⟩ := restrict_perm (Sum.inr : J → I ⊕ J) (fun _ _ h => Sum.inr.inj h) (g * t) (by
    intro j
    obtain ⟨n | m, rfl⟩ := f.surjective j
    · rw [Perm.mul_apply, show t (.inr (f (.inl n))) = .inr n.1 from he (.inr (.inl n))]
      obtain ⟨v,hv⟩ := n.2
      exact ⟨v,hv.symm⟩
    · rw [Perm.mul_apply, show t (.inr (f (.inr m))) = .inl m.1 from he (.inr (.inr m))]
      cases h : g (.inl m.1) with
      | inr v => exact ⟨v, rfl⟩
      | inl u => exact (m.2 ⟨u, h⟩).elim)
  have hj : joinPerm (p,q) = g * t := by
    apply Equiv.ext
    rintro (i | j)
    · exact hp i
    · exact hq j
  refine ⟨{i // P i}, {i // ¬ P i}, {j // Q j}, inferInstance, inferInstance, inferInstance,
    e, f, (p,q), ?_⟩
  rw [hj, mul_assoc]
  have ht : t * exchange e f = 1 := by
    apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := (Equiv.sumCongr e f).surjective x
    rw [Perm.mul_apply, exch_apply, he]
    rcases y with (l | m) | (n | m) <;> rfl
  rw [ht, mul_one]

def glue (e : L ⊕ M ≃ I) (a : L → D) (b : M → D) : I → D :=
  Sum.elim a b ∘ e.symm

def splitWords (e : L ⊕ M ≃ I) : (L → D) × (M → D) ≃ (I → D) where
  toFun u := glue e u.1 u.2
  invFun w := (fun l => w (e (.inl l)), fun m => w (e (.inr m)))
  left_inv u := by simp [glue]
  right_inv w := by
    funext i
    obtain ⟨l | m, rfl⟩ := e.surjective i <;> simp [glue]

def wordsEquiv (e : L ⊕ M ≃ I) (f : N ⊕ M ≃ J) :
    ((L → D) × (M → D)) × ((N → D) × (M → D)) ≃ (I ⊕ J → D) :=
  (Equiv.prodCongr (splitWords e) (splitWords f)).trans
    (splitWords (Equiv.refl (I ⊕ J)))

theorem crossed (e : L ⊕ M ≃ I) (f : N ⊕ M ≃ J)
    (a : L → D) (b c : M → D) (d : N → D) :
    wordsEquiv e f ((a,b),(d,c)) ∘ exchange e f = wordsEquiv e f ((a,c),(d,b)) := by
  funext i
  obtain ⟨x, rfl⟩ := (Equiv.sumCongr e f).surjective i
  rw [Function.comp_apply, exch_apply]
  rcases x with (l | m) | (n | m) <;>
    simp [wordsEquiv, splitWords, glue, shuffle]

end LiebGap2.Exchange

end
