module

public import LiebGap2.FiniteSums

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset
open scoped Matrix Classical ComplexOrder

variable {I J K : Type}

theorem restrict_perm [Finite I] (e : I → J) (he : Function.Injective e)
    (g : Perm J) (h : ∀ i, ∃ j, e j = g (e i)) :
    ∃ p : Perm I, ∀ i, e (p i) = g (e i) := by
  choose p hp using h
  have hi : Function.Injective p := fun i j hij =>
    he (g.injective (by rw [← hp, ← hp, hij]))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), hp⟩

def joinPerm (p : Perm I × Perm J) : Perm (I ⊕ J) := Equiv.sumCongr p.1 p.2

theorem join_inj : Function.Injective (joinPerm (I := I) (J := J)) := by
  intro x y h
  apply Prod.ext
  · exact Equiv.ext fun i => Sum.inl.inj (congrArg (fun p : Perm (I ⊕ J) => p (.inl i)) h)
  · exact Equiv.ext fun j => Sum.inr.inj (congrArg (fun p : Perm (I ⊕ J) => p (.inr j)) h)

theorem join_mul (x y : Perm I × Perm J) :
    joinPerm (x * y) = joinPerm x * joinPerm y := by
  apply Equiv.ext
  rintro (i | j) <;> rfl

theorem join_inv (x : Perm I × Perm J) : joinPerm x⁻¹ = (joinPerm x)⁻¹ := by
  apply Equiv.ext
  rintro (i | j) <;> rfl

def block (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  Matrix.fromBlocks A 0 0 B

def leftBlock (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) := A.submatrix Sum.inl Sum.inl
def rightBlock (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) := A.submatrix Sum.inr Sum.inr

theorem mono_join [Fintype I] [Fintype J] (A : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (x : Perm I × Perm J) :
    mono A (joinPerm x) = mono (leftBlock A) x.1 * mono (rightBlock A) x.2 := by
  rewrite [mono, Fintype.prod_sum_type]
  rfl

theorem mono_block [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (x : Perm I × Perm J) :
    mono (block A B) (joinPerm x) = mono A x.1 * mono B x.2 :=
  mono_join (block A B) x

theorem join_or_zero [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (g : Perm (I ⊕ J)) (h : mono (block A B) g ≠ 0) :
    ∃ x, joinPerm x = g := by
  have hne (i : I ⊕ J) : block A B i (g i) ≠ 0 :=
    fun he => h (prod_eq_zero (mem_univ i) he)
  obtain ⟨p, hp⟩ := restrict_perm (Sum.inl : I → I ⊕ J) (fun _ _ h => Sum.inl.inj h) g (by
    intro i
    cases he : g (.inl i) with
    | inl u => exact ⟨u, rfl⟩
    | inr v => exact (hne (.inl i) (by rewrite [he]; rfl)).elim)
  obtain ⟨q, hq⟩ := restrict_perm (Sum.inr : J → I ⊕ J) (fun _ _ h => Sum.inr.inj h) g (by
    intro j
    cases he : g (.inr j) with
    | inr v => exact ⟨v, rfl⟩
    | inl u => exact (hne (.inr j) (by rewrite [he]; rfl)).elim)
  refine ⟨(p,q), Equiv.ext ?_⟩
  rintro (i | j)
  · exact hp i
  · exact hq j

theorem per_block [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (block A B).permanent = A.permanent * B.permanent := by
  rw [perm_eq_sum, sum_support joinPerm join_inj _ (join_or_zero A B),
    Fintype.sum_prod_type, perm_eq_sum, perm_eq_sum, sum_mul]
  simp only [mono_block, mul_sum]

theorem block_positive [Fintype I] [Fintype J] {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (block A B).PosSemidef := by
  obtain ⟨v, hv⟩ := gram_vectors ha
  obtain ⟨w, hw⟩ := gram_vectors hb
  let u : I ⊕ J → I ⊕ J → ℂ :=
    Sum.elim (fun i => Sum.elim (v i) (fun _ => 0)) (fun j => Sum.elim (fun _ => 0) (w j))
  apply of_gram u
  rintro (i | j) (k | l) <;> simp [Fintype.sum_sum_type, u, block, hv, hw]

def copies [DecidableEq K] (A : Matrix I I ℂ) : Matrix (K × I) (K × I) ℂ :=
  fun u v => if u.1 = v.1 then A u.2 v.2 else 0

def parallelPerm (p : K → Perm I) : Perm (K × I) where
  toFun u := (u.1, p u.1 u.2)
  invFun u := (u.1, (p u.1).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

theorem parallel_inj : Function.Injective (parallelPerm (K := K) (I := I)) :=
  fun _ _ h => funext fun k => Equiv.ext fun i =>
    congrArg (fun p : Perm (K × I) => (p (k,i)).2) h

theorem mono_copies [Fintype I] [Fintype K] [DecidableEq K]
    (A : Matrix I I ℂ) (p : K → Perm I) :
    mono (copies A) (parallelPerm p) = ∏ k, mono A (p k) := by
  simp [mono, copies, parallelPerm, Fintype.prod_prod_type]

theorem per_copies [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix I I ℂ) :
    (copies (K := K) A).permanent = A.permanent ^ Fintype.card K := by
  rw [perm_eq_sum, sum_support parallelPerm parallel_inj]
  · simp only [mono_copies]
    rw [← Fintype.prod_sum (fun (_ : K) p => mono A p), prod_const, card_univ, perm_eq_sum]
  · intro g hg
    have hr (k : K) : ∃ p : Perm I, ∀ i, (k, p i) = g (k,i) := by
      apply restrict_perm (Prod.mk k) (fun _ _ h => congrArg Prod.snd h)
      intro i
      have h : k = (g (k,i)).1 := by
        by_contra hne
        exact hg (prod_eq_zero (mem_univ (k,i)) (ite_eq_right hne))
      exact ⟨(g (k,i)).2, Prod.ext h rfl⟩
    choose p hp using hr
    exact ⟨p, Equiv.ext fun u => hp u.1 u.2⟩

theorem copies_positive [Fintype I] [Fintype K] [DecidableEq K]
    {A : Matrix I I ℂ} (h : A.PosSemidef) : (copies (K := K) A).PosSemidef := by
  obtain ⟨v, hv⟩ := gram_vectors h
  apply of_gram (fun x y : K × I => if x.1 = y.1 then v x.2 y.2 else 0)
  rintro ⟨k,i⟩ ⟨l,j⟩
  by_cases he : k = l
  · subst l
    rw [Fintype.sum_prod_type, sum_eq_single k]
    · simp [copies, hv]
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  · have hz (x : K × I) : star (if k = x.1 then v i x.2 else 0) *
        (if l = x.1 then v j x.2 else 0) = 0 := by
      by_cases hx : k = x.1
      · simp [show l ≠ x.1 from fun h' => he (hx.trans h'.symm)]
      · simp [hx]
    exact (ite_eq_right he).trans (sum_eq_zero fun x _ => hz x).symm

end LiebGap2

end
