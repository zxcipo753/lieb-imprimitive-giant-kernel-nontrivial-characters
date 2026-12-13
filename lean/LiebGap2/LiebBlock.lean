module

public import LiebGap2.Exchange

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset Exchange
open scoped Classical Matrix ComplexOrder

namespace Exchange

variable {I J D : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def symmWord (v : I → D → ℂ) (w : I → D) := ∑ p : Perm I, word v (w ∘ p)

def separate (v : I ⊕ J → D → ℂ) (w : I ⊕ J → D) :=
  symmWord (v ∘ Sum.inl) (w ∘ Sum.inl) * symmWord (v ∘ Sum.inr) (w ∘ Sum.inr)

theorem separate_eq (v : I ⊕ J → D → ℂ) (w : I ⊕ J → D) :
    separate v w = ∑ p : Perm I × Perm J, word v (w ∘ joinPerm p) := by
  rw [separate, symmWord, symmWord, sum_mul, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  unfold word
  rewrite [Fintype.prod_sum_type]
  rfl

def orbitSum (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) (g : Perm (I ⊕ J)) :=
  ∑ p : Perm I × Perm J, ∑ q : Perm I × Perm J,
    mono A ((joinPerm p)⁻¹ * (g * joinPerm q))

theorem orbit_left (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) (r : Perm I × Perm J)
    (g : Perm (I ⊕ J)) : orbitSum A (joinPerm r * g) = orbitSum A g := by
  unfold orbitSum
  rw [← Equiv.sum_comp (Equiv.mulLeft r) (fun p => ∑ q,
    mono A ((joinPerm p)⁻¹ * (joinPerm r * g * joinPerm q)))]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  change mono A ((joinPerm (r * p))⁻¹ * (joinPerm r * g * joinPerm q)) = _
  rw [join_mul]
  congr 1
  group

theorem orbit_words [Fintype D]
    {A : Matrix (I ⊕ J) (I ⊕ J) ℂ} (v : I ⊕ J → D → ℂ)
    (hv : ∀ i j, A i j = ∑ k, star (v i k) * v j k) (g : Perm (I ⊕ J)) :
    orbitSum A g = ∑ w : I ⊕ J → D, star (separate v (w ∘ g)) * separate v w := by
  unfold orbitSum
  simp only [mono_words v hv, separate_eq, star_sum, mul_sum]
  simp only [sum_mul]
  rw [sum_comm (f := fun w p => ∑ q, star (word v ((w ∘ g) ∘ joinPerm q)) *
    word v (w ∘ joinPerm p))]
  apply sum_congr rfl
  intro p _
  rewrite [sum_comm]
  rfl

theorem square_sum {T : Type} [Fintype T] (F G : T → ℂ) :
    0 ≤ (∑ b, ∑ c, star (F c * G b) * (F b * G c) : ℂ) := by
  let z := ∑ b, F b * star (G b)
  have he : (∑ b, ∑ c, star (F c * G b) * (F b * G c)) = star z * z := by
    dsimp [z]
    rw [map_sum, sum_mul, sum_comm]
    apply sum_congr rfl
    intro c _
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by simp only [map_mul, starRingEnd_self_apply]; ring
  rw [he, norm_square, Complex.nonneg_iff]
  exact ⟨sq_nonneg _, rfl⟩

theorem orbit_positive
    {A : Matrix (I ⊕ J) (I ⊕ J) ℂ} (ha : A.PosSemidef)
    (g : Perm (I ⊕ J)) : 0 ≤ (orbitSum A g).re := by
  obtain ⟨L,M,N,iL,iM,iN,e,f,p,hp⟩ := decompose g
  let _ : Fintype L := iL
  let _ : Fintype M := iM
  let _ : Fintype N := iN
  obtain ⟨v, hv⟩ := gram_vectors ha
  rw [hp, orbit_left, orbit_words v hv, ← Equiv.sum_comp (wordsEquiv e f)
    (fun w => star (separate v (w ∘ exchange e f)) * separate v w)]
  refine (Complex.nonneg_iff.mp ?_).1
  simp only [Fintype.sum_prod_type, crossed]
  apply sum_nonneg
  intro a _
  rw [sum_comm]
  apply sum_nonneg
  intro d _
  exact square_sum (fun b => symmWord (v ∘ Sum.inl) (glue e a b))
    (fun c => symmWord (v ∘ Sum.inr) (glue f d c))

theorem orbit_compare
    {A : Matrix (I ⊕ J) (I ⊕ J) ℂ} (ha : A.PosSemidef)
    (g : Perm (I ⊕ J)) :
    (orbitSum (block (leftBlock A) (rightBlock A)) g).re ≤ (orbitSum A g).re := by
  by_cases hg : ∃ p, joinPerm p = g
  · obtain ⟨r, rfl⟩ := hg
    have he : orbitSum (block (leftBlock A) (rightBlock A)) (joinPerm r) =
        orbitSum A (joinPerm r) := by
      unfold orbitSum
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [← join_inv, ← join_mul, ← join_mul, mono_block, mono_join]
    exact le_of_eq (congrArg Complex.re he)
  · refine le_trans ?_ (orbit_positive ha g)
    have hz (p q : Perm I × Perm J) :
        mono (block (leftBlock A) (rightBlock A)) ((joinPerm p)⁻¹ * (g * joinPerm q)) = 0 := by
      by_contra h
      obtain ⟨x, hx⟩ := join_or_zero _ _ _ h
      exact hg ⟨p * x * q⁻¹, by rw [join_mul, join_mul, join_inv, hx]; group⟩
    simp [orbitSum, hz]

theorem orbit_total (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    ∑ g, orbitSum A g = (Fintype.card (Perm I × Perm J) : ℂ) ^ 2 * A.permanent := by
  have he (p q : Perm I × Perm J) :
      ∑ g, mono A ((joinPerm p)⁻¹ * (g * joinPerm q)) = A.permanent := by
    rw [perm_eq_sum]
    exact Equiv.sum_comp ((Equiv.mulRight (joinPerm q)).trans
      (Equiv.mulLeft (joinPerm p)⁻¹)) (mono A)
  unfold orbitSum
  rw [sum_comm]
  have hs (p : Perm I × Perm J) :
      (∑ g, ∑ q, mono A ((joinPerm p)⁻¹ * (g * joinPerm q))) =
        ∑ _ : Perm I × Perm J, A.permanent := by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => he p q
  simp only [hs]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

end Exchange

/-- Lieb's inequality for two complementary principal blocks. -/
theorem lieb_block {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix (I ⊕ J) (I ⊕ J) ℂ} (ha : A.PosSemidef) :
    (leftBlock A).permanent.re * (rightBlock A).permanent.re ≤ A.permanent.re := by
  have he := sum_le_sum (s := univ) (fun g _ => orbit_compare ha g)
  have hi : (leftBlock A).permanent.im = 0 := permanent_im_eq_zero (ha.submatrix Sum.inl)
  rw [← Complex.re_sum, ← Complex.re_sum, orbit_total, orbit_total, per_block] at he
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    hi, zero_mul, mul_zero, sub_zero, add_zero] at he
  exact le_of_mul_le_mul_left he (by positivity)

end LiebGap2

end
