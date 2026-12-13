module

public import LiebGap2.SpecGates

@[expose] public section

noncomputable section

namespace LiebGap2

open scoped Classical Matrix ComplexOrder
open Equiv Finset SpecGate

variable {I J D : Type}

def mono [Fintype I] (A : Matrix I I ℂ) (g : Perm I) : ℂ :=
  ∏ i, A i (g i)

theorem perm_eq_sum [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    A.permanent = ∑ g, mono A g :=
  (Matrix.permanent_transpose A).symm

theorem permanent_eq_sum_permMonomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.permanent = ∑ g, permMonomial A g := perm_eq_sum A

theorem mono_inv [Fintype I] {A : Matrix I I ℂ} (h : A.IsHermitian) (g : Perm I) :
    mono A g⁻¹ = star (mono A g) := by
  unfold mono
  rw [star_prod, ← Equiv.prod_comp g (fun i => A i (g⁻¹ i))]
  apply prod_congr rfl
  intro i _
  rw [Perm.inv_def, Equiv.symm_apply_apply]
  exact (congrFun (congrFun h (g i)) i).symm

theorem permMonomial_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (g : Perm (Fin n)) :
    permMonomial A g⁻¹ = star (permMonomial A g) := mono_inv h g

theorem mono_transport [Fintype I] [Fintype J] {A : Matrix I I ℂ}
    {B : Matrix J J ℂ} (e : I ≃ J) (h : ∀ i j, B (e i) (e j) = A i j)
    {p : Perm I} {q : Perm J} (hp : ∀ i, q (e i) = e (p i)) :
    mono B q = mono A p := by
  unfold mono
  rw [← Equiv.prod_comp e (fun i => B i (q i))]
  exact prod_congr rfl fun i _ => by rw [hp, h]

theorem per_transport [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (e : I ≃ J) (h : ∀ i j, B (e i) (e j) = A i j) :
    B.permanent = A.permanent := by
  rw [perm_eq_sum, perm_eq_sum, ← Equiv.sum_comp (Equiv.permCongr e) (mono B)]
  exact sum_congr rfl fun p _ => mono_transport e h (by simp)

theorem gram_factor [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} (h : A.PosSemidef) :
    ∃ V : Matrix I I ℂ, A = Vᴴ * V := by
  let U : Matrix I I ℂ := h.isHermitian.eigenvectorUnitary.val
  let d : I → ℂ := fun i => (Real.sqrt (h.isHermitian.eigenvalues i) : ℂ)
  let D := Matrix.diagonal d
  have hd : Dᴴ = D := by
    apply Matrix.ext
    intro i j
    by_cases he : i = j
    · subst j; simp [D, d]
    · simp [D, Matrix.diagonal, he, Ne.symm he]
  have hs : D * D = Matrix.diagonal (fun i => (h.isHermitian.eigenvalues i : ℂ)) := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change d i * d i = _
    unfold d
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc
    A = U * Matrix.diagonal (fun i => (h.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
      h.isHermitian.spectral_theorem
    _ = _ := by
      rw [← hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd]
      simp only [mul_assoc]

theorem gram_vectors [Fintype I] {A : Matrix I I ℂ} (h : A.PosSemidef) :
    ∃ v : I → I → ℂ, ∀ i j, A i j = ∑ k, star (v i k) * v j k := by
  obtain ⟨V, rfl⟩ := gram_factor h
  exact ⟨fun i k => V k i, fun _ _ => rfl⟩

theorem of_gram [Fintype I] [Fintype D] {A : Matrix I I ℂ} (v : I → D → ℂ)
    (h : ∀ i j, A i j = ∑ k, star (v i k) * v j k) : A.PosSemidef := by
  let V : Matrix D I ℂ := fun k i => v i k
  have he : A = Vᴴ * V := Matrix.ext h
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self V

theorem psd_star [Fintype I] {A : Matrix I I ℂ} (h : A.PosSemidef) :
    (A.map star).PosSemidef := by
  obtain ⟨v, hv⟩ := gram_vectors h
  apply of_gram (fun i k => star (v i k))
  intro i j
  change star (A i j) = _
  simp only [hv, star_sum, star_mul, mul_comm]

theorem mono_star [Fintype I] (A : Matrix I I ℂ) (g : Perm I) :
    mono (A.map star) g = star (mono A g) := by
  unfold mono
  rewrite [star_prod]
  rfl

theorem per_star [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    (A.map star).permanent = star A.permanent := by
  simp only [perm_eq_sum, mono_star, star_sum]

def word [Fintype I] (v : I → D → ℂ) (w : I → D) : ℂ :=
  ∏ i, v i (w i)

theorem mono_words [Fintype I] [Fintype D] [DecidableEq I] {A : Matrix I I ℂ}
    (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ k, star (v i k) * v j k)
    (g h : Perm I) :
    mono A (g⁻¹ * h) = ∑ w : I → D, star (word v (w ∘ h)) * word v (w ∘ g) := by
  unfold mono
  rw [← Equiv.prod_comp h.symm (fun i => A i ((g⁻¹ * h) i))]
  simp only [Perm.mul_apply, Equiv.apply_symm_apply, hv]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  unfold word
  rw [prod_mul_distrib, star_prod]
  congr 1
  · rw [← Equiv.prod_comp h (fun i => star (v (h.symm i) (w i)))]
    simp only [Equiv.symm_apply_apply, Function.comp_apply]
  · rw [← Equiv.prod_comp g (fun i => v (g⁻¹ i) (w i))]
    simp only [Perm.inv_def, Equiv.symm_apply_apply, Function.comp_apply]

def synthesis [Fintype I] (p : J → Perm I) (v : I → D → ℂ) :
    Matrix J (I → D) ℂ := fun g w => word v (w ∘ p g)

theorem synthesis_eq [Fintype I] (p : J → Perm I) (v : I → D → ℂ)
    (g : J) (w : I → D) :
    synthesis p v g w = ∏ i, v ((p g)⁻¹ i) (w i) := by
  rw [← Equiv.prod_comp (p g) (fun i => v ((p g)⁻¹ i) (w i))]
  simp only [synthesis, word, Function.comp_apply, Perm.inv_def, Equiv.symm_apply_apply]

theorem synthesis_gram [Fintype I] [Fintype D] [DecidableEq I] {A : Matrix I I ℂ}
    (p : J → Perm I) (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ k, star (v i k) * v j k) :
    (fun g h => mono A ((p g)⁻¹ * p h) : Matrix J J ℂ) =
      synthesis p v * (synthesis p v)ᴴ := by
  apply Matrix.ext
  intro g h
  rw [Matrix.mul_apply, mono_words v hv]
  apply sum_congr rfl
  intro w _
  simp only [Matrix.conjTranspose_apply, synthesis, mul_comm]

theorem groupGram_posSemidef {n : ℕ} (H : Subgroup (Perm (Fin n)))
    {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) :
    (groupGram H A).PosSemidef := by
  obtain ⟨v, hv⟩ := gram_vectors h
  change Matrix.PosSemidef (fun g h : H => mono A (g.1⁻¹ * h.1))
  rw [synthesis_gram (fun g : H => g.1) v hv]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem norm_square (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.sq_norm]
  exact Complex.mul_conj z

theorem real_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem real_mul_im (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem double_nonneg {G : Type} [Group G] [Fintype G] {f : G → ℂ}
    (h : Matrix.PosSemidef (fun g t => f (g⁻¹ * t))) :
    0 ≤ ∑ g, f g := by
  have hs := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 (fun _ => (1 : ℂ))
  have row (g : G) : ∑ t, f (g⁻¹ * t) = ∑ t, f t := Equiv.sum_comp (Equiv.mulLeft g⁻¹) f
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_one, one_mul, mul_one, row,
    sum_const, card_univ, nsmul_eq_mul] at hs
  rw [← Complex.ofReal_natCast, Complex.nonneg_iff, real_mul_re,
    real_mul_im] at hs
  have hp : 0 < (Fintype.card G : ℝ) := by positivity
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right hs.1 hp,
    ((mul_eq_zero.mp hs.2.symm).resolve_left hp.ne').symm⟩

theorem permanent_nonneg [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : A.PosSemidef) : 0 ≤ A.permanent := by
  rw [perm_eq_sum]
  apply double_nonneg
  obtain ⟨v, hv⟩ := gram_vectors h
  rw [synthesis_gram (fun g : Perm I => g) v hv]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem permanent_re_nonneg [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : A.PosSemidef) : 0 ≤ A.permanent.re :=
  (Complex.nonneg_iff.mp (permanent_nonneg h)).1

theorem permanent_im_eq_zero [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : A.PosSemidef) : A.permanent.im = 0 :=
  (Complex.nonneg_iff.mp (permanent_nonneg h)).2.symm

end LiebGap2

end
