module

public import LiebGap2.DominanceHierarchy

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset
open scoped Classical Matrix ComplexOrder

variable {n d m f : ℕ} {H : Subgroup (Perm (Fin n))}

theorem mixed_words (X Y : Matrix (Fin d) (Fin n) ℂ) (g h : Perm (Fin n)) :
    mono (Xᴴ * Y) (h⁻¹ * g) = ∑ w : Fin n → Fin d,
      star (word (fun i t => X t i) (w ∘ g)) * word (fun j t => Y t j) (w ∘ h) := by
  unfold mono
  rw [← Equiv.prod_comp g.symm (fun i => (Xᴴ * Y) i ((h⁻¹ * g) i))]
  simp only [Perm.mul_apply, Equiv.apply_symm_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  unfold word
  rw [prod_mul_distrib, star_prod]
  congr 1
  · rw [← Equiv.prod_comp g (fun i => star (X (w i) (g.symm i)))]
    simp only [Equiv.symm_apply_apply, Function.comp_apply]
  · rw [← Equiv.prod_comp h (fun i => Y (w i) (h⁻¹ i))]
    simp only [Perm.inv_def, Equiv.symm_apply_apply, Function.comp_apply]

def packetK (R : H →* Matrix (Fin f) (Fin f) ℂ)
    (X Y : Matrix (Fin d) (Fin n) ℂ) := ∑ g : H, mono (Xᴴ * Y) g.1 • R g

/-- The conjugate matrix coefficient puts the two column indices in reversed order. -/
theorem packet_gram (R : H →* Matrix (Fin f) (Fin f) ℂ)
    (hu : ∀ g, (R g)ᴴ * R g = 1) (X : Fin m → Matrix (Fin d) (Fin n) ℂ) :
    Matrix.PosSemidef (fun u v : Fin m × Fin f => packetK R (X u.1) (X v.1) v.2 u.2) := by
  let U (u : Fin m × Fin f) (g : H) (t : (Fin n → Fin d) × Fin f) :=
    word (fun i a => X u.1 a i) (t.1 ∘ g.1) * star (R g t.2 u.2)
  have he (u v : Fin m × Fin f) (g h : H) :
      ∑ t, star (U u g t) * U v h t =
        mono ((X u.1)ᴴ * X v.1) (h.1⁻¹ * g.1) * R (h⁻¹ * g) v.2 u.2 := by
    rw [mixed_words, ← unitary_rel R hu h g, Matrix.mul_apply, Fintype.sum_prod_type,
      sum_mul]
    apply sum_congr rfl
    intro w _
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by
      simp only [U, star_mul, star_star, Matrix.conjTranspose_apply]
      ring
  let V (u : Fin m × Fin f) (t : (Fin n → Fin d) × Fin f) := ∑ g, U u g t
  have hs (u v : Fin m × Fin f) : ∑ t, star (V u t) * V v t =
      (Fintype.card H : ℂ) * packetK R (X u.1) (X v.1) v.2 u.2 := by
    have hr (h : H) :
        (∑ g : H, mono ((X u.1)ᴴ * X v.1) (h.1⁻¹ * g.1) * R (h⁻¹ * g) v.2 u.2) =
          packetK R (X u.1) (X v.1) v.2 u.2 := by
      rw [packetK, Matrix.sum_apply]
      exact Equiv.sum_comp (Equiv.mulLeft h⁻¹)
        (fun g : H => mono ((X u.1)ᴴ * X v.1) g.1 * R g v.2 u.2)
    calc
      _ = ∑ t, ∑ h, ∑ g, star (U u g t) * U v h t := by
        simp only [V, star_sum, mul_sum]
        simp only [sum_mul]
      _ = ∑ h, ∑ g, ∑ t, star (U u g t) * U v h t := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp only [he, hr, sum_const, card_univ, nsmul_eq_mul]
  let r := Real.sqrt (Fintype.card H : ℝ)
  have hr : (r : ℂ) * r = (Fintype.card H : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card H : ℝ))]
    simp
  apply of_gram (fun u t => V u t / (r : ℂ))
  intro u v
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sum_div, hr]
  change _ = (∑ t, star (V u t) * V v t) / _
  rw [hs, mul_div_cancel_left₀ _ hn]

theorem matrix_positivity : SpecGate.fourier_matrix_positivity := by
  intro n m d f H R hu X
  let K := fun i j => packetK R (X i) (X j)
  have hp := packet_gram R hu X
  refine ⟨hp, fun i => (hp.submatrix (fun a : Fin f => (i,a))).transpose, ?_⟩
  intro i j
  obtain ⟨v,hv⟩ := gram_vectors hp
  have hm (s : Fin m) (a : Fin f) : mass (v (s,a)) = (K s s a a).re := by
    have hdiag : K s s a a = star (v (s,a)) ⬝ᵥ v (s,a) := hv (s,a) (s,a)
    rw [hdiag, ← mass_cast, Complex.ofReal_re]
  change (∑ a, ∑ b, ‖K i j a b‖ ^ 2) ≤ (∑ b, K i i b b).re * (∑ a, K j j a a).re
  rw [Complex.re_sum, Complex.re_sum, mul_sum]
  apply sum_le_sum
  intro a _
  rw [sum_mul]
  apply sum_le_sum
  intro b _
  have he : K i j a b = star (v (i,b)) ⬝ᵥ v (j,a) := hv (i,b) (j,a)
  rw [he, ← hm, ← hm]
  exact dot_cs _ _

end LiebGap2

end
