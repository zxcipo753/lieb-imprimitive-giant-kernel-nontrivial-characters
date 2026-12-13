module

public import LiebGap2.Gram

@[expose] public section

noncomputable section

namespace LiebGap2.Cubic

open Equiv Finset
open scoped Classical Matrix

def evenTripleSum (A : Matrix (Fin 3) (Fin 3) ℂ) := ∑ g : alternatingGroup (Fin 3), mono A g.1
def oddTripleSum (A : Matrix (Fin 3) (Fin 3) ℂ) := A.detp (-1)

theorem even_eq (A : Matrix (Fin 3) (Fin 3) ℂ) : evenTripleSum A = A.detp 1 := by
  symm
  exact sum_subtype (Perm.ofSign 1)
    (p := fun σ : Perm (Fin 3) => σ ∈ alternatingGroup (Fin 3))
    (F := inferInstanceAs (Fintype (alternatingGroup (Fin 3))))
    (fun σ => (Perm.mem_ofSign (σ := σ)).trans Perm.mem_alternatingGroup.symm) (mono A)

theorem per_split {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.permanent = A.detp 1 + A.detp (-1) := by
  rewrite [perm_eq_sum, ← Perm.ofSign_disjUnion, sum_disjUnion]
  rfl

theorem energy (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖evenTripleSum A‖ ^ 2 + ‖oddTripleSum A‖ ^ 2 =
      (‖A.permanent‖ ^ 2 + ‖A.det‖ ^ 2) / 2 := by
  rw [even_eq, oddTripleSum, per_split, Matrix.det_eq_detp_sub_detp,
    parallelogram_law_with_norm ℂ]
  ring

set_option maxHeartbeats 800000 in
theorem expand3 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    evenTripleSum A = A 0 0*A 1 1*A 2 2 + A 0 1*A 1 2*A 2 0 + A 0 2*A 1 0*A 2 1 ∧
    oddTripleSum A = A 0 0*A 1 2*A 2 1 + A 0 1*A 1 0*A 2 2 + A 0 2*A 1 1*A 2 0 := by
  have he : (Perm.ofSign 1 : Finset (Perm (Fin 3))) =
      {1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1} := by decide
  have ho : (Perm.ofSign (-1) : Finset (Perm (Fin 3))) =
      {swap 1 2, swap 0 1, swap 0 2} := by decide
  rw [even_eq, oddTripleSum, Matrix.detp, Matrix.detp, he, ho]
  constructor <;> rewrite [sum_insert, sum_insert, sum_singleton,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, add_assoc] <;> first | rfl | decide

set_option maxHeartbeats 1200000 in
theorem frame_poly (a b c d e f g h k : ℝ) :
    (a*e*k+b*f*g+c*d*h)^2 + (a*f*h+b*d*k+c*e*g)^2 ≤
      (a^2+b^2+c^2)*(d^2+e^2+f^2)*(g^2+h^2+k^2) := by
  have h0 : 0 ≤
      (b*e*k - a*f*g)^2 + (a*f*k - b*e*g)^2 + (a*e*g - b*f*k)^2 +
      (c*e*k - a*d*h)^2 + (a*d*k - c*e*h)^2 + (a*e*h - c*d*k)^2 +
      (c*f*g - b*d*h)^2 + (b*d*g - c*f*h)^2 + (b*f*h - c*d*g)^2 +
      (b*f*h - a*d*k)^2 + (a*d*h - b*f*k)^2 + (a*f*k - b*d*h)^2 +
      (c*f*h - a*e*g)^2 + (a*e*h - c*f*g)^2 + (a*f*g - c*e*h)^2 +
      (c*d*k - b*e*g)^2 + (b*e*k - c*d*g)^2 + (b*d*g - c*e*k)^2 +
      3*(a*d*g)^2 + (a*d*h)^2 + (a*d*k)^2 +
      (a*e*g)^2 + (a*e*h)^2 + (a*f*g)^2 +
      (a*f*k)^2 + (b*d*g)^2 + (b*d*h)^2 +
      (b*e*g)^2 + 3*(b*e*h)^2 + (b*e*k)^2 +
      (b*f*h)^2 + (b*f*k)^2 + (c*d*g)^2 +
      (c*d*k)^2 + (c*e*h)^2 + (c*e*k)^2 +
      (c*f*g)^2 + (c*f*h)^2 + 3*(c*f*k)^2 := by positivity
  linarith only [h0]

theorem absolute_frame (C : Matrix (Fin 3) (Fin 3) ℂ) :
    let B : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (‖C i j‖ : ℂ)
    (evenTripleSum B).re^2 + (oddTripleSum B).re^2 ≤ ∏ r, ∑ s, ‖C r s‖ ^ 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (‖C i j‖ : ℂ)
  change (evenTripleSum B).re ^ 2 + (oddTripleSum B).re ^ 2 ≤ ∏ r, ∑ s, ‖C r s‖ ^ 2
  rw [(expand3 B).1, (expand3 B).2, Fin.prod_univ_three]
  simp only [B, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, Fin.sum_univ_three]
  exact frame_poly _ _ _ _ _ _ _ _ _

def gap (d s : ℝ) := (1+(1/2)*(s-2*d^3))^2 - ((1+2*d^3)^2 + s^2 - 9*d^4)

theorem junction {d : ℝ} (hd : 0 ≤ d) (hl : d ≤ 1/2) :
    0 ≤ 1/4 - 6*d^3 + 9*d^4 - 4*d^6 := by
  have hh : 0 ≤ 1-2*d := by linarith
  have he : 0 ≤ (1/2-d)*(1/2+d*(1-2*d)+4*d^2*(1-2*d)+2*d^4+4*d^5) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [he]

theorem diagonal (d s : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) (hs : 3*d^2 ≤ s) :
    (1+2*d^3)^2 + s^2 - 9*d^4 ≤ (1 + (1/2) * max (s-2*d^3) (2*s-1))^2 := by
  have hh (h : d ≤ 1/2) : 0 ≤ gap d (3*d^2) := by
    have hl : 0 ≤ 3*d^2*(1-2*d) := mul_nonneg (by positivity) (by linarith)
    unfold gap
    nlinarith only [hl, show 0 ≤ (1+2*d^3)*(3*d^2*(1-2*d)) from
      mul_nonneg (by positivity) hl, sq_nonneg (3*d^2*(1-2*d))]
  rcases le_total d (1/2) with h|h
  · have hj := junction hd h
    rcases le_total s (1-2*d^3) with hl|hl
    · rw [max_eq_left (show 2*s-1 ≤ s-2*d^3 by linarith), ← sub_nonneg]
      change 0 ≤ gap d s
      let r := 1-d^3-3/4*(3*d^2+(1-2*d^3))
      rcases le_total 0 r with hr|hr
      · have he := mul_nonneg (sub_nonneg.mpr hs) hr
        have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
        unfold r at he
        have hb := hh h
        unfold gap at hb ⊢
        linarith only [hb, he, hp]
      · have he := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) hr
        have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
        unfold r at he
        unfold gap
        linarith only [hj, he, hp]
    · rw [max_eq_right (show s-2*d^3 ≤ 2*s-1 by linarith)]
      linarith only [hl,hj]
  · have h₁ : 0 ≤ (d-1/2)*(1+2*d*(1-d)) :=
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg zero_le_one
        (mul_nonneg (by positivity) (sub_nonneg.mpr hu)))
    have he : 1+2*d^3 ≤ 1/2+3*d^2 := by linarith only [h₁]
    have ht := pow_le_pow_left₀ (by positivity) he 2
    have hx : 0 ≤ d^2*(d-1/2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)
    have hy := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) h 2
    rw [max_eq_right (show s-2*d^3 ≤ 2*s-1 by linarith)]
    linarith only [ht,hs]

theorem bounds : SpecGate.cubic_operator_bounds := by
  refine ⟨fun C => ⟨energy C, absolute_frame C⟩, diagonal, ?_⟩
  norm_num [max_def]

end LiebGap2.Cubic

end
