module

public import LiebGap2.DominanceHierarchy
public import LiebGap2.LiebBlock

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset SpecGate
open scoped Classical Matrix ComplexOrder

variable {G : Type} [Group G] [Fintype G] {m k : ℕ}

theorem transfer_one (p : G →* Perm (Fin m)) (f : G → ℂ) :
    transfer p.rangeRestrict f 1 = ∑ x : p.ker, f x.1 := by
  unfold transfer extendZero
  have he (g : G) : p.rangeRestrict g = 1 ↔ p g = 1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  simp only [he]
  rw [sum_support (fun x : p.ker => x.1) Subtype.val_injective]
  · exact sum_congr rfl fun x _ => by simp [show p x.1 = 1 from x.2]
  · intro x hx
    exact ⟨⟨x, show p x = 1 from by by_contra h; exact hx (ite_eq_right h)⟩,rfl⟩

theorem Strong.injective (p : G →* Perm (Fin k)) (hb : Strong p.range)
    (hp : Function.Injective p) {A : Matrix (Fin k) (Fin k) ℂ} (ha : A.PosSemidef)
    {f : G → ℂ} (hf : PD f) :
    (eval f (fun g => mono A (p g))).re ≤ (f 1).re * A.permanent.re := by
  have hi : Function.Injective p.rangeRestrict :=
    fun _ _ h => hp (congrArg Subtype.val h)
  have h := hb A ha _ (hf.transfer p.rangeRestrict)
  rw [transfer_inj _ hi] at h
  have he := eval_transfer p.rangeRestrict f (fun g : p.range => mono A g.1)
  convert h using 2
  convert he.symm
  rfl

theorem projection_step (p : G →* Perm (Fin m)) (s : G →* Perm (Fin k))
    (hu : Strong p.range) {A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ}
    (ha : A.PosSemidef) {f : G → ℂ} (hf : PD f)
    (hv : (eval (fun x : p.ker => f x.1) (fun x => mono (rightBlock A) (s x.1))).re ≤
      (f 1).re * (rightBlock A).permanent.re) :
    (eval f (fun g => mono A (joinPerm (p g,s g)))).re ≤ (f 1).re * A.permanent.re := by
  let t := fun g => f g * mono (rightBlock A) (s g)
  have ht : PD t := hf.prod (mono_PD (ha.submatrix Sum.inr) s)
  have h' := hu (leftBlock A) (ha.submatrix Sum.inl) _ (ht.transfer p.rangeRestrict)
  have h : (eval t (fun g => mono (leftBlock A) (p g))).re ≤
      (transfer p.rangeRestrict t 1).re * (leftBlock A).permanent.re := by
    have htr := eval_transfer p.rangeRestrict t (fun g : p.range => mono (leftBlock A) g.1)
    convert h' using 2
    convert htr.symm
    rfl
  rw [transfer_one] at h
  have he : eval f (fun g => mono A (joinPerm (p g,s g))) =
      eval t (fun g => mono (leftBlock A) (p g)) := by
    unfold eval
    exact sum_congr rfl fun g _ => by dsimp only; rw [mono_join]; unfold t; ring
  rw [he]
  refine h.trans ((mul_le_mul_of_nonneg_right hv
    (permanent_re_nonneg (ha.submatrix Sum.inl))).trans ?_)
  rw [mul_assoc, mul_comm (rightBlock A).permanent.re]
  exact mul_le_mul_of_nonneg_left (lieb_block ha) (Complex.nonneg_iff.mp hf.one).1

theorem restrict_action {a n : ℕ} (L : Subgroup (Perm (Fin n))) (e : Fin a → Fin n)
    (hi : Function.Injective e) (h : ∀ g : L, ∀ i, ∃ j, e j = g.1 (e i)) :
    ∃ p : L →* Perm (Fin a), ∀ g : L, ∀ i, g.1 (e i) = e (p g i) := by
  choose r hr using fun g : L => restrict_perm e hi g.1 (h g)
  have ho : r 1 = 1 := Equiv.ext fun i => hi (hr 1 i)
  have hm (g t : L) : r (g*t) = r g * r t := by
    apply Equiv.ext
    intro i
    apply hi
    change e (r (g*t) i) = e (r g (r t i))
    rewrite [hr, hr, hr]
    rfl
  let p : L →* Perm (Fin a) := { toFun := r, map_one' := ho, map_mul' := hm }
  exact ⟨p,fun g i => (hr g i).symm⟩

theorem projection : SpecGate.removing_invariant_set := by
  intro m k G
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  constructor
  · intro hl hr
    obtain ⟨p,hp⟩ := restrict_action G (fun i : Fin m => e (.inl i))
      (fun _ _ h => Sum.inl.inj (e.injective h)) hl
    obtain ⟨s,hs⟩ := restrict_action G (fun i : Fin k => e (.inr i))
      (fun _ _ h => Sum.inr.inj (e.injective h)) hr
    exact ⟨p,s,hp,hs⟩
  intro p s hl hr
  let q := s.comp p.ker.subtype
  have hi : Function.Injective q := by
    intro x y he
    have hp : p x.1 = p y.1 := (show p x.1 = 1 from x.2).trans (show p y.1 = 1 from y.2).symm
    change s x.1 = s y.1 at he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl a => exact (hl x.1 a).trans (by rw [hp]; exact (hl y.1 a).symm)
    | inr b => exact (hr x.1 b).trans (by rw [he]; exact (hr y.1 b).symm)
  have lemmaP (hu : HasVectorDominance p.range)
      (A : Matrix (Fin (m+k)) (Fin (m+k)) ℂ) (ha : A.PosSemidef) (f : G → ℂ) (hf : PD f)
      (hv : (eval (fun x : p.ker => f x.1)
        (fun x => mono (rightBlock (A.submatrix e e)) (q x))).re ≤
        (f 1).re * (rightBlock (A.submatrix e e)).permanent.re) :
      (eval f (fun g => mono A g.1)).re ≤ (f 1).re * A.permanent.re := by
    have hm (g : G) : mono A g.1 = mono (A.submatrix e e) (joinPerm (p g,s g)) := by
      apply mono_transport e (fun _ _ => rfl)
      rintro (i | j)
      · exact hl g i
      · exact hr g j
    rw [per_transport (A := A.submatrix e e) (B := A) e (fun _ _ => rfl)]
    simp only [hm]
    exact projection_step p s (vector_iff_strong.mp hu) (ha.submatrix e) hf hv
  constructor
  · intro hu hv
    apply trace_iff_bound.mpr
    intro A ha f hf
    apply lemmaP hu A ha f hf.pos
    have hs : State (fun x : p.ker => f x.1) :=
      ⟨hf.pos.pull p.ker.subtype, fun t g => hf.center t.1 g.1⟩
    exact Bound.injective q (bound_of_trace hv) hi ((ha.submatrix e).submatrix Sum.inr) hs
  · intro hu hv
    apply vector_iff_strong.mpr
    intro A ha f hf
    apply lemmaP hu A ha f hf
    exact Strong.injective q (vector_iff_strong.mp hv) hi ((ha.submatrix e).submatrix Sum.inr)
      (hf.pull p.ker.subtype)

end LiebGap2

end
