module

public import LiebGap2.ParityFilter
public import LiebGap2.CubicOperator
public import LiebGap2.ReciprocalTransfer
public import LiebGap2.Polarization

@[expose] public section

noncomputable section

namespace LiebGap2.Binary

open Finset
open scoped Classical

variable {m : ℕ}

def Const (x : Vec m) := x = 0 ∨ x = 1
def EvenVec (x : Vec m) := (∑ i, x i) = 0

theorem saturated (C : Submodule F (Vec m)) (hc : ∀ x, EvenVec x → x ∈ C) :
    (∀ x, x ∈ C ↔ EvenVec x) ∨ ∀ x, x ∈ C := by
  by_cases h : ∀ x ∈ C, EvenVec x
  · exact Or.inl fun x => ⟨h x,hc x⟩
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have hs := (bits (∑ i, a i)).resolve_left hn
  right
  intro x
  rcases bits (∑ i, x i) with hx|hx
  · exact hc x hx
  have he : EvenVec (x-a) := by simp [EvenVec, sum_sub_distrib, hx, hs]
  exact (sub_add_cancel x a) ▸ C.add_mem (hc _ he) ha

theorem four (hm : 5 ≤ m) (C : Submodule F (Vec m))
    (hc : ∀ g : alternatingGroup (Fin m), ∀ v ∈ C, v ∘ g.1 ∈ C) :
    (∀ x, x ∈ C ↔ x = 0) ∨ (∀ x, x ∈ C ↔ Const x) ∨
    (∀ x, x ∈ C ↔ EvenVec x) ∨ ∀ x, x ∈ C := by
  rcases (dichotomy m hm).1 C hc with h|h
  · have ht (x) (hx : x ∈ C) : Const x := by
      let i : Fin m := ⟨0, by omega⟩
      rcases bits (x i) with he|he
      · exact Or.inl (funext fun j => (h x hx j i).trans he)
      · exact Or.inr (funext fun j => (h x hx j i).trans he)
    by_cases h1 : (1 : Vec m) ∈ C
    · refine Or.inr (Or.inl fun x => ⟨ht x,?_⟩)
      rintro (rfl | rfl)
      · exact C.zero_mem
      · exact h1
    · left
      intro x
      exact ⟨fun hx => (ht x hx).resolve_right (fun he => h1 (he ▸ hx)),
        fun he => he.symm ▸ C.zero_mem⟩
  · exact Or.inr (Or.inr (saturated C h))

def shapes (x q : Vec m) : Fin 9 → Prop :=
  ![q = 0 ∧ x = 0, q = 0 ∧ Const x, q = 0 ∧ EvenVec x, q = 0,
    Const q, Const q ∧ EvenVec x, (q = 0 ∧ EvenVec x) ∨ (q = 1 ∧ (∑ i, x i) = 1),
    EvenVec q, (x,q) ∈ (⊤ : Submodule F (Vec m × Vec m))]

theorem exhaustive (m : ℕ) (hm : 5 ≤ m) (M : Submodule F (Vec m × Vec m))
    (hex : ∀ x q, (x,q) ∈ M → ∀ e : Vec m, (∑ i, e i) = 0 → (x+e*q,q) ∈ M)
    (hg : ∀ x q, (x,q) ∈ M → ∀ g : alternatingGroup (Fin m), (x ∘ g.1,q ∘ g.1) ∈ M) :
    ∃ j : Fin 9, ∀ x q, (x,q) ∈ M ↔ shapes x q j := by
  let C := M.comap (LinearMap.inl F (Vec m) (Vec m))
  let Q := M.map (LinearMap.snd F (Vec m) (Vec m))
  have hC : ∀ g : alternatingGroup (Fin m), ∀ v ∈ C, v ∘ g.1 ∈ C := by
    intro g v hv
    exact hg v 0 hv g
  have hQ (q : Vec m) : q ∈ Q ↔ ∃ x, (x,q) ∈ M := by
    constructor
    · rintro ⟨⟨x,y⟩,h,he⟩
      change y = q at he
      subst y
      exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      exact ⟨(x,q),h,rfl⟩
  have hq : ∀ g : alternatingGroup (Fin m), ∀ v ∈ Q, v ∘ g.1 ∈ Q := by
    intro g q h
    obtain ⟨x,hx⟩ := (hQ q).mp h
    exact (hQ _).mpr ⟨_,hg x q hx g⟩
  have hprod (q : Vec m) (hq' : q ∈ Q) (e : Vec m) (he : EvenVec e) : e*q ∈ C := by
    obtain ⟨x,hx⟩ := (hQ q).mp hq'
    have h := M.sub_mem (hex x q hx e he) hx
    change (x + e*q - x,q-q) ∈ M at h
    rw [add_sub_cancel_left,sub_self] at h
    exact h
  have hf (x q a : Vec m) (ha : (a,q) ∈ M) : (x,q) ∈ M ↔ x-a ∈ C := by
    constructor
    · intro hx
      have h := M.sub_mem hx ha
      change (x-a,q-q) ∈ M at h
      rw [sub_self] at h
      exact h
    · intro hx
      have h := M.add_mem (show (x-a,(0 : Vec m)) ∈ M from hx) ha
      change (x-a+a,0+q) ∈ M at h
      rwa [sub_add_cancel,zero_add] at h
  have full (ht : ∀ x, x ∈ C) (x q : Vec m) : (x,q) ∈ M ↔ q ∈ Q := by
    refine ⟨fun h => (hQ q).mpr ⟨x,h⟩,?_⟩
    intro h
    obtain ⟨a,ha⟩ := (hQ q).mp h
    exact (hf x q a ha).mpr (ht _)
  have large (ht : ∀ q, EvenVec q → q ∈ Q) : ∀ x, x ∈ C := by
    have hu (i : Fin m) : unitVec i ∈ C := by
      obtain ⟨j,hj,_⟩ := third_letter hm i i
      obtain ⟨k,hk,hkj⟩ := third_letter hm i j
      have hp := hprod _ (ht _ (edge_zero i j)) _ (edge_zero i k)
      have he : edge i k * edge i j = unitVec i := by
        funext t
        by_cases h : t = i
        · subst t; simp [edge,unitVec,hj.symm,hk.symm]
        by_cases h' : t = k
        · subst t; simp [edge,unitVec,hk,hkj]
        simp [edge,unitVec,h,h']
      rwa [he] at hp
    intro x
    rw [← expand x]
    exact C.sum_mem fun i _ => C.smul_mem _ (hu i)
  rcases four hm Q hq with h0|hr|he|ht
  · have h (x q) : (x,q) ∈ M ↔ q = 0 ∧ x ∈ C := by
      constructor
      · intro hx
        have hn := (h0 q).mp ((hQ q).mpr ⟨x,hx⟩)
        subst q
        exact ⟨rfl,hx⟩
      · rintro ⟨rfl,hx⟩
        exact hx
    rcases four hm C hC with z|r|e|t
    · exact ⟨0,fun x q => (h x q).trans (and_congr_right' (z x))⟩
    · exact ⟨1,fun x q => (h x q).trans (and_congr_right' (r x))⟩
    · exact ⟨2,fun x q => (h x q).trans (and_congr_right' (e x))⟩
    · exact ⟨3,fun x q => (h x q).trans (and_iff_left (t x))⟩
  · have h1 := (hr 1).mpr (Or.inr rfl)
    have hc (x) (hx : EvenVec x) : x ∈ C := by simpa using hprod 1 h1 x hx
    rcases saturated C hc with hE|hT
    · obtain ⟨a,ha⟩ := (hQ 1).mp h1
      have h (x q) : (x,q) ∈ M ↔
          (q = 0 ∧ EvenVec x) ∨ (q = 1 ∧ ∑ i, x i = ∑ i, a i) := by
        have h' (x) : (x,(1 : Vec m)) ∈ M ↔ ∑ i, x i = ∑ i, a i := by
          rw [hf x 1 a ha, hE]
          simp [EvenVec, sum_sub_distrib, sub_eq_zero]
        constructor
        · intro hx
          rcases (hr q).mp ((hQ q).mpr ⟨x,hx⟩) with rfl|rfl
          · exact Or.inl ⟨rfl, (hE x).mp hx⟩
          · exact Or.inr ⟨rfl,(h' x).mp hx⟩
        · rintro (⟨rfl,hx⟩ | ⟨rfl,hx⟩)
          · exact (hE x).mpr hx
          · exact (h' x).mpr hx
      rcases bits (∑ i, a i) with hz|ho
      · refine ⟨5, fun x q => (h x q).trans ?_⟩
        change _ ↔ Const q ∧ EvenVec x
        rw [hz]
        unfold Const EvenVec
        tauto
      · refine ⟨6, fun x q => (h x q).trans ?_⟩
        rewrite [ho]
        exact Iff.rfl
    · exact ⟨4,fun x q => (full hT x q).trans (hr q)⟩
  · exact ⟨7,fun x q => (full (large fun q => (he q).mpr) x q).trans (he q)⟩
  · refine ⟨8, fun x q => ?_⟩
    exact ⟨fun _ => Submodule.mem_top,fun _ => (full (large fun t _ => ht t) x q).mpr (ht q)⟩

/-- The third probe depends on the parity of the length. The last two test
whether the projected space contains a nonconstant even vector or a unit vector. -/
def signatures (b : Bool) : Fin 9 → Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  ![(false,false,false,false,false,false,false),
    (false,false,true,false,false,false,false),
    (false,true,b,false,false,false,false),
    (true,true,true,false,false,false,false),
    (true,true,true,true,true,false,false),
    (false,true,b,true,false,false,false),
    (false,true,b,false,true,false,false),
    (true,true,true,b,b,true,false),
    (true,true,true,true,true,true,true)]

theorem signatures_inj (b : Bool) (i j : Fin 9) (h : signatures b i = signatures b j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> cases b <;> simp_all [signatures]

set_option maxHeartbeats 800000 in
theorem distinct_shapes (hm : 5 ≤ m) (r s : Fin 9)
    (h : ∀ x q : Vec m, shapes x q r ↔ shapes x q s) : r = s := by
  let i : Fin m := ⟨0,by omega⟩
  let : Nonempty (Fin m) := ⟨i⟩
  obtain ⟨j,hj,_⟩ := third_letter hm i i
  obtain ⟨k,hk,hkj⟩ := third_letter hm i j
  let u := unitVec i
  let v := edge i j
  have h10 : (1 : Vec m) ≠ 0 := by
    intro he
    have hh := congrFun he i
    simp at hh
  have hu : u ≠ 0 := by
    intro he
    have hh := congrFun he i
    simp [u,unitVec] at hh
  have hu' : u ≠ 1 := by
    intro he
    have hh := congrFun he j
    simp [u,unitVec,hj] at hh
  have hv : v ≠ 0 := by
    intro he
    have hh := congrFun he i
    simp [v,edge,unitVec,hj.symm] at hh
  have hv' : v ≠ 1 := by
    intro he
    have hh := congrFun he k
    simp [v,edge,unitVec,hk,hkj] at hh
  have su : ∑ t, u t = 1 := by simp [u,unitVec]
  have sv : ∑ t, v t = 0 := edge_zero _ _
  have h10f : (1 : F) ≠ 0 := by decide
  let test (P : Prop) := if P then true else false
  have ht : test True = true := by simp [test]
  have hf : test False = false := by simp [test]
  let b := test (EvenVec (1 : Vec m))
  let probe (a : Fin 9) := (test (shapes u 0 a), test (shapes v 0 a),
    test (shapes (1 : Vec m) 0 a), test (shapes (0 : Vec m) 1 a),
    test (shapes u 1 a), test (shapes 0 v a), test (shapes 0 u a))
  have he (a : Fin 9) : probe a = signatures b a := by
    fin_cases a <;>
      simp [probe, signatures, shapes, Const, b, EvenVec,
        h10, h10.symm, hu, hu', hv, hv', su, sv, h10f, h10f.symm, ht, hf]
  apply signatures_inj b
  rw [← he, ← he]
  unfold probe
  simp only [h]

theorem nine (m : ℕ) (hm : 5 ≤ m) (M : Submodule F (Vec m × Vec m))
    (hex : ∀ x q, (x,q) ∈ M → ∀ e : Vec m, (∑ i, e i) = 0 → (x+e*q,q) ∈ M)
    (hg : ∀ x q, (x,q) ∈ M → ∀ g : alternatingGroup (Fin m), (x ∘ g.1,q ∘ g.1) ∈ M) :
    ∃! j : Fin 9, ∀ x q, (x,q) ∈ M ↔ shapes x q j := by
  obtain ⟨j,hj⟩ := exhaustive m hm M hex hg
  exact ⟨j,hj,fun r hr => distinct_shapes hm r j fun x q => (hr x q).symm.trans (hj x q)⟩

end LiebGap2.Binary

end

noncomputable section

namespace LiebGap2.Quartets

open Finset Equiv
open scoped Classical Matrix ComplexOrder

theorem slope (m : ℕ) (hm : 6 ≤ m) (P : ℝ) (hp : 1 ≤ P) :
    (((P+1)/2)^m + ((P-1)/2)^m) ^ (1/(m : ℝ)) ≤ 1 + 2 ^ (1/(m : ℝ)-1) * (P-1) := by
  let u := (P-1)/2
  have hu : 0 ≤ u := by unfold u; linarith
  have hn : m ≠ 0 := by omega
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h := Real.Lp_add_le univ ![(1 : ℝ),0] (fun _ : Fin 2 => u) hm'
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    abs_of_nonneg hu, abs_of_nonneg (add_nonneg zero_le_one hu), abs_one, abs_zero,
    Real.rpow_natCast, one_pow, zero_pow hn, add_zero, Real.one_rpow] at h
  rw [show (P+1)/2 = 1+u by unfold u; ring]
  refine h.trans_eq ?_
  rw [← two_mul, Real.mul_rpow (by norm_num) (pow_nonneg hu m),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, one_div,
    Real.pow_rpow_inv_natCast hu hn]
  unfold u
  ring

theorem slope6 : (2 : ℝ) ^ (1/(6 : ℝ)-1) < 18/25 := by
  apply lt_of_pow_lt_pow_left₀ 6 (by norm_num : (0 : ℝ) ≤ 18/25)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (1/(6:ℝ)-1)*((6:ℕ) : ℝ) = -((5:ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  norm_num

def lin (D R : ℝ) := 1 + D + 5*R
def rad (S D R : ℝ) := S*(S^2/3-2*D+2*S-2-4*R)/3
def floorR (t : ℝ) := (2+t^2)/3-2+((4+t)/3)^2*(2-(4+t)/3)
def floorD (S R : ℝ) := S-1-2*R-S^2/6
def Conclusion (S D R : ℝ) :=
  0 < lin D R - Real.sqrt (rad S D R) ∨ (S = 2 ∧ R = 0 ∧ 4-2*S+2*R = 0)

theorem improve {S D R d r : ℝ} (hs : 0 ≤ S) (hr : r ≤ R) (hd : d+2*r ≤ D+2*R)
    (hl : 0 < lin d r) (hg : rad S d r < (lin d r)^2 ∨
      (S = 2 ∧ r = 0 ∧ rad S d r ≤ (lin d r)^2)) : Conclusion S D R := by
  have ht : lin d r ≤ lin D R := by unfold lin; linarith
  have hn := hl.trans_le ht
  have hu : rad S D R ≤ rad S d r := by
    unfold rad
    linarith only [mul_le_mul_of_nonneg_left hd hs]
  rcases hg with h|⟨he,hz,h⟩
  · exact Or.inl (sub_pos.mpr ((Real.sqrt_lt' hn).mpr
      (hu.trans_lt (h.trans_le (pow_le_pow_left₀ hl.le ht 2)))))
  · rcases hr.eq_or_lt with hh|hh
    · right
      exact ⟨he,hh.symm.trans hz,by linarith⟩
    · have ht' : lin d r < lin D R := by unfold lin; linarith
      exact Or.inl (sub_pos.mpr ((Real.sqrt_lt' hn).mpr
        ((hu.trans h).trans_lt (pow_lt_pow_left₀ ht' hl.le (by decide : 2 ≠ 0)))))

set_option maxHeartbeats 800000 in
theorem interval0 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    1/100 ≤ lin 0 (floorR t) ∧
    1/100 ≤ (lin 0 (floorR t))^2 - rad ((2+t^2)/3) 0 (floorR t) := by
  have h₂ : 0 ≤ (1-t) := by linarith
  constructor
  · rw [← sub_nonneg]
    have he : lin 0 (floorR t) - 1/100 =
        (673/2700)*t^0*(1-t)^4 + (673/675)*t^1*(1-t)^3 +
        (923/450)*t^2*(1-t)^2 + (1298/675)*t^3*(1-t)^1 +
        (1673/2700)*t^4*(1-t)^0 := by
      unfold lin floorR
      ring
    rw [he]
    positivity
  · rw [← sub_nonneg]
    have he : (lin 0 (floorR t))^2 - rad ((2+t^2)/3) 0 (floorR t) - 1/100 =
        (2971/72900)*t^0*(1-t)^6 + (2971/12150)*t^1*(1-t)^5 +
        (3931/4860)*t^2*(1-t)^4 + (5381/3645)*t^3*(1-t)^3 +
        (8111/4860)*t^4*(1-t)^2 + (11471/12150)*t^5*(1-t)^1 +
        (12871/72900)*t^6*(1-t)^0 := by
      unfold lin rad floorR
      ring
    rw [he]
    positivity

set_option maxHeartbeats 800000 in
theorem interval1 (t : ℝ) (ha : 1 ≤ t) (hb : t ≤ 2) :
    1/100 ≤ lin (floorD ((2+t^2)/3) (floorR t)) (floorR t) ∧
    (2-t)/100 ≤ (lin (floorD ((2+t^2)/3) (floorR t)) (floorR t))^2 - rad ((2+t^2)/3) (floorD ((2+t^2)/3) (floorR t)) (floorR t) := by
  have h₁ : 0 ≤ t-1 := by linarith
  have h₂ : 0 ≤ (2-t) := by linarith
  constructor
  · rw [← sub_nonneg]
    have he : lin (floorD ((2+t^2)/3) (floorR t)) (floorR t) - 1/100 =
        (541/900)*(t-1)^0*(2-t)^4 + (716/225)*(t-1)^1*(2-t)^3 +
        (8219/1350)*(t-1)^2*(2-t)^2 + (1091/225)*(t-1)^3*(2-t)^1 +
        (397/300)*(t-1)^4*(2-t)^0 := by
      unfold lin floorD floorR
      ring
    rw [he]
    positivity
  · rw [← sub_nonneg]
    have he : (lin (floorD ((2+t^2)/3) (floorR t)) (floorR t))^2 - rad ((2+t^2)/3) (floorD ((2+t^2)/3) (floorR t)) (floorR t) - (2-t)/100 =
        (286/2025)*(t-1)^0*(2-t)^8 + (13333/8100)*(t-1)^1*(2-t)^7 +
        (190397/24300)*(t-1)^2*(2-t)^6 + (32393/1620)*(t-1)^3*(2-t)^5 +
        (433217/14580)*(t-1)^4*(2-t)^4 + (208699/8100)*(t-1)^5*(2-t)^3 +
        (32611/2700)*(t-1)^6*(2-t)^2 + (6373/2700)*(t-1)^7*(2-t)^1 := by
      unfold lin rad floorD floorR
      ring
    rw [he]
    positivity

theorem last (S : ℝ) (hs : 2 ≤ S) (hu : S ≤ 6) :
    0 < lin (floorD S (S-2)) (S-2) ∧
    (rad S (floorD S (S-2)) (S-2) < (lin (floorD S (S-2)) (S-2))^2 ∨
      (S = 2 ∧ S-2 = 0 ∧ rad S (floorD S (S-2)) (S-2) ≤ (lin (floorD S (S-2)) (S-2))^2)) := by
  constructor
  · unfold lin floorD
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  · rcases hs.eq_or_lt with he|he
    · subst S
      right
      norm_num [rad,lin,floorD]
    · left
      have h : 0 < S-2 := sub_pos.mpr he
      rw [← sub_pos]
      have hd : (lin (floorD S (S-2)) (S-2))^2 - rad S (floorD S (S-2)) (S-2) =
          (S-2)*(224 + (S-2)*(S^2-52*S+436))/36 := by
        unfold lin rad floorD
        ring
      rw [hd]
      have hh : 0 < S^2-52*S+436 := by nlinarith
      positivity

theorem rigidity : SpecGate.dihedral_nine_spaces_and_a4_rigidity := by
  refine ⟨Binary.nine, slope, slope6, ?_, ?_⟩
  · intro S D R H
    rcases H with ⟨t,ht,hu,rfl,hr,h⟩ | ⟨hs,hu,hr,hd⟩
    · change floorR t ≤ R at hr
      rcases h with ⟨h1,hd⟩|⟨h1,hd⟩
      · obtain ⟨hl,hg⟩ := interval0 t ht h1
        exact improve (d := 0) (by positivity) hr (by linarith) (by linarith) (Or.inl (by linarith))
      · obtain ⟨hl,hg⟩ := interval1 t h1 hu
        apply improve (d := floorD ((2+t^2)/3) (floorR t)) (by positivity) hr
          (by unfold floorD; linarith) (by linarith)
        rcases hu.eq_or_lt with he|he
        · subst t
          right
          norm_num [floorR,floorD,rad,lin]
        · left; linarith
    · obtain ⟨hl,hg⟩ := last S hs hu
      exact improve (by linarith) hr (by unfold floorD; linarith) hl hg
  · intro a b c d e ha hb hc hd he
    have h₁ : (457/1000 : ℝ) ≤ b := by linarith
    have h₂ : (457/1000 : ℝ) ≤ c := by linarith
    have h₃ : (457/1000 : ℝ) ≤ d := by linarith
    have h₄ : (457/1000 : ℝ) ≤ e := by linarith
    linarith [mul_le_mul ha h₄ (by norm_num) (by linarith),
      mul_le_mul h₁ h₃ (by norm_num) (by linarith),pow_le_pow_left₀ (by norm_num) h₂ 2]

end LiebGap2.Quartets

end

noncomputable section

namespace LiebGap2.Witness

open Equiv Finset Complex Polarization
open scoped Classical Matrix ComplexOrder

theorem scaled_projection {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.IsHermitian) {r : ℂ} (hr : 0 ≤ r⁻¹) (hn : r ≠ 0) (he : A*A = r • A) :
    A.PosSemidef := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self A).smul hr
  rwa [show Aᴴ = A from ha, he, inv_smul_smul₀ hn] at hp

def param (u : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![3,u,u,-u; -u,3,u,u; -u,-u,3,-u; u,-u,u,3]

def K_tetra : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,1,-1; -1,0,1,1; -1,-1,0,-1; 1,-1,1,0]

def root := I * (Real.sqrt 3 : ℂ)
def G_tetra := (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + root • K_tetra

theorem root_sq : root^2 = -3 := by
  rw [root, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem param_eq : G_tetra = param root := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [G_tetra, param, K_tetra, Matrix.one_apply]

theorem herm : G_tetra.IsHermitian := by
  rw [param_eq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [param,root,Complex.star_def]

set_option maxHeartbeats 800000 in
theorem square (u : ℂ) (hu : u^2 = -3) : param u * param u = (6 : ℂ) • param u := by
  have hh : u*u = -3 := by rwa [← pow_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [param, Matrix.mul_apply, Fin.sum_univ_four, neg_mul, mul_neg, hh] <;> ring

theorem tetra_square : G_tetra * G_tetra = (6 : ℂ) • G_tetra := by
  rw [param_eq]
  exact square root root_sq

theorem tetra_det : G_tetra.det = 0 := by
  by_contra hn
  have hu := (Matrix.isUnit_iff_isUnit_det G_tetra).mpr (isUnit_iff_ne_zero.mpr hn)
  have he : G_tetra = (6 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    apply hu.mul_left_cancel
    rw [tetra_square, mul_smul_comm, mul_one]
  rw [param_eq] at he
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) he
  norm_num [param] at h

def tuple4 (a b c d : Bool) : Fin 4 → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

theorem sum_bit4 (F : (Fin 4 → Bool) → ℂ) :
    ∑ s, F s = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, F (tuple4 a b c d) := by
  let e : Bool × Bool × Bool × Bool ≃ (Fin 4 → Bool) := {
    toFun p := tuple4 p.1 p.2.1 p.2.2.1 p.2.2.2
    invFun s := (s 0, s 1, s 2, s 3)
    left_inv _ := rfl
    right_inv s := by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e F]
  simp only [Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 1200000 in
theorem tetra_poly (u : ℂ) :
    (param u).permanent = 81 - 54*u^2 - 3*(u^2)^2 := by
  rw [ryser, sum_bit4]
  simp only [Fintype.sum_bool, parity, Fin.prod_univ_four, Fin.sum_univ_four, tuple4, bit,
    ite_true]
  norm_num [param]
  ring

theorem tetra_per : G_tetra.permanent = 216 := by
  rw [param_eq, tetra_poly, root_sq]
  norm_num

def klein : Finset (Perm (Fin 4)) := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}
def cycle : Perm (Fin 4) := swap 0 1 * swap 1 2
def cosetSum (A : Matrix (Fin 4) (Fin 4) ℂ) (σ : Perm (Fin 4)) := ∑ g ∈ klein, mono A (σ*g)

set_option maxHeartbeats 800000 in
theorem cos_poly (u : ℂ) :
    cosetSum (param u) 1 = 81+3*(u^2)^2 ∧ cosetSum (param u) cycle = -12*u^2*u ∧
      cosetSum (param u) cycle⁻¹ = 12*u^2*u := by
  have he (g : Perm (Fin 4)) : cosetSum (param u) g =
      mono (param u) (g * 1) + (mono (param u) (g * (swap 0 1 * swap 2 3)) +
      (mono (param u) (g * (swap 0 2 * swap 1 3)) +
      mono (param u) (g * (swap 0 3 * swap 1 2)))) := by
    rw [cosetSum, klein, sum_insert, sum_insert, sum_insert, sum_singleton] <;> decide
  simp only [he,mono,Fin.prod_univ_four]
  refine ⟨?_,?_,?_⟩
  · change 3*3*3*3 + (u*(-u)*(-u)*u + (u*u*(-u)*(-u) + (-u)*u*(-u)*u)) = 81+3*(u^2)^2
    ring
  · change u*u*(-u)*3 + (u*3*(-u)*u + (3*u*(-u)*u + (-u)*(-u)*3*(-u))) = -12*u^2*u
    ring
  · change u*(-u)*(-u)*3 + (3*u*(-u)*(-u) + (u*u*3*u + (-u)*3*(-u)*u)) = 12*u^2*u
    ring

theorem cosets : cosetSum G_tetra 1 = 108 ∧ cosetSum G_tetra cycle = 36*root ∧
    cosetSum G_tetra cycle⁻¹ = -36*root := by
  obtain ⟨a,b,c⟩ := cos_poly root
  rw [param_eq,a,b,c,root_sq]
  norm_num

theorem phases (u : ℂ) (hu : u^2 = -3) :
    let w := (-1+u)/2
    let f := fun j : ℕ => (108 : ℂ) + w^j * (36*u) + w^(2*j) * (-36*u)
    f 0 = 108 ∧ f 1 = 0 ∧ f 2 = 216 := by
  let w := (-1+u)/2
  have he : w^2 = (-1-u)/2 := by unfold w; linear_combination hu/4
  have hf : w^4 = w := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,he]
    unfold w
    linear_combination hu/4
  constructor
  · ring
  constructor
  · change 108+w^1*(36*u)+w^2*(-36*u) = 0
    rw [he]
    unfold w
    linear_combination 36 * hu
  · change 108+w^2*(36*u)+w^4*(-36*u) = 216
    rw [he,hf]
    unfold w
    linear_combination -36 * hu

def D_roots : Matrix (Fin 2) (Fin 4) ℂ := !![1,1,1,1; 0,0,1,I]
def A_D8 := D_rootsᴴ * D_roots
def terms (j : ℕ) := mono A_D8 (finRotate 4 ^ j)
def chars (l : ℕ) := ∑ j : Fin 4, I^(l*j.val) * terms j.val

theorem D_table : A_D8 = !![1,1,1,1; 1,1,1,1; 1,1,2,1+I; 1,1,1-I,2] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A_D8,D_roots,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,sub_eq_add_neg]

theorem D_terms : terms 0 = 4 ∧ terms 1 = 1+I ∧ terms 2 = 1 ∧ terms 3 = 1-I := by
  simp only [terms,D_table,mono,Fin.prod_univ_four]
  change (1:ℂ)*1*2*2 = 4 ∧ (1:ℂ)*1*(1+I)*1 = 1+I ∧
    (1:ℂ)*1*1*1 = 1 ∧ (1:ℂ)*1*1*(1-I) = 1-I
  norm_num

theorem D_chars : chars 0 = 7 ∧ chars 1 = 1 ∧ chars 2 = 3 ∧ chars 3 = 5 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := D_terms
  have h₆ : I^6 = -1 := by rw [show (6:ℕ) = 2*3 by decide,pow_mul,I_sq]; norm_num
  have h₉ : I^9 = I := by rw [show (9:ℕ) = 4*2+1 by decide,pow_succ,pow_mul,I_pow_four]; ring
  have he (l : ℕ) : chars l =
      I^(l*0)*4 + I^(l*1)*(1+I) + I^(l*2)*1 + I^(l*3)*(1-I) := by
    rw [chars, Fin.sum_univ_four]
    change I^(l*0)*terms 0 + I^(l*1)*terms 1 + I^(l*2)*terms 2 + I^(l*3)*terms 3 = _
    rw [h₀,h₁,h₂,h₃]
  rw [he, he, he, he]
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · change I^0*4 + I^1*(1+I) + I^2*1 + I^3*(1-I) = 1
    rw [I_sq,I_pow_three]
    linear_combination 2 * I_sq
  · change I^0*4 + I^2*(1+I) + I^4*1 + I^6*(1-I) = 3
    rw [I_sq,I_pow_four,h₆]
    ring
  · change I^0*4 + I^3*(1+I) + I^6*1 + I^9*(1-I) = 5
    rw [I_pow_three,h₆,h₉]
    linear_combination -2 * I_sq

def E_roots : Matrix (Fin 2) (Fin 4) ℂ := !![1,0,1,1; 0,1,1,-1]
def A_ext := E_rootsᴴ * E_roots
def cross := A_ext.submatrix (Fin.castAdd 2 : Fin 2 → Fin 4) (Fin.natAdd 2 : Fin 2 → Fin 4)

theorem E_table : A_ext = !![1,0,1,1; 0,1,1,-1; 1,1,2,0; 1,-1,0,2] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A_ext,E_roots,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def]

theorem cross_values : cross.permanent = 0 ∧ cross.det = -2 := by
  have he : cross = !![1,1;1,-1] := by
    rw [cross,E_table]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he,per_two,Matrix.det_fin_two]
  norm_num

set_option maxHeartbeats 1200000 in
theorem ext_per : A_ext.permanent = 12 := by
  rw [E_table, ryser, sum_bit4]
  simp only [Fintype.sum_bool, parity, Fin.prod_univ_four, Fin.sum_univ_four, tuple4, bit,
    ite_true]
  norm_num

def A_obs := (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.of (fun _ _ => (1 : ℂ))
def absObs : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (‖A_obs i j‖ : ℂ)

theorem obs_psd : A_obs.PosSemidef := by
  apply scaled_projection (r := 3)
  · apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [A_obs, h, eq_comm]
  · rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, ← Complex.ofReal_inv, Complex.nonneg_iff]
    norm_num
  · norm_num
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A_obs,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]

set_option maxHeartbeats 800000 in
theorem obs_values : A_obs.permanent = 12 ∧ absObs.permanent = 16 := by
  have he (B : Matrix (Fin 3) (Fin 3) ℂ) :
      B.permanent = Cubic.evenTripleSum B + Cubic.oddTripleSum B := by
    rw [Cubic.even_eq,Cubic.oddTripleSum,Cubic.per_split]
  have ha : absObs = !![2,1,1;1,2,1;1,1,2] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [absObs,A_obs,Matrix.one_apply, show (3:ℂ)-1 = 2 by norm_num]
  rw [he,he absObs,(Cubic.expand3 A_obs).1,(Cubic.expand3 A_obs).2,
    (Cubic.expand3 absObs).1,(Cubic.expand3 absObs).2,ha]
  norm_num [A_obs,Matrix.one_apply]

theorem witnesses : SpecGate.exact_witnesses_and_tetrahedron := by
  obtain ⟨a,b,c⟩ := cosets
  obtain ⟨d,e,f,g⟩ := D_terms
  obtain ⟨h,i,j,k⟩ := D_chars
  obtain ⟨p,q⟩ := cross_values
  obtain ⟨v,w⟩ := obs_values
  have h₆ : 0 ≤ (6:ℂ)⁻¹ := by
    rw [show (6:ℂ) = ((6:ℝ):ℂ) by norm_num, ← Complex.ofReal_inv, Complex.nonneg_iff]
    norm_num
  refine ⟨⟨herm,tetra_square,scaled_projection herm h₆ (by norm_num) tetra_square,
    tetra_det,tetra_per,a,b,c,?_⟩,
    ⟨Matrix.posSemidef_conjTranspose_mul_self D_roots, by decide, by decide, by decide,
      d,e,f,g,h,i,j,k,?_,?_⟩,
    ⟨Matrix.posSemidef_conjTranspose_mul_self E_roots,p,q,ext_per,?_⟩,
    ⟨obs_psd,v,w,?_⟩⟩
  · let ω := (-1+root)/2
    let F := fun l : ℕ => cosetSum G_tetra 1 + ω^l * cosetSum G_tetra cycle +
      ω^(2*l) * cosetSum G_tetra cycle⁻¹
    change F 0 = 108 ∧ F 1 = 0 ∧ F 2 = 216
    unfold F
    rw [a,b,c]
    exact phases root root_sq
  · change (chars 1 + chars 3)/2 = 3
    rw [i,k]
    norm_num
  · change ((chars 1 + chars 3)/2).re < (chars 3).re
    rw [i,k]
    norm_num
  · change ‖cross.permanent‖ < ‖cross.det‖
    rw [p,q]
    norm_num
  · change A_obs.permanent.re < absObs.permanent.re
    rw [v,w]
    norm_num

end LiebGap2.Witness

end
