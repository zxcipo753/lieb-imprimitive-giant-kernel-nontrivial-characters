module

public import LiebGap2.DominanceHierarchy
public import LiebGap2.FractionalCover

@[expose] public section

noncomputable section

namespace LiebGap2

open Equiv Finset
open scoped Classical Matrix

theorem per_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  have hu : (univ : Finset (Perm (Fin 2))) = {1,swap 0 1} := by decide
  rw [perm_eq_sum, hu, sum_pair (by decide : (1 : Perm (Fin 2)) ≠ swap 0 1)]
  simp [mono, Fin.prod_univ_two]

variable {I : Type} [Fintype I]

theorem mass_nonneg (x : I → ℂ) : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _

def projWord (x : I → ℂ) (t : I × I) := x t.1 * star (x t.2)

theorem proj_dot (x y : I → ℂ) :
    star (projWord x) ⬝ᵥ projWord y = ((‖star x ⬝ᵥ y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← norm_square, dotProduct, Fintype.sum_prod_type, dotProduct, star_sum, mul_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    simp only [Pi.star_apply, projWord, star_mul, star_star]
    ring

def frame (x y : I → ℂ) := (mass y : ℂ) • projWord x + (mass x : ℂ) • projWord y

theorem frame_dot (x y z w : I → ℂ) :
    star (frame x y) ⬝ᵥ frame z w =
      ((mass y * mass w * ‖star x ⬝ᵥ z‖ ^ 2 + mass x * mass z * ‖star y ⬝ᵥ w‖ ^ 2 +
        mass y * mass z * ‖star x ⬝ᵥ w‖ ^ 2 + mass x * mass w * ‖star y ⬝ᵥ z‖ ^ 2 : ℝ) : ℂ) := by
  have hs (a : ℝ) (v : I × I → ℂ) : star ((a : ℂ) • v) = (a : ℂ) • star v := by
    funext t
    simp
  unfold frame
  rw [star_add, hs, hs]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    proj_dot, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem pair_per (X : Matrix I (Fin 2) ℂ) :
    (Xᴴ * X).permanent.re =
      mass (fun i => X i 0) * mass (fun i => X i 1) +
        ‖star (fun i => X i 0) ⬝ᵥ (fun i => X i 1)‖ ^ 2 := by
  let x := fun i => X i 0
  let y := fun i => X i 1
  rw [per_two]
  change ((star x ⬝ᵥ x) * (star y ⬝ᵥ y) + (star x ⬝ᵥ y) * (star y ⬝ᵥ x)).re = _
  rw [← mass_cast, ← mass_cast, mul_comm (star x ⬝ᵥ y), Matrix.star_dotProduct y x,
    norm_square, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]

theorem frame_mass (x y : I → ℂ) :
    mass (frame x y) = 2 * (mass x * mass y) * (mass x * mass y + ‖star x ⬝ᵥ y‖ ^ 2) := by
  have he : ‖star y ⬝ᵥ x‖ = ‖star x ⬝ᵥ y‖ := by rw [Matrix.star_dotProduct y x, norm_star]
  rewrite [← Complex.ofReal_re (mass (frame x y)), mass_cast, frame_dot, Complex.ofReal_re,
    ← mass_cast, ← mass_cast, Complex.norm_of_nonneg (mass_nonneg x),
    Complex.norm_of_nonneg (mass_nonneg y), he]
  ring

theorem two_terms {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ^ 2 = a * b) (u v : ℝ) :
    2 * r * (u * v) ≤ a*u^2 + b*v^2 := by
  have h : (2*r*(u*v))^2 ≤ (a*u^2 + b*v^2)^2 := by
    nlinarith only [sq_nonneg (a*u^2-b*v^2),
      congrArg (fun t => 4*t*u^2*v^2) hr]
  exact le_of_sq_le_sq h (by positivity)

theorem pair_bound (d : ℕ) (X Y : Matrix (Fin d) (Fin 2) ℂ) :
    let C := Xᴴ * Y
    ‖C 0 0 * C 1 1‖ + ‖C 0 1 * C 1 0‖ ≤
      Real.sqrt ((Xᴴ * X).permanent.re * (Yᴴ * Y).permanent.re) := by
  let x := fun i => X i 0
  let y := fun i => X i 1
  let z := fun i => Y i 0
  let w := fun i => Y i 1
  let D := mass x * mass y * (mass z * mass w)
  let S := ‖star x ⬝ᵥ z‖ * ‖star y ⬝ᵥ w‖ + ‖star x ⬝ᵥ w‖ * ‖star y ⬝ᵥ z‖
  have hx := mass_nonneg x
  have hy := mass_nonneg y
  have hz := mass_nonneg z
  have hw := mass_nonneg w
  have hn : 0 ≤ D := by unfold D; positivity
  dsimp only
  rw [norm_mul, norm_mul, pair_per, pair_per]
  change S ≤ Real.sqrt ((mass x * mass y + ‖star x ⬝ᵥ y‖ ^ 2) *
    (mass z * mass w + ‖star z ⬝ᵥ w‖ ^ 2))
  have hs : 0 ≤ S := by unfold S; positivity
  rcases hn.eq_or_lt with h|h
  · have h₁ : (‖star x ⬝ᵥ z‖ * ‖star y ⬝ᵥ w‖)^2 ≤ D := by
      rw [mul_pow, show D = mass x * mass z * (mass y * mass w) by unfold D; ring]
      exact mul_le_mul (dot_cs x z) (dot_cs y w) (sq_nonneg _) (mul_nonneg hx hz)
    have h₂ : (‖star x ⬝ᵥ w‖ * ‖star y ⬝ᵥ z‖)^2 ≤ D := by
      rw [mul_pow, show D = mass x * mass w * (mass y * mass z) by unfold D; ring]
      exact mul_le_mul (dot_cs x w) (dot_cs y z) (sq_nonneg _) (mul_nonneg hx hw)
    have hsq : S^2 ≤ 0 := by
      unfold S
      linarith only [h₁, h₂, h, sq_nonneg (‖star x ⬝ᵥ z‖ * ‖star y ⬝ᵥ w‖ -
        ‖star x ⬝ᵥ w‖ * ‖star y ⬝ᵥ z‖)]
    have h0 : S = 0 := le_antisymm (le_of_sq_le_sq (by simpa using hsq) le_rfl) hs
    rw [h0]
    exact Real.sqrt_nonneg _
  have ht : 2 * Real.sqrt D * S ≤ ‖star (frame x y) ⬝ᵥ frame z w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [frame_dot, Complex.ofReal_re]
    unfold S
    rw [mul_add, add_assoc (_ + _)]
    exact add_le_add (two_terms (mul_nonneg hy hw) (mul_nonneg hx hz)
      (by rw [Real.sq_sqrt hn]; unfold D; ring) _ _)
      (two_terms (mul_nonneg hy hz) (mul_nonneg hx hw)
      (by rw [Real.sq_sqrt hn]; unfold D; ring) _ _)
  have hc := (pow_le_pow_left₀ (by positivity) ht 2).trans (dot_cs _ _)
  rw [frame_mass, frame_mass, mul_pow, mul_pow, Real.sq_sqrt hn] at hc
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ (show 0 < 4*D by positivity)
  unfold D at hc ⊢
  linarith only [hc]

theorem reciprocal_pair (d : ℕ) (X Y : Matrix (Fin d) (Fin 2) ℂ)
    (U V : Matrix (Fin d) (Fin d) ℂ) (hu : Uᴴ * V = 1) :
    ‖(Xᴴ * Y) 0 0 * (Xᴴ * Y) 1 1‖ + ‖(Xᴴ * Y) 0 1 * (Xᴴ * Y) 1 0‖ ≤
      Real.sqrt (((U*X)ᴴ * (U*X)).permanent.re * ((V*Y)ᴴ * (V*Y)).permanent.re) := by
  have he : (U*X)ᴴ * (V*Y) = Xᴴ * Y := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ V, hu, Matrix.one_mul]
  have h := pair_bound d (U*X) (V*Y)
  dsimp only at h
  rwa [he] at h

end LiebGap2

end

noncomputable section

namespace LiebGap2.Transfer

open Finset Equiv
open scoped Classical Matrix

variable {b : ℕ} {T : Subgroup (Perm (Fin b))}

def Base (T : Subgroup (Perm (Fin b))) (B : Finset (Fin b)) :=
  ∀ g h : T, (∀ i ∈ B, g.1 i = h.1 i) → g = h

theorem scaled {q : ℝ} (hq : 1 ≤ q) (W : Matrix (Fin b) (Fin b) ℝ) (x : Fin b → ℝ)
    (μ : Finset (Fin b) → ℝ) (hw : ∀ i j, 0 ≤ W i j) (hx : ∀ i, 0 < x i)
    (hμ : ∀ B, 0 ≤ μ B) (ht : ∑ B, μ B = 1) (hb : ∀ B, 0 < μ B → Base T B)
    (hm : ∀ i, (∑ B, if i ∈ B then μ B else 0) = 1 / q) :
    (∑ g : T, ∏ i, W i (g.1 i)) ≤ (∏ i, (∑ j, W i j ^ q * x j) / x i) ^ (1 / q) := by
  let a := fun i j => W i j ^ q * x j / x i
  have ha (i j : Fin b) : 0 ≤ a i j :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hw i j) q) (hx j).le) (hx i).le
  have h := Cover.estimate id μ (1/q) hμ ht hm (fun g : T => ⇑g.1) hb a ha
  have he (g : T) : (∏ i, a i (g.1 i)) ^ (1/q) = ∏ i, W i (g.1 i) := by
    have hw' : 0 ≤ ∏ i, W i (g.1 i) := prod_nonneg fun i _ => hw i (g.1 i)
    have hn := (prod_pos (s := univ) (f := x) fun i _ => hx i).ne'
    unfold a
    rw [prod_div_distrib, prod_mul_distrib, Equiv.prod_comp g.1 x, mul_div_cancel_right₀ _ hn,
      ← Cover.pow_prod _ (fun i => W i (g.1 i)) q (fun i => hw i _), one_div,
      Real.rpow_rpow_inv hw' (by linarith : q ≠ 0)]
  have hr (i : Fin b) : ∑ j, a i j = (∑ j, W i j ^ q * x j) / x i := (sum_div _ _ _).symm
  simpa only [he, hr] using h

theorem translates {q : ℝ} (hq : 1 ≤ q) (ht : ∀ i j, ∃ g : T, g.1 i = j)
    (B : Finset (Fin b)) (hb : Base T B) (hk : q * B.card = (b : ℝ)) :
    let μ := fun S => ∑ g : T, if B.image g.1 = S then (Fintype.card T : ℝ)⁻¹ else 0
    (∀ S, 0 ≤ μ S) ∧ (∑ S, μ S) = 1 ∧ (∀ S, 0 < μ S → Base T S) ∧
    ∀ i, (∑ S, if i ∈ S then μ S else 0) = 1 / q := by
  let c := (Fintype.card T : ℝ)⁻¹
  let U := fun g : T => B.image g.1
  let μ := fun S => ∑ g, if U g = S then c else 0
  have he (f : Finset (Fin b) → ℝ) : ∑ S, μ S * f S = ∑ g, c * f (U g) := by
    simp only [μ, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have hc : (Fintype.card T : ℝ) * c = 1 := mul_inv_cancel₀ (by positivity)
  refine ⟨fun _ => sum_nonneg fun _ _ => by split <;> positivity, ?_, ?_, ?_⟩
  · simpa [hc] using he (fun _ => 1)
  · intro S hs
    obtain ⟨g,rfl⟩ : ∃ g, U g = S := by
      by_contra! hn
      change 0 < μ S at hs
      simp [μ,hn] at hs
    intro g₁ g₂ h
    apply mul_right_cancel (b := g)
    apply hb
    exact fun i hi => h _ (mem_image_of_mem g.1 hi)
  · intro i
    have hp : 0 < (b : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    let z (j : Fin b) := ∑ g : T, if j ∈ U g then c else 0
    have hz (j : Fin b) : z j = z i := by
      obtain ⟨t,ht'⟩ := ht i j
      unfold z
      rw [← Equiv.sum_comp (Equiv.mulLeft t) (fun g => if j ∈ U g then c else 0)]
      apply sum_congr rfl
      intro g _
      have hm : j ∈ U (t*g) ↔ i ∈ U g := by
        simp only [U, mem_image, ← ht', Subgroup.coe_mul, Perm.mul_apply, t.1.injective.eq_iff]
      change (if j ∈ U (t*g) then c else 0) = _
      simp only [hm]
    have hs : ∑ j, z j = (B.card : ℝ) := by
      unfold z
      rw [sum_comm]
      have hj (g : T) : (∑ j, if j ∈ U g then c else 0) = c * B.card := by
        rw [← sum_filter, show univ.filter (fun j => j ∈ U g) = U g by ext j; simp,
          sum_const, nsmul_eq_mul, mul_comm]
        rw [show (U g).card = B.card from card_image_of_injective _ g.1.injective]
      simp only [hj, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, hc, one_mul]
    have hzi : (b : ℝ) * z i = B.card := by
      calc
        _ = ∑ _ : Fin b, z i := by simp
        _ = _ := (sum_congr rfl fun j _ => (hz j).symm).trans hs
    have h' := he (fun S => if i ∈ S then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h'
    refine h'.trans ?_
    change z i = 1/q
    apply mul_left_cancel₀ hp.ne'
    rw [hzi, ← hk, mul_assoc, mul_comm (B.card : ℝ), ← mul_assoc,
      mul_one_div_cancel (by linarith : q ≠ 0), one_mul]

theorem capacity : SpecGate.nonsplit_base_capacity_transfer := by
  refine ⟨?_,pair_bound,reciprocal_pair⟩
  intro b T q hq
  exact ⟨fun W x μ hw hx h => scaled hq W x μ hw hx h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun ht B hb hk => translates (T := T) hq ht B hb hk⟩

variable {I : Type} [Fintype I]

theorem factor {a : I → ℝ} {p A : ℝ} (hp : 0 < p) (ha : ∀ i, 0 ≤ a i) (hA : 0 ≤ A)
    (h : ∑ i, a i ^ p ≤ A ^ p) :
    (∀ i, a i = A * (a i / A)) ∧ ∑ i, (a i / A) ^ p ≤ 1 := by
  have hi (i : I) : a i ≤ A := by
    apply (Real.rpow_le_rpow_iff (ha i) hA hp).mp
    exact (single_le_sum (f := fun j => a j ^ p)
      (fun j _ => Real.rpow_nonneg (ha j) p) (mem_univ i)).trans h
  rcases hA.eq_or_lt with h0|h0
  · subst A
    exact ⟨fun i => by rw [zero_mul]; exact le_antisymm (hi i) (ha i), by simp [Real.zero_rpow hp.ne']⟩
  refine ⟨fun i => (mul_div_cancel₀ (a i) h0.ne').symm, ?_⟩
  have he (i : I) : (a i/A)^p = a i^p / A^p := Real.div_rpow (ha i) h0.le p
  simp only [he, ← sum_div]
  exact (div_le_one (Real.rpow_pos_of_pos h0 _)).mpr h

theorem split_sum {a b : I → ℝ} {p q A B : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 ≤ 1/p + 1/q) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ua : ∑ i, a i ^ p ≤ A ^ p) (ub : ∑ i, b i ^ q ≤ B ^ q) :
    (∑ i, a i * b i) ≤ A * B := by
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  obtain ⟨ea,sa⟩ := factor hp' ha hA ua
  obtain ⟨eb,sb⟩ := factor hq' hb hB ub
  let t := 1 / p
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hp').mpr hp)
  have hh (i : I) : (a i/A) * (b i/B) ≤ t * (a i/A) ^ p + (1-t) * (b i/B) ^ q := by
    have hx := div_nonneg (ha i) hA
    have hy := div_nonneg (hb i) hB
    have hl : b i / B ≤ 1 := by
      have h : (b i/B) ^ q ≤ (1 : ℝ) ^ q := by
        rw [Real.one_rpow]
        exact (single_le_sum (f := fun j => (b j/B) ^ q)
          (fun j _ => Real.rpow_nonneg (div_nonneg (hb j) hB) _) (mem_univ i)).trans sb
      exact (Real.rpow_le_rpow_iff hy zero_le_one hq').mp h
    refine le_trans ?_ (Real.geom_mean_le_arith_mean2_weighted ht hs
      (Real.rpow_nonneg hx p) (Real.rpow_nonneg hy q) (by ring))
    rw [← Real.rpow_mul hx, ← Real.rpow_mul hy,
      show p*t = 1 from mul_one_div_cancel hp'.ne', Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ hx
    apply Real.self_le_rpow_of_le_one hy hl
    rw [mul_comm]
    exact (le_div_iff₀ hq').mp (by unfold t; linarith)
  have hsum : (∑ i, a i/A * (b i/B)) ≤ 1 := by
    refine (sum_le_sum (s := univ) fun i _ => hh i).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left sa ht, mul_le_mul_of_nonneg_left sb hs]
  calc
    _ = A * B * ∑ i, a i/A * (b i/B) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      calc
        _ = (A * (a i/A)) * (B * (b i/B)) := congrArg₂ (· * ·) (ea i) (eb i)
        _ = _ := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hA hB) hsum

theorem split_support : SpecGate.split_support_holder := by
  intro b p q hp hq hpq W U V P Q hP hQ h hu hv
  have hU (i j) := (h i j).2.1
  have hV (i j) := (h i j).2.2.1
  let a := fun σ : Perm (Fin b) => ∏ i, U (σ i) i
  let c := fun σ : Perm (Fin b) => ∏ i, V (σ i) i
  have ha (σ) : 0 ≤ a σ := prod_nonneg fun _ _ => hU _ _
  have hc (σ) : 0 ≤ c σ := prod_nonneg fun _ _ => hV _ _
  refine le_trans ?_ (split_sum hp hq hpq ha hc hP hQ ?_ ?_)
  · unfold Matrix.permanent
    apply sum_le_sum
    intro σ _
    unfold a c
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => (h (σ i) i).1) fun i _ => (h (σ i) i).2.2.2
  · exact le_trans (le_of_eq (sum_congr rfl fun (σ : Perm (Fin b)) _ =>
      Cover.pow_prod univ (fun i => U (σ i) i) p (fun _ => hU _ _))) hu
  · exact le_trans (le_of_eq (sum_congr rfl fun (σ : Perm (Fin b)) _ =>
      Cover.pow_prod univ (fun i => V (σ i) i) q (fun _ => hV _ _))) hv

end LiebGap2.Transfer

end
