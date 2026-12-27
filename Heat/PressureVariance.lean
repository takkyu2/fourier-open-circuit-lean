module

public import Heat.RootStationary

/-! A second-moment inequality from the two exponential tilts of the finite height law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
variable {X : Type*} [Fintype X] {w f : (X → ℝ) → ℝ} {B C s : ℝ}

theorem mgf (h : Law w) (k : Continuous f) (c : curvature w f C)
    (m : mean w f = 0) (s : ℝ) : Z (bias w f s) ≤ Z w * exp (C*s^2) := by
  have e := tangent h k (-s)
  rw [m,mul_zero,exp_zero,mul_one] at e
  apply (mul_le_mul_iff_left₀ h.pos).mp
  have a := h.pos
  have b := (tangent h k s).trans' (by positivity : (0:ℝ) ≤ Z w * exp (s*mean w f))
  have z := mul_le_mul_of_nonneg_left e b
  exact (z.trans (pressure h k c s)).trans_eq (by ring)

theorem two_sides (x : ℝ) : x^2 ≤ 4*(exp x + exp (-x)) := by
  have p (y : ℝ) (h : 0 ≤ y) : y^2 ≤ 4*exp y := by
    have z : y ≤ 2*exp (y/2) := by linarith [add_one_le_exp (y/2)]
    have q := pow_le_pow_left₀ h z 2
    rw [mul_pow,sq (exp _),← exp_add,add_halves] at q
    norm_num at q
    exact q
  rcases le_total 0 x with v|v
  · linarith [p x v,exp_pos (-x)]
  · linarith [p (-x) (neg_nonneg.mpr v),exp_pos x]

theorem mgf_ms (h : Law w) (k : Continuous f) (c : curvature w f C)
    (m : mean w f = 0) (s : ℝ) :
    s^2 * mean w (fun x => f x ^ 2) ≤ 8 * exp (C*s^2) := by
  let g := fun x => f x^2
  have a : s^2 * (∫ x, w x*g x) ≤ 4*(Z (bias w f s) + Z (bias w f (-s))) := by
    have u := den_int (bias_den h.toDensity k s)
    have v := den_int (bias_den h.toDensity k (-s))
    rw [Z,Z,← integral_add u v,← integral_const_mul,← integral_const_mul]
    refine integral_mono ((den_mul h.toDensity (k.pow 2)).const_mul _) ((u.add v).const_mul _)
      (fun x => ?_)
    unfold bias g
    have z := mul_le_mul_of_nonneg_left (two_sides (s*f x)) (h.nn x)
    rw [neg_mul]
    nlinarith only [z]
  rw [integral_mean h g] at a
  have b := mgf h k c m (-s)
  rw [neg_sq] at b
  apply (mul_le_mul_iff_right₀ h.pos).mp
  change Z w * (s^2 * mean w g) ≤ _
  nlinarith only [a,b,mgf h k c m s]


theorem block_ms (h : Law w) (k : Continuous f) (n : 0 < s) (c : curvature w f (s*B))
    (m : mean w f = 0) :
    mean w (fun x => f x ^ 2) ≤ s*(8*exp B) := by
  have z := mgf_ms h k c m (√s)⁻¹
  rw [inv_pow,sq_sqrt n.le,show s*B*s⁻¹ = B by field_simp,← div_eq_inv_mul,
    div_le_iff₀ n,mul_comm _ s] at z
  exact z

open PureHeat.Lattice

theorem sub_sum_cost {I : Type*} {F G : I → ℝ} (J : Finset I) {D : ℝ} (s : ℝ)
    (hd : 0 ≤ D) (hb : 0 ≤ B)
    (p : ∑ i ∈ J, (F i-G i)^2 ≤ B*D) :
    s*((∑ i ∈ J, F i)-(∑ i ∈ J, G i)) ≤ D+J.card*B*s^2 := by
  rw [← sum_sub_distrib]
  have r : (∑ i ∈ J, (F i-G i))^2 ≤ (J.card:ℝ) * ∑ i ∈ J, (F i-G i)^2 :=
    sq_sum_le_card_mul_sum_sq
  have m := r.trans (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _))
  have k := mul_le_mul_of_nonneg_left m (sq_nonneg s)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine k.trans ?_
  nlinarith [sq_nonneg (D-J.card*B*s^2),show 0 ≤ D * (J.card:ℝ) * B * s^2 by positivity]

end PureHeat.PL
