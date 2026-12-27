module

public import Heat.Midpoint

/-! Partition functions for opposite perturbations of a strongly log-concave weight. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
variable {X : Type*} [Fintype X] {w v f : (X → ℝ) → ℝ} {B C s : ℝ}

def Z (w : (X → ℝ) → ℝ) := ∫ x, w x
def mean (w f : (X → ℝ) → ℝ) := (∫ x, w x*f x) / Z w

structure Law (w : (X → ℝ) → ℝ) : Prop extends Density w where
  base : 0 < w 0

theorem Law.pos (h : Law w) : 0 < Z w :=
  h.cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero h.compact h.nn h.base.ne'

theorem den_int (h : Density w) : Integrable w :=
  h.cont.integrable_of_hasCompactSupport h.compact

theorem den_mul (h : Density w) (k : Continuous f) : Integrable (fun x => w x*f x) :=
  (h.cont.mul k).integrable_of_hasCompactSupport (h.compact.mul_right (f':=f))

theorem integral_mean (h : Law w) (f : (X → ℝ) → ℝ) :
    (∫ x, w x*f x) = Z w * mean w f := by
  rw [mean,mul_div_cancel₀ _ h.pos.ne']

def bias (w f : (X → ℝ) → ℝ) (s : ℝ) (x : X → ℝ) := w x * exp (s*f x)

omit [Fintype X] in
theorem bias_den (h : Density w) (k : Continuous f) (s : ℝ) : Density (bias w f s) := by
  refine ⟨h.cont.mul (by fun_prop),fun x => mul_nonneg (h.nn _) (exp_pos _).le,
    h.compact.mul_right (f':=fun x => exp (s*f x)),?_⟩
  have e : {x | 0 < bias w f s x} = {x | 0 < w x} := by
    ext x
    simp only [Set.mem_ofPred,bias,mul_pos_iff_of_pos_right (exp_pos _)]
  exact e.symm ▸ h.shape

theorem tangent (h : Law w) (k : Continuous f) (s : ℝ) :
    Z w * exp (s*mean w f) ≤ Z (bias w f s) := by
  let t := s*mean w f
  have d := den_int h.toDensity
  have m := den_mul h.toDensity k
  have e : (∫ x, ((w x*f x)*s+w x*(1-t))*exp t) = Z w * exp (s*mean w f) := by
    rw [integral_mul_const,integral_add (m.mul_const _) (d.mul_const _),
      integral_mul_const,integral_mul_const,integral_mean h]
    change (Z w * mean w f * s + Z w * (1-t)) * exp t = _
    unfold t
    ring
  rw [← e]
  refine integral_mono (((m.mul_const _).add (d.mul_const _)).mul_const _)
    (den_int (bias_den h.toDensity k s)) fun x => ?_
  have p := mul_le_mul_of_nonneg_left (add_one_le_exp (s*f x-t))
    (mul_nonneg (h.nn x) (exp_pos t).le)
  rw [mul_assoc _ _ (exp _),← exp_add,show t+(s*f x-t)=s*f x by ring] at p
  unfold bias
  linarith

/-- Exponential comparison needed for shifts of a local probe. -/
def curvature (w f : (X → ℝ) → ℝ) (C : ℝ) :=
  ∀ x y s, w x*w y*exp (s*(f x-f y)) ≤ w (half x y)^2*exp (C*s^2)

theorem pressure (h : Law w) (k : Continuous f) (c : curvature w f C) (s : ℝ) :
    Z (bias w f s) * Z (bias w f (-s)) ≤ Z w^2 * exp (C*s^2) := by
  let r := C*s^2/2
  have e : Z (bias w (fun _ => (1:ℝ)) r) = Z w * exp r := by
    simp [Z,bias,integral_mul_const]
  have v : Z w^2 * exp (C*s^2) = Z (bias w (fun _ => (1:ℝ)) r)^2 := by
    rw [e,mul_pow, sq (exp _),← exp_add,show r+r = C*s^2 by unfold r;ring]
  rw [v]
  refine leindler X (bias_den h.toDensity k s) (bias_den h.toDensity k (-s))
    (bias_den h.toDensity continuous_const r) ?_
  intro x y
  unfold bias
  rw [mul_mul_mul_comm,← exp_add,show s*f x + -s*f y = s*(f x - f y) by ring,
    mul_one,mul_pow,sq (exp _),← exp_add,show r+r = C*s^2 by unfold r;ring]
  exact c x y s


structure Trim (w v : (X → ℝ) → ℝ) (B : ℝ) : Prop where
  dom : ∀ x, v x ≤ w x
  loss : Z w ≤ Z v * exp B

theorem Trim.limit (h : Law w) (r : Law v) (m : Trim w v B) (k : Continuous f)
    (c : curvature w f C) (s : ℝ) :
    s*(mean v f - mean w f) ≤ B + C*s^2 := by
  have p := (tangent r k s).trans (show Z (bias v f s) ≤ Z (bias w f s) from
    integral_mono (den_int (bias_den r.toDensity k s)) (den_int (bias_den h.toDensity k s))
      (fun x => mul_le_mul_of_nonneg_right (m.dom x) (exp_pos _).le))
  have q := tangent h k (-s)
  have x := h.pos
  have y := r.pos
  have z := (mul_le_mul p q (by positivity)
    (integral_nonneg (bias_den h.toDensity k s).nn)).trans (pressure h k c s)
  apply exp_le_exp.mp
  apply le_of_mul_le_mul_left _ (show 0 < Z v * Z w by positivity)
  calc
    _ = Z v * exp (s*mean v f) * (Z w * exp (-s*mean w f)) := by
      rw [mul_mul_mul_comm (Z v) (exp _),← exp_add,show s*mean v f + -s*mean w f =
        s*(mean v f - mean w f) by ring]
    _ ≤ _ := z
    _ ≤ (Z v * exp B) * Z w * exp (C*s^2) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m.loss x.le) (exp_pos _).le
    _ = _ := by rw [exp_add];ring

theorem Trim.compare (h : Law w) (r : Law v) (m : Trim w v B) (k : Continuous f)
    (c : curvature w f C) (s : ℝ) :
    s*|mean v f - mean w f| ≤ B + C*s^2 := by
  rcases abs_choice (mean v f - mean w f) with e|e
  · rw [e];exact m.limit h r k c s
  · rw [e,mul_neg,← neg_mul]
    simpa only [neg_sq] using m.limit h r k c (-s)

end PureHeat.PL
