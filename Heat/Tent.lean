module

public import Heat.Factor

/-! Compact triangular height windows and their translates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
variable {X : Type*} {w : (X → ℝ) → ℝ} {k : ℝ}

def tent (k z : ℝ) := max 0 (1 - k*|z|)

theorem tent_nn (k z : ℝ) : 0 ≤ tent k z := le_max_left ..
theorem tent_le (hk : 0 ≤ k) (z : ℝ) : tent k z ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (mul_nonneg hk (abs_nonneg _)))

theorem tent_pos (k z : ℝ) : 0 < tent k z ↔ k*|z| < 1 := by
  simp [tent,sub_pos]

theorem tent_range {z : ℝ} (p : 0 < tent 512 z) : |z| < 1/512 := by
  linarith [(tent_pos 512 z).mp p]

theorem tent_convex (hk : 0 ≤ k) {x y : ℝ} (hx : 0 < tent k x) (hy : 0 < tent k y)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (e : r+s = 1) :
    r * tent k x + s * tent k y ≤ tent k (r*x + s*y) := by
  have p := mul_le_mul_of_nonneg_left (abs_add_le (r*x) (s*y)) hk
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] at p
  rw [tent_pos] at hx hy
  rw [tent,tent,tent,max_eq_right (sub_nonneg.mpr hx.le),max_eq_right (sub_nonneg.mpr hy.le)]
  exact le_trans (by linarith : _ ≤ 1 - k * |r*x + s*y|) (le_max_right ..)

theorem tent_mid (hk : 0 ≤ k) (x y : ℝ) :
    tent k x * tent k y ≤ tent k ((x+y)/2)^2 := by
  rcases (tent_nn k x).eq_or_lt with h|h
  · rw [← h,zero_mul];exact sq_nonneg _
  rcases (tent_nn k y).eq_or_lt with p|p
  · rw [← p,mul_zero];exact sq_nonneg _
  have s := tent_convex hk h p (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show 1/2*x+1/2*y=(x+y)/2 by ring] at s
  have l := pow_le_pow_left₀ (by linarith) s 2
  nlinarith [sq_nonneg (tent k x - tent k y)]

theorem tent_shape (hk : 0 ≤ k) (i : X) (t : ℝ) :
    Convex ℝ {x : X → ℝ | 0 < tent k (x i - t)} := by
  intro x hx y hy r s hr hs e
  change 0 < tent k (x i - t) at hx
  change 0 < tent k (y i - t) at hy
  change 0 < tent k (r*x i + s*y i - t)
  rw [show r*x i + s*y i - t = r*(x i-t) + s*(y i-t) by linarith [congrArg (· * t) e]]
  refine lt_of_lt_of_le ?_ (tent_convex hk hx hy hr hs e)
  rcases hr.eq_or_lt with u|u
  · rw [← u,zero_mul,zero_add];exact mul_pos (by linarith) hy
  · exact add_pos_of_pos_of_nonneg (mul_pos u hx) (mul_nonneg hs hy.le)

theorem tent_factor (hk : 0 ≤ k) (i : X) : Factor (fun x => tent k (x i)) := by
  refine ⟨by unfold tent;fun_prop,fun _ => tent_nn ..,fun _ => tent_le hk _,
    by simp [tent],fun x => by simp [tent],?_,?_⟩
  · simpa only [sub_zero] using tent_shape hk i 0
  · intro x y
    simpa only [half,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul] using
      tent_mid hk (x i) (y i)

def shift (w : (X → ℝ) → ℝ) (i : X) (t : ℝ) (x : X → ℝ) :=
  w x * tent 512 (x i - t)

theorem shift_den (h : Law w) (i : X) (t : ℝ) : Density (shift w i t) := by
  have c : HasCompactSupport (shift w i t) := by
    change HasCompactSupport (w * (fun x => tent 512 (x i - t)))
    exact h.compact.mul_right
  constructor
  · unfold shift
    exact h.cont.mul (by unfold tent;fun_prop)
  · exact fun x => mul_nonneg (h.nn x) (tent_nn 512 (x i - t))
  · exact c
  have e : {x | 0 < shift w i t x} = {x | 0 < w x} ∩ {x | 0 < tent 512 (x i - t)} := by
    ext x
    simp only [shift,Set.mem_ofPred,Set.mem_inter_iff,mul_pos_iff,not_lt.mpr (h.nn x),
      false_and,or_false]
  rw [e];exact h.shape.inter (tent_shape (by norm_num) i t)

end PureHeat.PL
