module

public import Heat.DriftLag

/-! No restriction to a converging subsequence when the mean square of the compensator converges. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

open Process

open Spatial (speedObs)

variable {c : Compensation d}

theorem strength_finite (h : Tendsto (strength c) (volumes d) (𝓝 B)) :
    FiniteStretch c := by
  refine ⟨B+1,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (show B < B+1 by linarith))] with l k
  rw [mul_comm]
  exact ((div_lt_iff₀ (vol_pos l)).mp k).le

theorem strength_error (hd : dimensions d) (ht : 0 < T) (c : Compensation d) (l : Size d)
    (t : ℝ) {ε : ℝ} (h : ∀ i : SitesOf l, |vCorr T i t - vLimit d T t| < ε) :
    |innerV T (drift (c l) 0) (drift (c l) t) - strength c l * vLimit d T t| ≤
      strength c l * ε := by
  rw [innerV,drift_lag hd ht,strength,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← sub_div,abs_div,abs_of_pos (vol_pos l),sum_mul,sum_mul,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (vol_pos l).le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h i).le (sq_nonneg _)

theorem strength_limit (hd : dimensions d) (ht : 0 < T) (t : ℝ)
    (h : Tendsto (strength c) (volumes d) (𝓝 B)) :
    Tendsto (fun l => innerV T (drift (c l) 0) (drift (c l) t)) (volumes d)
      (𝓝 (B*vLimit d T t)) := by
  have p : Tendsto (fun l => innerV T (drift (c l) 0) (drift (c l) t) -
      strength c l * vLimit d T t) (volumes d) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have b : B < |B|+1 := by linarith [le_abs_self B]
    have r : 0 < |B|+1 := by positivity
    have q : 0 < ε / (|B|+1) := by positivity
    filter_upwards [v_limit hd ht t _ q,h.eventually (gt_mem_nhds b)] with l k e
    rw [Real.dist_eq,sub_zero]
    refine (strength_error hd ht c l t k).trans_lt ?_
    exact (mul_lt_mul_of_pos_right e q).trans_eq (mul_div_cancel₀ _ r.ne')
  have k := p.add (h.mul_const (vLimit d T t))
  simpa only [sub_add_cancel,zero_add] using k

end PureHeat.Charges
