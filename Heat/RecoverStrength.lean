module

public import Heat.StretchSpectrum

/-! The equal-time norm already forces convergence of the compensator strength. -/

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

open Real

variable {c : Compensation d}

def cost0 (T : ℝ) (c : Compensation d) (l : Size d) :=
  innerV T (drift (c l) 0) (drift (c l) 0)

theorem cost0_floor (hd : dimensions d) (ht : 0 < T) (c : Compensation d) (l : Size d) :
    strength c l * (4*(T/π)) ≤ cost0 T c l := by
  rw [cost0,innerV,drift_lag hd ht,strength,div_mul_eq_mul_div,sum_mul]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (velocity_floor hd ht i) (sq_nonneg _))
    (vol_pos l).le

theorem recover (hd : dimensions d) (ht : 0 < T)
    (h : Tendsto (cost0 T c) (volumes d) (𝓝 B)) :
    Tendsto (strength c) (volumes d) (𝓝 (B/vLimit d T 0)) := by
  let M := (|B| + 1) / (4*(T/π))
  have m : 0 < M := by unfold M; positivity
  have e : ∀ᶠ l in volumes d, strength c l < M := by
    filter_upwards [h.eventually (gt_mem_nhds (by linarith [le_abs_self B] :
      B < |B| + 1))] with l k
    exact (lt_div_iff₀ (by positivity : 0 < 4*(T/π))).mpr ((cost0_floor hd ht c l).trans_lt k)
  have r : Tendsto (fun l => cost0 T c l - strength c l * vLimit d T 0)
      (volumes d) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε a
    have q : 0 < ε/M := by positivity
    filter_upwards [e,v_limit hd ht 0 _ q] with l b k
    rw [Real.dist_eq,sub_zero]
    refine (strength_error hd ht c l 0 k).trans_lt ?_
    exact (mul_lt_mul_of_pos_right b q).trans_eq (mul_div_cancel₀ _ m.ne')
  have a := (h.sub r).div_const (vLimit d T 0)
  simpa only [sub_sub_cancel,sub_zero,mul_div_cancel_right₀ _ (v_pos hd ht).ne'] using a

theorem drive_of_equal_time (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    (p : Tendsto (fun l => lag T h l (c l) 0) (volumes d) (𝓝 B)) :
    ∃ D ≥ 0, Tendsto (strength c) (volumes d) (𝓝 D) := by
  have k := (p.sub (volume_at hd ht h 0)).mul_const (T^2)
  have a : Tendsto (cost0 T c) (volumes d) (𝓝 ((B-bulkC T h 0)*T^2)) := by
    simp only [lag_decomp hd ht,add_sub_cancel_left,
      div_mul_cancel₀ _ (sq_pos_of_pos ht).ne'] at k
    exact k
  have r := recover hd ht a
  exact ⟨_,ge_of_tendsto r (Eventually.of_forall fun l => div_nonneg
    (sum_nonneg fun i _ => sq_nonneg _) (vol_pos l).le),r⟩

end PureHeat.Charges
