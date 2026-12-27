module

public import Heat.VelocityRange

/-! Thermodynamic velocity power, including a strictly positive equal-time value. -/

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

theorem v_tendsto (hd : dimensions d) (ht : 0 < T) (t : ℝ) :
    Tendsto (fun l => vCorr T (0 : SitesOf l) t) (volumes d) (𝓝 (vLimit d T t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  filter_upwards [v_limit hd ht t ε h] with l p
  rw [Real.dist_eq]
  exact p 0

theorem velocity_floor (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) :
    4*(T/π) ≤ vCorr T i 0 := by
  have := eq_prob ht l
  have e := variance_lower hd ht i (show (1/2:ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) by constructor <;> norm_num)
  have h := e.trans ((v_power hd ht i).area_lp (by norm_num : (0:ℝ) ≤ 1/2)).2
  linarith

theorem v_pos (hd : dimensions d) (ht : 0 < T) : 0 < vLimit d T 0 :=
  lt_of_lt_of_le (by positivity : 0 < 4*(T/π)) (ge_of_tendsto (v_tendsto hd ht 0)
    (Eventually.of_forall fun _ => velocity_floor hd ht _))

theorem v_meas (hd : dimensions d) (ht : 0 < T) (l : Size d) :
    Measurable (vCorr T (0 : SitesOf l)) := by
  have := eq_prob ht l
  exact (v_power hd ht (0 : SitesOf l)).K_meas

theorem v_bound (hd : dimensions d) (ht : 0 < T) :
    ∃ D, ∀ l : Size d, ∀ t, |vCorr T (0 : SitesOf l) t| ≤ D := by
  obtain ⟨_,p,h⟩ := smoothBound
  exact ⟨_,fun l => (velocity_power hd ht p h (0 : SitesOf l)).K_bound⟩

theorem v_integrable (hd : dimensions d) (ht : 0 < T) (hs : 0 < s) :
    Process.regular s (vLimit d T) := by
  obtain ⟨M,p⟩ := v_bound hd ht
  exact regular_bounded hs (measurable_of_tendsto_metrizable'
    (f:=fun l => vCorr T (0 : SitesOf l)) (volumes d) (v_meas hd ht)
    (tendsto_pi_nhds.mpr (v_tendsto hd ht)))
    (fun t => le_of_tendsto (v_tendsto hd ht t).abs (Eventually.of_forall fun l => p l t))

end PureHeat.Charges
