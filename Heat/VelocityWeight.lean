module

public import Heat.ProjectionBound
public import Heat.OpenFields
public import Heat.VelocityBand

/-! A uniform small-width bound for stretch, even if the compensation strength has no limit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Process
variable {d : ℕ} {l : Size d} {s t T B C L : ℝ}
  {J : ℝ → Family d} {X Y : Family d}

open Real

theorem extension_orbit (hd : dimensions d) (ht : 0 < T) {c : Compensation d}
    (u : FiniteStretch c) : Current T (extension c) := by
  refine ⟨extension_bounded hd ht u 0,fun l => drift_power hd ht (c l),fun s t => ?_⟩
  funext l x
  simp only [extension,drift,shift,velocity_via hd]

theorem drift_lap (hd : dimensions d) (ht : 0 < T) (c : SitesOf l → ℝ) (hs : 0 < s) :
    Process.lap s (K (equilibrium T l) (drift c)) = ∑ i, c i ^ 2 * Process.lap s (vCorr T i) := by
  have := eq_prob ht l
  have g (i : SitesOf l) (_ : i ∈ univ) :
      Integrable (fun t => c i ^ 2 * (damp s t * vCorr T i t)) half := by
    have k := v_power hd ht i
    exact (regular_bounded hs k.K_meas k.K_bound).const_mul _
  simp only [Process.lap,K,drift_lag hd ht,mul_sum]
  simp_rw [show ∀ i t, damp s t * (c i ^ 2 * vCorr T i t) =
      c i ^ 2 * (damp s t * vCorr T i t) by intro i t; ring]
  rw [integral_finsetSum univ g]
  simp_rw [integral_const_mul]

theorem extension_no_weight (hd : dimensions d) (ht : 0 < T) {c : Compensation d}
    (u : FiniteStretch c) : NoWeight T (extension c) := by
  obtain ⟨M,v⟩ := u
  intro δ e
  have q : Tendsto (fun s : ℝ => s^2 * (M*(T/π))) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (a.pow 2).mul_const (M*(T/π))
  have near : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,r,h⟩ := (near.and (q.eventually (gt_mem_nhds e))).exists
  have a : 0 < s := r
  refine ⟨s,a,?_⟩
  filter_upwards [v] with l b
  unfold weight extension
  rw [drift_lap hd ht _ a,div_le_iff₀ (vol_pos l)]
  calc
    _ ≤ s * ∑ i, c l i ^ 2 * (s*(T/π)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (v_finite_upper hd ht a i) (sq_nonneg _)) a.le
    _ ≤ s * (volumeOf l*M * (s*(T/π))) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (by positivity)) a.le
    _ = s^2 * (M*(T/π)) * volumeOf l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt h) (vol_pos l).le

end PureHeat.Charges
