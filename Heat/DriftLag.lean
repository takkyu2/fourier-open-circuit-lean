module

public import Heat.SpinTest

/-! The full inhomogeneous stretch kernel uses just a site-diagonal lag. -/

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

theorem own_speed (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) (t : ℝ) :
    vCorr T i t = cov (actualLaw T l) (speedObs 0 0 l i) (speedObs 0 t l i) := by
  have e : PL.recenter l i 0 = i := by ext j; simp [PL.recenter,reduce]
  unfold speedObs
  rw [e]
  exact cov_push (state_mp l ht) (vel_joint hd i 0) (vel_joint hd i t)

theorem v_limit (hd : dimensions d) (ht : 0 < T) (t : ℝ) :
    ∀ ε > 0, ∀ᶠ l in volumes d, ∀ i : SitesOf l,
      |vCorr T i t - vLimit d T t| < ε := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  obtain ⟨c,k⟩ := (Spatial.regular_spin hd ht 0 0).limit (Spatial.regular_spin hd ht t 0) ht
  have q : Tendsto (fun l => vCorr T (0 : SitesOf l) t) (volumes d) (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε h
    filter_upwards [k _ h] with l r
    rw [Real.dist_eq,own_speed hd ht]
    exact r 0
  rw [vLimit,q.limUnder_eq]
  intro ε h
  filter_upwards [k _ h] with l r i
  rw [own_speed hd ht]
  exact r i

theorem drift_lag (hd : dimensions d) (ht : 0 < T) (c : SitesOf l → ℝ) (t : ℝ) :
    cov (equilibrium T l) (drift c 0) (drift c t) = ∑ i, c i ^ 2 * vCorr T i t := by
  obtain ⟨L,u,p⟩ := smoothBound
  have m (s : ℝ) (i : SitesOf l) := (vel_sq hd ht u p i s).1.lp
  have k (s : ℝ) (i : SitesOf l) (_ : i ∈ univ) := (m s i).const_mul (c i)
  unfold drift
  rw [cov_sum_left univ (k 0) (memLp_finsetSum univ (k t))]
  refine sum_congr rfl fun i _ => ?_
  rw [cov_sum_right univ (k 0 i (mem_univ i)) (k t),sum_eq_single i]
  · rw [cov_mul_left,cov_mul_right,vCorr]
    ring
  · intro j _ h
    rw [cov_mul_left,cov_mul_right,velocity_off hd ht 0 t h.symm,mul_zero,mul_zero]
  simp

end PureHeat.Charges
