module

public import Heat.DifferentSites
public import Heat.HeatMoments

/-! Uniform second moments of compensated velocity sums. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem velocity_power (hd : dimensions d) (ht : 0 < T) (hl : 0 < L)
    (p : SmoothBound L) (i : SitesOf l) :
    Process.Power (equilibrium T l) (velocity i) (speedConst L * (2*T)) := by
  have m (t : ℝ) := (vel_sq hd ht hl p i t).1
  have k (x : Box l) : Continuous (fun t => velocity i t x) :=
    vel_cont hd x.1.1.2 i (state x)
  exact ⟨measurable_uncurry_of_continuous_of_measurable k (fun t => (m t).meas),
    k,fun t => (m t).lp,fun t => (vel_sq hd ht hl p i t).2⟩

theorem drift_square (hd : dimensions d) (ht : 0 < T) (c : SitesOf l → ℝ) (t : ℝ) :
    Square T (drift c t) := by
  obtain ⟨L,r,p⟩ := smoothBound
  have f (i : SitesOf l) := (vel_sq hd ht r p i t).1.scale (c i)
  exact ⟨Finset.measurable_fun_sum _ (fun i _ => (f i).meas),
    memLp_finsetSum univ (fun i _ => (f i).lp)⟩

theorem velocity_off (hd : dimensions d) (ht : 0 < T) (t u : ℝ) (h : i ≠ j) :
    cov (equilibrium T l) (velocity i t) (velocity j u) = 0 := by
  obtain ⟨L,r,p⟩ := smoothBound
  have k := lift_cov (F:=fun a => vel (geometry l) a.1 i t)
    (G:=fun a => vel (geometry l) a.1 j u) ht (vel_joint hd i t) (vel_joint hd j u)
    (vel_sq hd ht r p i t).1 (vel_sq hd ht r p j u).1
  simp only [fun a => vel_disjoint hd ht a t u h,integral_zero] at k
  exact k

theorem drift_bound (hd : dimensions d) (ht : 0 < T) (hl : 0 < L) (p : SmoothBound L)
    (c : SitesOf l → ℝ) (k : (∑ i, c i ^ 2) ≤ volumeOf l*B) (t : ℝ) :
    sqV T (drift c t) ≤ B * (speedConst L * (2*T)) := by
  have u (i : SitesOf l) := vel_sq hd ht hl p i t
  have q (i : SitesOf l) (_ : i ∈ univ) (j : SitesOf l) (_ : j ∈ univ) (e : i ≠ j) :
      cov (equilibrium T l) (fun x => c i * velocity i t x)
        (fun x => c j * velocity j t x) = 0 := by
    rw [cov_mul_left,cov_mul_right,velocity_off hd ht t t e,mul_zero,mul_zero]
  unfold drift
  rw [sqV,div_le_iff₀ (vol_pos l),ms_orthogonal univ
    (u:=fun i x => c i * velocity i t x) (fun i _ => (u i).1.lp.const_mul _) q]
  have r : 0 ≤ speedConst L * (2*T) := by unfold speedConst; positivity
  have z := mul_le_mul_of_nonneg_right k r
  rw [sum_mul,mul_comm (volumeOf l),mul_right_comm B] at z
  refine le_trans (sum_le_sum ?_) z
  intro i _
  rw [ms_const_mul]
  exact mul_le_mul_of_nonneg_left (u i).2 (sq_nonneg _)

end PureHeat.Charges
