module

public import Heat.OpenFields

/-! Space-time cross terms for the actual autonomous process. -/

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

theorem current_power (hd : dimensions d) (ht : 0 < T) (l : Size d) (h : Fin d → ℝ) :
    ∃ B, Power (equilibrium T l) (current l h) B := by
  obtain ⟨B,_,hb⟩ := g_bound
  have m (t : ℝ) := hot_sq hd ht h t l
  have k (x : Box l) : Continuous (fun t => current l h t x) := by
    obtain ⟨_,p⟩ := heat_power hd x.1.1.2 ht h
    exact p.cont (state x)
  refine ⟨B^2 * scale (SitesOf l) T h,
    measurable_uncurry_of_continuous_of_measurable k (fun t => (m t).meas),
    k,fun t => (m t).lp,fun t => ?_⟩
  exact (lift_sq (F:=fun a => heat (geometry l) a.1 h t) ht (hot_joint hd h t l)
    (heat_slice hd ht hb h t)).2

theorem drift_power (hd : dimensions d) (ht : 0 < T) (c : SitesOf l → ℝ) :
    ∃ B, Power (equilibrium T l) (drift c) B := by
  apply power_sum univ (f := fun i t x => c i * velocity i t x)
  obtain ⟨_,hl,p⟩ := smoothBound
  intro i _
  exact ⟨_,(velocity_power hd ht hl p i).scale _⟩

theorem drift_steady (hd : dimensions d) (ht : 0 < T) (c : SitesOf l → ℝ) :
    Steady (equilibrium T l) (drift c) := by
  intro t u
  have e := cov_push (advance_mp hd ht l t) (drift_square hd ht c 0).meas
    (drift_square hd ht c (u-t)).meas
  simp only [drift,velocity_via hd,add_zero,add_sub_cancel] at e
  exact e

theorem current_separate (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (c : SitesOf l → ℝ) :
    Separate (equilibrium T l) (current l h) (drift c) := by
  intro t u
  have n : Measurable (fun x : Sector l => moving (geometry l) x.1.1 c u x.2) :=
    Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (vel_joint hd i u))
  have e := lift_cov (F:=fun a => heat (geometry l) a.1 h t)
    (G:=fun a => moving (geometry l) a.1 c u) ht (hot_joint hd h t l) n
    (hot_sq hd ht h t l) (drift_square hd ht c u)
  simp only [fun a : Lift l => decouple hd a.2 ht h c t u,integral_zero] at e
  exact e

theorem current_via (hd : dimensions d) (ht : 0 < T) (l : Size d) (k h : Fin d → ℝ) (r t u : ℝ) :
    cov (equilibrium T l) (current l k (r+t)) (current l h (r+u)) =
      cov (equilibrium T l) (current l k t) (current l h u) := by
  have e := cov_push (advance_mp hd ht l r) (hot_sq hd ht k t l).meas (hot_sq hd ht h u l).meas
  simp only [hot_via hd] at e
  exact e

theorem current_steady (hd : dimensions d) (ht : 0 < T) (l : Size d) (h : Fin d → ℝ) :
    Steady (equilibrium T l) (current l h) := by
  intro t u
  have k := current_via hd ht l h h t 0 (u-t)
  rw [add_zero,add_sub_cancel] at k
  exact k

theorem time_average (hd : dimensions d) (ht : 0 < T) (l : Size d) (k h : Fin d → ℝ) (t u : ℝ) :
    cov (angle.prod (equilibrium T l)) (Process.shift (current l k) t)
      (Process.shift (current l h) u) = cov (equilibrium T l) (current l k t) (current l h u) := by
  have := eq_prob ht l
  obtain ⟨_,p⟩ := current_power hd ht l k
  obtain ⟨_,q⟩ := current_power hd ht l h
  have e := cov_disintegrate (f:=fun r => current l k (r+t))
    (g:=fun r => current l h (r+u)) (p.shifted.lp t) (q.shifted.lp u)
  simp only [current_via hd ht,integral_const,probReal_univ,one_smul] at e
  exact e

end PureHeat.Charges
