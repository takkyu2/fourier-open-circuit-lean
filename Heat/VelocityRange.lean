module

public import Heat.DisplacementLag

/-! The physical stretch fluctuations have nonzero strength and bounded primitive. -/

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

theorem v_steady (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) :
    Steady (equilibrium T l) (velocity i) := by
  obtain ⟨_,u,k⟩ := smoothBound
  intro t v
  have e := cov_push (advance_mp hd ht l t) (vel_sq hd ht u k i 0).1.meas
    (vel_sq hd ht u k i (v-t)).1.meas
  simp only [velocity_via hd,add_zero,add_sub_cancel] at e
  exact e

theorem v_power (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) :
    Power (equilibrium T l) (velocity i) (vCorr T i 0) := by
  obtain ⟨_,u,k⟩ := smoothBound
  have p := velocity_power hd ht u k i
  refine ⟨p.meas,p.cont,p.lp,fun t => ?_⟩
  rw [← cov_self,v_steady hd ht,sub_self]
  exact le_rfl

theorem displ_ms (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) (t : ℝ) :
    ms (equilibrium T l) (disp i t) = T / (2*π) := by
  have g := ms_push (advance_mp hd ht l t) (disp_sq hd ht i 0).meas
  simp only [disp_via hd,add_zero,disp_at_zero hd ht] at g
  exact g

theorem variance_eq (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) (t : ℝ) :
    variance (equilibrium T l) (velocity i) t =
      ms (equilibrium T l) (fun x => disp i t x - disp i 0 x) :=
  integral_congr_ae ((box_safe ht l).mono fun x h => congrArg (· ^ 2) (area_vel hd i x h t))

theorem variance_upper (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) (t : ℝ) :
    variance (equilibrium T l) (velocity i) t ≤ 2*T/π := by
  rw [variance_eq hd ht]
  refine (ms_sub_bound (disp_sq hd ht i t).lp (disp_sq hd ht i 0).lp).trans_eq ?_
  rw [displ_ms hd ht,displ_ms hd ht]
  ring

theorem variance_lower (hd : dimensions d) (ht : 0 < T) (i : SitesOf l)
    (p : t ∈ Set.Icc (1/4:ℝ) (3/4)) :
    T/π ≤ variance (equilibrium T l) (velocity i) t := by
  have a : cos (2*π*t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le
    (by linarith [mul_le_mul_of_nonneg_left p.1 pi_pos.le])
    (by linarith [mul_le_mul_of_nonneg_left p.2 pi_pos.le])
  have e : cov (equilibrium T l) (disp i 0) (disp i t) ≤ 0 := by
    rw [displacement_lag hd ht]
    refine integral_nonpos fun y => integral_nonpos fun z => ?_
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by unfold radius; positivity) a) (by norm_num)
  rw [variance_eq hd ht,ms_sub (disp_sq hd ht i t).lp (disp_sq hd ht i 0).lp,
    displ_ms hd ht,displ_ms hd ht,cov_symm]
  apply le_sub_iff_add_le.mpr
  linarith [show T/(2*π) = T/π/2 by ring]

end PureHeat.Charges
