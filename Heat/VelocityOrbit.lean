module

public import Heat.StretchMoments
public import Heat.LocalFields

/-! Stretch flow is a derivative along a measure-preserving orbit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem against_stable (hd : dimensions d) (ht : 0 < T) {F : ℝ → Box l → ℝ}
    (k : Measurable (F 0)) (w : ∀ x t, F 0 (advance t x) = F t x)
    (q : Square T (Y l)) (p : Stable Y) (t : ℝ) :
    cov (equilibrium T l) (F t) (Y l) = cov (equilibrium T l) (F 0) (Y l) := by
  have r (x) : Y l (advance t x) = Y l x := congrFun (congrFun (p t) l) x
  have z := cov_push (advance_mp hd ht l t) k q.meas
  simp only [w,r] at z
  exact z

theorem area_vel (hd : dimensions d) (i : SitesOf l) (x : Box l) (p : safe x.2) (t : ℝ) :
    Process.area (velocity i) t x = disp i t x - disp i 0 x := by
  have k := area_move hd x.1.1.2 (fun j => if j = i then 1 else 0) t 0
    (state x) p
  simpa [Process.area,stretch,Process.shift,moving,ite_mul,velocity,disp] using k


theorem speed_fixed (hd : dimensions d) (ht : 0 < T) (i : SitesOf l)
    (q : Square T (Y l)) (p : Stable Y) (t : ℝ) :
    cov (equilibrium T l) (velocity i t) (Y l) = 0 := by
  have := eq_prob ht l
  obtain ⟨L,u,h⟩ := smoothBound
  have a := velocity_power hd ht u h i
  have v := against_stable hd ht (F:=velocity i) (vel_sq hd ht u h i 0).1.meas
    (fun x t => by rw [velocity_via hd,add_zero]) q p
  have e := against_stable hd ht (F:=disp i) (disp_sq hd ht i 0).meas
    (fun x t => by rw [disp_via hd,add_zero]) q p 1
  have z : cov (equilibrium T l) (Process.area (velocity i) 1) (Y l) = 0 := by
    have b : cov (equilibrium T l) (Process.area (velocity i) 1) (Y l) =
        cov (equilibrium T l) (fun x => disp i 1 x - disp i 0 x) (Y l) :=
      integral_congr_ae ((box_safe ht l).mono fun x hx =>
        congrArg (· * Y l x) (area_vel hd i x hx 1))
    rw [b,cov_sub_left (disp_sq hd ht i 1).lp (disp_sq hd ht i 0).lp q.lp,e,sub_self]
  rw [a.area_cov zero_le_one q.meas q.lp] at z
  rw [show (fun r => cov (equilibrium T l) (velocity i r) (Y l)) =
      (fun _ => cov (equilibrium T l) (velocity i 0) (Y l)) from funext v] at z
  rw [v]
  simpa using z

end PureHeat.Charges
