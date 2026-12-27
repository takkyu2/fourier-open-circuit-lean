module

public import Heat.QuarterTurn

/-! Mean square of physical displacement and the sign of its covariance. -/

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

def oscillatorE (a : Lift l) (i : SitesOf l) (t : ℝ) (x : Gas l) :=
  component (geometry l) a.1 true i t (mesh (geometry l) a.1 0 t x)

theorem oscillator_pos (hd : dimensions d) (a : Lift l) (i : SitesOf l) (t : ℝ)
    {x : Gas l} (hx : safe x) : 0 < oscillatorE a i t x :=
  component_pos hd a.2 (mesh_safe hd a.2 0 t hx) true i t

theorem circle_product (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) (t : ℝ) (a : Lift l) :
    cov (lawX (SitesOf l) d T) (displ (geometry l) a.1 i 0) (displ (geometry l) a.1 i t) =
    ∫ x, radius (oscillatorE a i 0 x) * radius (oscillatorE a i t x) *
      cos (2*π*t)/2 ∂law T l := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have k := (displ_L2 hd a.2 ht i 0).1.integrable_mul (displ_L2 hd a.2 ht i t).1
  unfold cov
  rw [integral_prod (fun z => displ (geometry l) a.1 i 0 z * displ (geometry l) a.1 i t z) k]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  let f := fun r => spinX (oscillatorE a i 0 x) r * spinX (oscillatorE a i t x) (r+t)
  have p := expect_push (stream_eval i) (g:=f) (by unfold f spinX;fun_prop)
  simp only [displ,oscillatorX,add_zero]
  exact p.trans (avg_phase _ _ _)

theorem displacement_lag (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) (t : ℝ) :
    cov (equilibrium T l) (disp i 0) (disp i t) =
      ∫ a, (∫ x, radius (oscillatorE a i 0 x) * radius (oscillatorE a i t x) *
        cos (2*π*t)/2 ∂law T l) ∂angles l := by
  have k := lift_cov (F:=fun a => displ (geometry l) a.1 i 0)
    (G:=fun a => displ (geometry l) a.1 i t) ht (disp_joint hd i 0) (disp_joint hd i t)
    (disp_sq hd ht i 0) (disp_sq hd ht i t)
  simp_rw [circle_product hd ht i t] at k
  exact k

theorem disp_at_zero (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) :
    ms (equilibrium T l) (disp i 0) = T/(2*π) := by
  have := prob_angles l
  rw [← cov_self,displacement_lag hd ht]
  suffices p : ∀ a : Lift l,
      (∫ x, radius (oscillatorE a i 0 x)*radius (oscillatorE a i 0 x) *
        cos (2*π*0)/2 ∂law T l) = T/(2*π) by
    simp only [p,integral_const,probReal_univ,one_smul]
  intro a
  have e : (∫ x, oscillatorE a i 0 x ∂law T l) = T :=
    Response.observed_mean hd a.2 ht 0 0 (true,i)
  conv_rhs => rw [← e,← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [ae_safe (X:=SitesOf l) (E:=Wire l) (T:=fun _ => T) (fun _ => ht)] with x hx
  rw [mul_zero,cos_zero,mul_one,← sq,radius,sq_sqrt (div_nonneg
    (oscillator_pos hd a i 0 hx).le pi_pos.le)]
  ring

end PureHeat.Charges
