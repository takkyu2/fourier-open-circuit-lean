module

public import Heat.CurrentMeas

/-! Conditional moment estimates and covariances for both types of flux. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

variable {F G : Lift l → Actual l → ℝ}

def liftState (F : Lift l → Actual l → ℝ) (x : Box l) := F x.1.1 (state x)

theorem lift_sq (ht : 0 < T) (m : Measurable (Function.uncurry F))
    (p : ∀ a, MemLp (F a) 2 (lawX (SitesOf l) d T) ∧ ms (lawX (SitesOf l) d T) (F a) ≤ B) :
    Square T (liftState F) ∧ ms (equilibrium T l) (liftState F) ≤ B := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have k := Process.ms_bundle (ν:=angles l) m (fun a => (p a).1) (fun a => (p a).2)
  have r := state_mp l ht
  refine ⟨⟨m.comp r.measurable,k.comp_measurePreserving r⟩,?_⟩
  change ms (equilibrium T l) (fun x => Function.uncurry F (localState x)) ≤ B
  rw [ms_push r m,actualLaw,Process.ms_disintegrate k]
  exact (integral_mono_of_nonneg (ae_of_all _ fun a => ms_pos _ _)
    (integrable_const B) (ae_of_all _ fun a => (p a).2)).trans_eq (by simp)


theorem unlift (ht : 0 < T) (m : Measurable (Function.uncurry F))
    (f : Square T (liftState F)) :
    MemLp (Function.uncurry F) 2 (actualLaw T l) := by
  have r := state_mp l ht
  rw [← r.map_eq,memLp_map_measure_iff m.aestronglyMeasurable r.measurable.aemeasurable]
  exact f.lp

theorem lift_cov (ht : 0 < T) (m : Measurable (Function.uncurry F))
    (n : Measurable (Function.uncurry G))
    (f : Square T (liftState F)) (g : Square T (liftState G)) :
    cov (equilibrium T l) (liftState F) (liftState G) =
      ∫ a, cov (lawX (SitesOf l) d T) (F a) (G a) ∂angles l := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have r := state_mp l ht
  change cov (equilibrium T l) (fun x => Function.uncurry F (localState x))
    (fun x => Function.uncurry G (localState x)) = _
  rw [cov_push r m n]
  exact Process.cov_disintegrate (unlift ht m f) (unlift ht n g)

theorem disp_sq (hd : dimensions d) (ht : 0 < T) (i : SitesOf l) (t : ℝ) :
    Square T (disp i t) :=
  (lift_sq (F:=fun a => displ (geometry l) a.1 i t) ht (disp_joint hd i t)
    (fun a => displ_L2 hd a.2 ht i t)).1

theorem vel_sq (hd : dimensions d) (ht : 0 < T) (hl : 0 < L) (p : SmoothBound L)
    (i : SitesOf l) (t : ℝ) :
    Square T (velocity i t) ∧ ms (equilibrium T l) (velocity i t) ≤ speedConst L * (2*T) := by
  refine lift_sq (F:=fun a => vel (geometry l) a.1 i t) ht (vel_joint hd i t) (fun a => ?_)
  apply from_budget hd a.2 ht (vel_meas hd a.2 i t) (i:=i) (t:=t)
  intro y hy
  rw [vel,ite_eq_left hy]
  exact speed_bound hd a.2 (mesh_safe hd a.2 0 t hy) hl p i (y.2 i) t

end PureHeat.Charges
