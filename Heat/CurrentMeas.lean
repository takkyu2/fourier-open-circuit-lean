module

public import Heat.PhysicalCurrents

/-! Joint measurability of displacement and both fluxes in every angle variable. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

abbrev Sector (l : Size d) := Lift l × Actual l

def sectionAtSite (v : Sector l) : Sample (geometry l) := (v.1,v.2.1)

theorem sect_meas (l : Size d) : Measurable (sectionAtSite (l:=l)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem heat_section {I : Type*} [Fintype I] (hd : dimensions d)
    (b : Moves I d) (h : Fin d → ℝ) (t : ℝ) :
    Measurable (fun v : Sample b => Lattice.path b v.1.1 h t v.2) := by
  let f := fun (e : Links I d) (v : Sample b) =>
    Band.current (wiring b) (phase d v.1.1) e t (mesh b v.1.1 0 t v.2)
  have k (e) : Measurable (f e) :=
    PureHeat.Env.train_meas (phase_env b) (fun x => x.1.2.spacing hd)
      (mesh_env hd b 0 t) g_cont.measurable t e
  exact Finset.measurable_fun_sum univ (f:=fun e v => drive h e * f e v)
    (fun e _ => measurable_const.mul (k e))

theorem hot_joint (hd : dimensions d) (h : Fin d → ℝ) (t : ℝ) (l : Size d) :
    Measurable (fun x : Sector l => heat (geometry l) x.1.1 h t x.2) := by
  have m := (heat_section hd (geometry l) h t).comp (sect_meas l)
  unfold Function.comp sectionAtSite at m
  unfold heat
  exact m

theorem disp_joint (hd : dimensions d) (i : SitesOf l) (t : ℝ) :
    Measurable (fun x : Sector l => displ (geometry l) x.1.1 i t x.2) := by
  have k := (component_env hd (geometry l) true i t).comp (sect_meas l)
  unfold sectionAtSite Function.comp at k
  unfold displ oscillatorX spinX radius
  fun_prop

theorem vel_joint (hd : dimensions d) (i : SitesOf l) (t : ℝ) :
    Measurable (fun x : Sector l => vel (geometry l) x.1.1 i t x.2) := by
  have k := (component_env hd (geometry l) true i t).comp (sect_meas l)
  have r : Measurable (fun v : Sample (geometry l) =>
      Lattice.rate (geometry l) v.1.1 true i t (mesh (geometry l) v.1.1 0 t v.2)) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
      PureHeat.Env.train_meas (w:=wiring (geometry l)) (phase_env (geometry l)) (fun x => x.1.2.spacing hd)
        (mesh_env hd (geometry l) 0 t) g_cont.measurable t _)
  have m := r.comp (sect_meas l)
  unfold sectionAtSite Function.comp at k m
  unfold vel speed spinV radial omega
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (safe_set _ _))
    (by unfold radius; fun_prop) measurable_const

end PureHeat.Charges
