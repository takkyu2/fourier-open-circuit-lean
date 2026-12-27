module

public import Heat.PhysicalFlux
public import Heat.WeightMap

/-! Observables on the actual initial section, jointly measurable in the clock environment. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {t u R m U v ε : ℝ}

def enter (b : Moves X d) (x : Sample b) : Sample b :=
  (x.1,arrive b x.1.1 0 x.2)

theorem energy_enter (hd : dimensions d) (i : X) (t : ℝ) (x : Sample b) :
    energy b i t (enter b x) = heatAt b x.1.1 t i x.2 := by
  simp only [energy,enter,arriving hd x.1.2,heatAt]

theorem amount_enter (hd : dimensions d) (e : Links X d) (t : ℝ) (x : Sample b) :
    amountAt b e t (enter b x) = through b x.1.1 t e x.2 := by
  simp only [amountAt,enter,arriving hd x.1.2,through]

theorem phase_env (b : Moves X d) (e : Links X d) :
    Measurable fun x : Sample b => phase d x.1.1 e :=
  ((measurable_pi_apply e.1).comp (measurable_subtype_coe.comp measurable_fst)).add_const _

variable [Fintype X]

theorem mesh_env (hd : dimensions d) (b : Moves X d) (t u : ℝ) :
    Measurable fun x : Sample b => mesh b x.1.1 t u x.2 :=
  Env.section_meas (phase_env b) (fun x => x.1.2.spacing hd) t (u-t) measurable_snd

theorem enter_meas (hd : dimensions d) (b : Moves X d) : Measurable (enter b) :=
  measurable_fst.prodMk (mesh_env hd b _ _)

theorem dG_meas : Measurable dG := by
  exact G_cont.measurable.sub (Measurable.ite measurableSet_Ici measurable_const measurable_const)

theorem component_env (hd : dimensions d) (b : Moves X d) (p : Bool) (i : X) (t : ℝ) :
    Measurable fun x : Sample b => component b x.1.1 p i t (mesh b x.1.1 0 t x.2) := by
  have h := mesh_env hd b 0 t
  exact ((meas_port _ _).comp h).add (measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
    Env.train_meas (phase_env b) (fun x => x.1.2.spacing hd) h dG_meas t _))

theorem energy_meas (hd : dimensions d) (b : Moves X d) (i : X) (t : ℝ) :
    Measurable (energy b i t) := (component_env hd b false i t).add (component_env hd b true i t)

theorem amount_meas (hd : dimensions d) (b : Moves X d) (e : Links X d) (t : ℝ) :
    Measurable (amountAt b e t) := by
  let f := fun u (x : Sample b) => current (wiring b) (phase d x.1.1) e u (mesh b x.1.1 0 u x.2)
  have h : Measurable (Function.uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · exact fun z => current_cont (z.1.2.spacing hd) _ _ _
    · exact fun u => Env.train_meas (phase_env b) (fun x => x.1.2.spacing hd)
        (mesh_env hd b 0 u) g_cont.measurable _ _
  have r (S : Set ℝ) : Measurable fun x : Sample b => ∫ u in S, f u x :=
    (h.stronglyMeasurable.integral_prod_left (μ:=volume.restrict S)).measurable
  exact (r _).sub (r _)

end PureHeat.Lattice
