module

public import Heat.ObserveAngles
public import Heat.InfiniteGroup

/-! Preservation of the full infinite equilibrium law, with its root angle moving autonomously. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {K J : Finset (Sites d)}

open PL
open Charges (uniformTime watch)
open Spatial (restrictGas index backLink stream_inj index_inj back_inj)

theorem sweep_mp (ν : ProbabilityMeasure (Relative d)) (t : ℝ) :
    MeasurePreserving (sweep t) (clockLaw ν) (clockLaw ν) := by
  have h := plant_mp ν
  have k := h.comp ((MeasurePreserving.id (ν : Measure (Relative d))).prod (Charges.tick_mp t))
  have m : Measurable (sweep (d:=d) t) := by
    apply Measurable.subtype_mk
    have v (i : Sites d) : Measurable fun a : Heights (axes d) => a.1 i :=
      (measurable_pi_apply _).comp measurable_subtype_coe
    exact Measurable.of_eval fun i => (v i).add
      ((Charges.mod_meas.comp ((v 0).sub_const t)).sub (v 0))
  refine ⟨m,?_⟩
  have p : sweep t ∘ (plant (d:=d)) =
      plant ∘ (Prod.map id (fun r => tickMod (r-t))) := by
    funext z
    apply Subtype.ext
    ext i
    simp only [Function.comp_apply,sweep,plant_at,Prod.map,id]
    by_cases a : short (axes d) z.1.1
    · simp [plant,a,move];ring
    simp [plant,a,move]
  rw [← h.map_eq,Measure.map_map m h.measurable,p,k.map_eq,h.map_eq]

theorem path_meas (hd : dimensions d) (t u : ℝ) :
    Measurable (Function.uncurry (fun a : Heights (axes d) => mesh (axes d) a.1 t u)) :=
  section_meas (phase_env (axes d)) (fun x => x.1.2.spacing hd) t (u-t) measurable_snd

theorem act_mp (hd : dimensions d) (ht : 0 < T) (ν : ProbabilityMeasure (Relative d)) (t : ℝ) :
    MeasurePreserving (act t) (productLaw T (axes d) (clockLaw ν))
      (productLaw T (axes d) (clockLaw ν)) := by
  have := prob_eq (Sites d) (Edge d) ht
  exact (sweep_mp ν t).skew_product (μc:=eqLaw (Sites d) (Edge d) T)
    (μd:=eqLaw (Sites d) (Edge d) T) (path_meas hd 0 t)
    (ae_of_all _ fun a => ((a.2.spacing hd).mp ht 0 t).map_eq)

end PureHeat.Bulk
