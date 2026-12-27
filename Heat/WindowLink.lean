module

public import Heat.RawSamples

/-! The readings of a fixed window are exactly those of the selected sample as soon as it fits. -/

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

open Charges (Fits fits_large GasArray)
variable {P : Sites d → ℝ}

theorem observe_meas {X : Type} {c : Moves X d} (J : Finset (Sites d)) (f : Sites d → X) :
    Measurable (observe (c:=c) J f) := by
  apply Measurable.of_eval
  intro i
  simp only [observe,read]
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · exact (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst)
  · exact (measurable_pi_apply _).comp (measurable_snd.fst.fst)
  · exact (measurable_pi_apply _).comp (measurable_snd.fst.snd)
  exact Measurable.of_eval fun e => ((measurable_pi_apply _).comp
    (measurable_snd.snd.fst)).prodMk ((measurable_pi_apply _).comp (measurable_snd.snd.snd))

theorem draw_meas (J : Finset (Sites d)) :
    Measurable (fun z : (Sites d → ℝ) × Paint d => fun i : ↥J => draw z.1 z.2 i.1) := by
  apply Measurable.of_eval
  intro i
  unfold draw;fun_prop

theorem finite_draw (a : Lift l) (z : Paint d) (h : Fits J l) :
    observe J (reduce l) (inset l (a,z)) = fun i => draw (environment l a).1 z i.1 := by
  ext1 i
  have t : index (watch l 0) (reduce l i.1) = i.1 := by
    change reprSite l (reduce l i.1-0) = i.1
    rw [sub_zero,h _ i.2]
  simp only [observe,read,inset,Charges.reset,move,Pi.add_apply,draw,environment,relative,
    centered,Function.comp_apply,restrictGas]
  simp only [Function.comp_def,backLink,t]
  have w : reduce l 0 = 0 := by ext; simp [reduce]
  rw [w]
  congr 1
  ring

theorem infinite_draw {x : Relative d} (h : x.1 0 = 0 ∧ short (axes d) x.1) (z : Paint d) :
    observe J id (bundle (x,z)) = fun i => draw x.1 z i.1 := by
  ext1 i
  simp [observe,read,bundle,plant,h.2,move,h.1,draw]

end PureHeat.Bulk
