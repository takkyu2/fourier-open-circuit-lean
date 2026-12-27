module

public import Heat.BulkModel
public import Heat.WindowSample
public import Heat.SampleBox

/-! Draw the root angle and a countable gas independently of the relative height field. -/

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

def plant (z : Relative d × ℝ) : Heights (axes d) :=
  ⟨if short (axes d) z.1.1 then move 0 z.2 z.1.1 else fun _ => z.2,by
    split
    · intro j i
      simpa only [move,Pi.add_apply,add_sub_add_right_eq_sub] using ‹short (axes d) z.1.1› j i
    simp [short]⟩

theorem short_meas (d : ℕ) : MeasurableSet {x : Sites d → ℝ | short (axes d) x} := by
  simp only [short,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    measurableSet_lt (by fun_prop) measurable_const

@[fun_prop] theorem plant_meas : Measurable (plant (d:=d)) := by
  have a : Measurable (fun z : Relative d × ℝ => z.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have b (i : Sites d) := (measurable_pi_apply i).comp a
  have k : Measurable (fun z : Relative d × ℝ => move 0 z.2 z.1.1) :=
    Measurable.of_eval fun i => (b i).add (measurable_snd.sub (b 0))
  have r : Measurable (fun z : Relative d × ℝ => fun _ : Sites d => z.2) :=
    Measurable.of_eval fun _ => measurable_snd
  apply Measurable.subtype_mk
  exact Measurable.ite (a (short_meas d)) k r

def clockLaw (ν : ProbabilityMeasure (Relative d)) :=
  ((ν : Measure (Relative d)).prod uniformTime).map plant

theorem plant_mp (ν : ProbabilityMeasure (Relative d)) :
    MeasurePreserving plant ((ν : Measure (Relative d)).prod uniformTime) (clockLaw ν) :=
  ⟨plant_meas,rfl⟩

instance (ν : ProbabilityMeasure (Relative d)) : IsProbabilityMeasure (clockLaw ν) :=
  ⟨by rw [clockLaw,Measure.map_apply plant_meas MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem plant_at (z : Relative d × ℝ) : (plant z).1 0 = z.2 := by
  unfold plant; split <;> simp

theorem plant_val {x : Relative d} (h : short (axes d) x.1) (r : ℝ) :
    (plant (x,r)).1 = move 0 r x.1 := by simp [plant,h]

end PureHeat.Bulk
