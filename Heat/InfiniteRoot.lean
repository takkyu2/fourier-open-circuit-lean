module

public import Heat.JointPaths

/-! Common-angle averages in an arbitrary marked infinite field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open PureHeat.Lattice Clock Circuit Classical
open Charges (uniformTime tickMod Edge)
variable {d : ℕ} {T : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  {F : Y × Bulk.Field d → ℝ}

def root (r : ℝ) (a : Heights (axes d)) : Heights (axes d) :=
  ⟨PL.move 0 r a.1,by
    intro j i
    simpa only [PL.move,Pi.add_apply,add_sub_add_right_eq_sub] using a.2 j i⟩

theorem root_meas :
    Measurable (Function.uncurry (root (d:=d))) := by
  apply Measurable.subtype_mk
  refine Measurable.of_eval fun i => ?_
  have v (j : Sites d) : Measurable (fun z : ℝ × Heights (axes d) => z.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)
  exact (v i).add (measurable_fst.sub (v 0))

theorem reset_sweep (r t : ℝ) (a : Heights (axes d)) :
    root r (Bulk.sweep t a) = root r a := by
  apply Subtype.ext
  ext i
  simp only [root,Bulk.sweep,PL.move,Pi.add_apply]
  ring

def meanRoot (g : Y × Heights (axes d) → ℝ) (z : Y × Heights (axes d)) :=
  ∫ r, g (z.1,root r z.2) ∂uniformTime

theorem meanRoot_meas {g : Y × Heights (axes d) → ℝ} (m : Measurable g) :
    Measurable (meanRoot g) := by
  have k : Measurable (fun z : ℝ × (Y × Heights (axes d)) => g (z.2.1,root z.1 z.2.2)) :=
    m.comp ((measurable_fst.comp measurable_snd).prodMk
      (root_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  exact (k.stronglyMeasurable.integral_prod_left' (μ:=uniformTime)).measurable

theorem center_height (a : Heights (axes d)) (i : Sites d) :
    (Bulk.sweep (a.1 0) a).1 i = a.1 i - a.1 0 := by
  simp [Bulk.sweep,PL.move,tickMod,sub_eq_add_neg]

end PureHeat.Ergodic
