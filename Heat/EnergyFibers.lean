module

public import Heat.ProjectFiber
public import Heat.FiberInvariants

/-! Fiberwise quadratic integrability and a countable total-energy test family. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Classical
variable {Z Ω V : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace V]
  {μ : Measure Z} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {S : Ω → V} {F R : Z × Ω → ℝ}

open PureHeat.Lattice Clock Circuit
variable {d : ℕ} {l : Size d} {T : ℝ}

theorem fiber_lp (m : Measurable F) (p : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ z ∂μ, MemLp (fun x => F (z,x)) 2 ν := by
  filter_upwards [p.integrable_sq.prod_right_ae] with z h
  exact (memLp_two_iff_integrable_sq
    (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 h

omit [IsProbabilityMeasure μ] in
theorem assemble {f g : Z × Ω → ℝ} (p : Measurable f) (q : Measurable g)
    (h : ∀ᵐ z ∂μ, ∀ᵐ x ∂ν, (f (z,x)-g (z,x)) = 0) : f =ᵐ[μ.prod ν] g := by
  rw [EventuallyEq,Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun p q)]
  exact h.mono fun _ a => a.mono fun _ b => sub_eq_zero.mp b

theorem energy_read {I : Type} [Fintype I] {E : Type} : Measurable (Circuit.energy (X:=I) (E:=E)) := by
  unfold Circuit.energy
  fun_prop

theorem rational_vanish {F : Charges.Gas l → ℝ}
    (m : Weight T F)
    (h : ∀ q : ℚ, (∫ x, F x * Charges.wave |(q:ℝ)| (Circuit.energy x) ∂Charges.law T l) = 0) :
    Vanishes T F := by
  let A (s : ℝ) := read T F (common univ |s|)
  have c : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro s
    refine m.read_limit (Eventually.of_forall fun t => common_ray _ (abs_nonneg t)) ?_
    intro z
    simp only [common,cyl_const,Charges.wave]
    exact Continuous.tendsto (by fun_prop) _
  have e : A = fun _ => 0 := Rat.denseRange_cast.equalizer c continuous_const
    (funext fun q => by
      simp only [Function.comp_apply,A,read,common_energy]
      exact h q)
  intro s p
  have k := congrFun e s
  simp only [A,read,common_energy,abs_of_nonneg p] at k
  exact k

end PureHeat.Ergodic
