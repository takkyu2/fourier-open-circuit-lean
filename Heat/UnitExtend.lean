module

public import Heat.UnitDense

/-! Pass a uniform bound for continuous tests to arbitrary measurable tests. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Classical
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace Y] {μ ν : Measure Y} [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] {F G : Y → ℝ} {ε : ℝ}

theorem unit_extend (e : 0 < ε)
    (p : ∀ G : Y → ℝ, Continuous G → (∀ x, G x ∈ Set.Icc (0:ℝ) 1) →
      |(∫ x, G x ∂μ) - ∫ x, G x ∂ν| ≤ ε/2)
    (m : Measurable F) (u : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ ε := by
  obtain ⟨g,c,k,h⟩ := unit_near (μ+ν) m u (half_pos e)
  have a (ρ : Measure Y) [IsFiniteMeasure ρ] :
      Integrable (fun x => ‖F x-g x‖) ρ :=
    ((unit_int m u).sub (unit_int c.measurable k)).norm
  have b (ρ : Measure Y) [IsFiniteMeasure ρ] :
      |(∫ x, F x ∂ρ) - ∫ x, g x ∂ρ| ≤ ∫ x, ‖F x-g x‖ ∂ρ := by
    rw [← integral_sub (unit_int m u) (unit_int c.measurable k),← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  rw [integral_add_measure (a _) (a _)] at h
  have d := abs_sub_le (∫ x, F x ∂μ) (∫ x, g x ∂μ) (∫ x, F x ∂ν)
  have f := abs_sub_le (∫ x, g x ∂μ) (∫ x, g x ∂ν) (∫ x, F x ∂ν)
  rw [abs_sub_comm (∫ x, g x ∂ν)] at f
  linarith [b μ,b ν,p g c k]

end PureHeat.PL
