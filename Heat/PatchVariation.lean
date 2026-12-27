module

public import Heat.PatchShift
public import Heat.SmallShifts
public import Heat.UnitExtend
public import Heat.LocalWeight

/-! Finite windows of the centered periodic height field converge in total variation. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d} {ν : ProbabilityMeasure (Relative d)}
  {J : Finset (Sites d)}

theorem patch_shifts (p : Tendsto periodLaw (volumes d) (𝓝 ν)) (u : 0 ∉ J) (e : 0 < ε) :
    ∃ δ > 0, ∀ᶠ l in volumes d, SmallShifts (trace J) (periodLaw l) δ ε := by
  obtain ⟨r,h,a⟩ := charge_small p (show 0 < ε/(J.card+1:ℝ) by positivity)
  obtain ⟨δ,g,q⟩ := small_change h
  refine ⟨δ,g,?_⟩
  filter_upwards [a,Spatial.can_read (insert 0 J)] with l c k y b F m v
  refine (trace_all h q u k y b F m v).trans ?_
  have z : (0:ℝ) ≤ J.card := by positivity
  refine (mul_le_mul_of_nonneg_left c.le z).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem patch_tv (p : Tendsto periodLaw (volumes d) (𝓝 ν)) (u : 0 ∉ J) (e : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ F : Patch J → ℝ, Measurable F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |(∫ x, F (trace J x) ∂(periodLaw l : Measure (Relative d))) -
        ∫ x, F (trace J x) ∂(ν : Measure (Relative d))| ≤ ε := by
  filter_upwards [test_limit p (trace_cont J) (fun _ h => patch_shifts p u h) (half_pos e)]
    with l a F m k
  have t := (trace_cont J).measurable
  have b := unit_extend (μ:=(periodLaw l : Measure (Relative d)).map (trace J))
    (ν:=(ν : Measure (Relative d)).map (trace J)) e (fun G h z => by
      rw [integral_map t.aemeasurable h.aestronglyMeasurable,
        integral_map t.aemeasurable h.aestronglyMeasurable]
      exact a G h z) m k
  rw [integral_map t.aemeasurable m.aestronglyMeasurable,
    integral_map t.aemeasurable m.aestronglyMeasurable] at b
  exact b

end PureHeat.PL
