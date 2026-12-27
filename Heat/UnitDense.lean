module

public import Heat.CompactLaw

/-! Bounded continuous approximation, preserving both endpoints of the test range. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Classical
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace Y] {μ ν : Measure Y} [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] {F G : Y → ℝ} {ε : ℝ}

def projectUnit (z : ℝ) := min 1 (max 0 z)

theorem project_mem (z : ℝ) : projectUnit z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem project_dist {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    ‖x-projectUnit t‖ ≤ ‖x-t‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,projectUnit]
  rcases le_total t 0 with p|p
  · rw [max_eq_left p,min_eq_right zero_le_one,sub_zero,abs_of_nonneg h.1]
    exact (show x ≤ x-t by linarith).trans (le_abs_self _)
  rw [max_eq_right p]
  rcases le_total t 1 with q|q
  · rw [min_eq_right q]
  rw [min_eq_left q,abs_of_nonpos (sub_nonpos.mpr h.2)]
  exact le_trans (by linarith : -(x-1) ≤ -(x-t)) (neg_le_abs _)

omit [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] in
theorem unit_int (m : Measurable F) (u : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    Integrable F μ := Integrable.of_bound m.aestronglyMeasurable 1
  (ae_of_all _ fun x => (Real.norm_of_nonneg (u x).1).trans_le (u x).2)

theorem unit_near (μ : Measure Y) [IsFiniteMeasure μ]
    (m : Measurable F) (u : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (e : 0 < ε) :
    ∃ G : Y → ℝ, Continuous G ∧ (∀ x, G x ∈ Set.Icc (0:ℝ) 1) ∧ (∫ x, ‖F x-G x‖ ∂μ) ≤ ε := by
  have p : Integrable F μ := unit_int m u
  obtain ⟨g,h,k⟩ := p.exists_boundedContinuous_integral_sub_le e
  have c : Continuous (projectUnit ∘ g) := by unfold projectUnit;fun_prop
  refine ⟨_,c,fun _ => project_mem _,?_⟩
  exact (integral_mono (p.sub (unit_int c.measurable (fun _ => project_mem _))).norm
    (p.sub k).norm (fun x => project_dist (u x) (g x))).trans h

end PureHeat.PL
