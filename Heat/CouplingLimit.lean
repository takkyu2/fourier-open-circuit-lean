module

public import Heat.Equilibrium

/-! Strong continuity for measurable observables on close, equally distributed samples. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Circuit Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {F : Y → ℝ} {R : ℕ → Ω → Y} {Z : Ω → Y}

/-- Approximation in the fixed marginal controls both ends of the coupling. -/
theorem coupling (m : Measurable F) (i : Integrable F ν) (z : MeasurePreserving Z μ ν)
    (r : ∀ n, MeasurePreserving (R n) μ ν)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 (Z x))) :
    Tendsto (fun n => ∫ x, ‖F (R n x) - F (Z x)‖ ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun _ l => Eventually.of_forall fun _ => l.trans_le (integral_nonneg fun _ => norm_nonneg _)
  intro ε he
  obtain ⟨g,p,k⟩ := i.exists_boundedContinuous_integral_sub_le (show 0 < ε/3 by linarith)
  have mg := g.continuous.measurable
  have t : Tendsto (fun n => ∫ x, ‖g (R n x)-g (Z x)‖ ∂μ) atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖+‖g‖)
      (fun n => (((mg.comp (r n).measurable).sub (mg.comp z.measurable)).norm.aestronglyMeasurable))
      (integrable_const _) ?_ ?_
    · intro n
      exact ae_of_all _ fun x => by
        rw [norm_norm]
        exact (norm_sub_le ..).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
    · filter_upwards [h] with x hx
      simpa using (((g.continuous.tendsto _).comp hx).sub
        (tendsto_const_nhds (x:=g (Z x)))).norm
  rw [integral_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (show 0 < ε/3 by linarith))] with n hn
  have a := ((r n).integrable_comp m.aestronglyMeasurable).mpr i
  have b := (z.integrable_comp m.aestronglyMeasurable).mpr i
  have c := ((r n).integrable_comp mg.aestronglyMeasurable).mpr k
  have d := (z.integrable_comp mg.aestronglyMeasurable).mpr k
  refine lt_of_le_of_lt (integral_mono (a.sub b).norm
    (((a.sub c).norm.add (c.sub d).norm).add (b.sub d).norm) ?_) ?_
  · intro x
    dsimp [Function.comp]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (g (Z x)) _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (g (R n x)) _) (norm_sub_rev ..).le)
  rw [integral_add' ((a.sub c).norm.add (c.sub d).norm) (b.sub d).norm,
    integral_add' (a.sub c).norm (c.sub d).norm]
  have u := (expect_push (r n) (m.sub mg).norm).trans_le p
  have v := (expect_push z (m.sub mg).norm).trans_le p
  simp only [Function.comp_apply,Pi.sub_apply] at u v ⊢
  linarith

end PureHeat.Ergodic
