module

public import Heat.SmoothedLaw
public import Heat.BlurEstimate

/-! Continuity under short translations upgrades the weak limit of finite marginals. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Classical
variable {I E : Type} [Fintype I] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {f : E → I → ℝ} {δ ε : ℝ} {μ : ProbabilityMeasure E}
  {F : (I → ℝ) → ℝ}

variable [CompactSpace E] {A : Type} {g : Filter A} [g.NeBot]
  {μs : A → ProbabilityMeasure E}

theorem shifts_pass (p : Tendsto μs g (𝓝 μ)) (c : Continuous f)
    (b : ∀ᶠ i in g, SmallShifts f (μs i) δ ε) : SmallShifts f μ δ ε := by
  intro y hy F m k
  have a : Continuous (fun x => F (f x)) := m.comp c
  have u : Continuous (fun x => F (f x-y)) := m.comp (c.sub continuous_const)
  exact le_of_tendsto ((bounded_test p _ a).sub (bounded_test p _ u)).abs
    (b.mono fun _ r => r _ hy _ m k)

theorem test_limit [g.IsCountablyGenerated] (p : Tendsto μs g (𝓝 μ)) (c : Continuous f)
    (b : ∀ η > 0, ∃ δ > 0, ∀ᶠ i in g, SmallShifts f (μs i) δ η) (e : 0 < ε) :
    ∀ᶠ i in g, ∀ F : (I → ℝ) → ℝ, Continuous F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |(∫ x, F (f x) ∂(μs i : Measure E)) - ∫ x, F (f x) ∂(μ : Measure E)| ≤ ε := by
  obtain ⟨δ,h,r⟩ := b (ε/3) (by positivity)
  have w := weight_pos I h
  have s := shifts_pass p c r
  filter_upwards [r,blur_uniform p c δ (show 0 < weight I δ * (ε/3) by positivity)] with i t a F m k
  apply le_of_mul_le_mul_left _ w
  rw [← abs_of_pos w,← abs_mul,abs_of_pos w,mul_sub]
  have u := blur_error t c m k
  have v := blur_error s c m k
  have z := a F m k
  exact abs_le.mpr ⟨by linarith [(abs_le.mp u).1,(abs_le.mp v).2,(abs_le.mp z).1],
    by linarith [(abs_le.mp u).2,(abs_le.mp v).1,(abs_le.mp z).2]⟩

end PureHeat.PL
