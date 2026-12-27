module

public import Heat.ProjectTotal

/-! Orthogonality of the residual against observed tests in almost every fiber. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Classical
variable {Z Ω V : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace V]
  {μ : Measure Z} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {S : Ω → V} {F R : Z × Ω → ℝ}

theorem project_fiber (q : Measurable S) (r : MemLp R 2 (μ.prod ν))
    (v : condExp (observed Z S)
      (μ.prod ν) R =ᵐ[μ.prod ν] 0)
    {f : V → ℝ} (m : Measurable f) (b : ∀ᵐ x ∂ν, ‖f (S x)‖ ≤ 1) :
    ∀ᵐ z ∂μ, (∫ x, R (z,x) * f (S x) ∂ν) = 0 := by
  let B (x : Z × Ω) := (x.1,S x.2)
  have h : observed Z S ≤ (inferInstance : MeasurableSpace (Z × Ω)) :=
    (show Measurable B from
      measurable_fst.prodMk (q.comp measurable_snd)).comap_le
  have a : Measurable[(observed Z S)] B := Measurable.of_comap_le le_rfl
  let g := fun x : Z × Ω => f (S x.2)
  have u : Measurable[(observed Z S)] g := m.comp (measurable_snd.comp a)
  have w := r.integrable (by norm_num)
  have i : Integrable (R * g) (μ.prod ν) :=
    w.mul_bdd (m.comp (q.comp measurable_snd)).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_snd.ae b)
  have k : condExp (observed Z S) (μ.prod ν) (R * g) =ᵐ[μ.prod ν] 0 := by
    refine (condExp_mul_of_aestronglyMeasurable_right u.aestronglyMeasurable i w).trans ?_
    filter_upwards [v] with x hx
    exact (congrArg (· * g x) hx).trans (zero_mul _)
  refine i.integral_prod_left.ae_eq_zero_of_forall_setIntegral_eq_zero ?_
  intro s hs _
  have es : MeasurableSet[(observed Z S)] (s ×ˢ Set.univ : Set (Z × Ω)) := by
    have e := (hs.prod MeasurableSet.univ).preimage a
    exact e
  have e := setIntegral_condExp h i es
  have o := integral_congr_ae (ae_restrict_of_ae (s:=s ×ˢ Set.univ) k)
  rw [e,setIntegral_prod _ i.integrableOn] at o
  simpa using o

end PureHeat.Ergodic
