module

public import Heat.MSE

/-! Conditional expectation in the observed variables and its kernel. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Classical
variable {Z Ω V : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace V]
  {μ : Measure Z} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {S : Ω → V} {F R : Z × Ω → ℝ}

abbrev observed (Z : Type) [MeasurableSpace Z] (S : Ω → V) : MeasurableSpace (Z × Ω) :=
  MeasurableSpace.comap (fun x => (x.1,S x.2)) inferInstance

/-- Exact factorization of the conditional projection. The residual is square-integrable
and has zero conditional expectation. -/
theorem project (q : Measurable S) (p : MemLp F 2 (μ.prod ν)) :
    ∃ g : Z × V → ℝ, Measurable g ∧
    let R := fun x : Z × Ω => F x - g (x.1,S x.2)
    MemLp R 2 (μ.prod ν) ∧
      condExp (observed Z S) (μ.prod ν) R =ᵐ[μ.prod ν] 0 := by
  let B (x : Z × Ω) := (x.1,S x.2)
  have h : observed Z S ≤ (inferInstance : MeasurableSpace (Z × Ω)) := (show Measurable B from
      measurable_fst.prodMk (q.comp measurable_snd)).comap_le
  let ρ := μ.prod ν
  let G := condExp (observed Z S) ρ F
  have u : StronglyMeasurable[(observed Z S)] G := stronglyMeasurable_condExp
  obtain ⟨g,v,e⟩ := u.exists_eq_measurable_comp (f:=B)
  have l : MemLp G 2 ρ := p.condExp (by norm_num)
  have r : MemLp (F-G) 2 ρ := p.sub l
  have w : condExp (observed Z S) ρ (F-G) =ᵐ[ρ] 0 := by
    have t := condExp_sub (p.integrable (by norm_num)) (l.integrable (by norm_num)) (observed Z S)
    rw [condExp_of_stronglyMeasurable h u (l.integrable (by norm_num))] at t
    exact t.trans (show (G-G) =ᵐ[ρ] 0 from by rw [sub_self])
  refine ⟨g,v.measurable,?_⟩
  change MemLp (F - g ∘ B) 2 ρ ∧ condExp (observed Z S) ρ (F - g ∘ B) =ᵐ[ρ] 0
  rw [← e]
  exact ⟨r,w⟩

end PureHeat.Ergodic
