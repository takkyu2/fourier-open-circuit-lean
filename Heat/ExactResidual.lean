module

public import Heat.SectionProjection
public import Heat.Balance

/-! Remove the conditional expectation. The residual vanishes almost everywhere. -/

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

theorem total_project {F : Z × Charges.Gas l → ℝ} (A : Z → Charges.Lift l)
    (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (p : MemLp F 2 (μ.prod (Charges.law T l)))
    (k : ∀ᵐ z ∂μ, Fixed (wiring (geometry l)) (phase d (A z).1) 0 T (fun x => F (z,x))) :
    ∃ G : Z × ℝ → ℝ, Measurable G ∧
      F =ᵐ[μ.prod (Charges.law T l)] (fun y => G (y.1,Circuit.energy y.2)) := by
  have := prob_eq (SitesOf l) (Charges.Wire l) ht
  obtain ⟨g,q,r,s⟩ := project energy_read p
  have u : Measurable (fun y : Z × Charges.Gas l => g (y.1,Circuit.energy y.2)) :=
    q.comp (measurable_fst.prodMk (energy_read.comp measurable_snd))
  have v := m.sub u
  refine ⟨g,q,assemble m u ?_⟩
  filter_upwards [k,fiber_lp v r,project_energy ht v r s] with z a b c
  refine box_fiber (a:=A z) hd ht (v.comp (measurable_const.prodMk measurable_id)) b ?_ c
  intro n
  filter_upwards [a n] with x h
  simp only [Function.comp_apply,conservation ((A z).2.spacing hd)] at h ⊢
  rw [h]

theorem static_project {F : Z × PhaseSpace (Sites d) d → ℝ} (A : Z → Heights (axes d))
    (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (p : MemLp F 2 (μ.prod (eqLaw (Sites d) (Links (Sites d) d) T)))
    (k : ∀ᵐ z ∂μ, Fixed (wiring (axes d)) (phase d (A z).1) 0 T (fun x => F (z,x))) :
    ∃ G : Z → ℝ, Measurable G ∧
      F =ᵐ[μ.prod (eqLaw (Sites d) (Links (Sites d) d) T)] (G ∘ Prod.fst) := by
  have := prob_eq (Sites d) (Links (Sites d) d) ht
  obtain ⟨g,q,r,s⟩ := project (measurable_const (a:=(0:ℝ))) p
  have u := q.comp ((measurable_id (α:=Z)).prodMk (measurable_const (a:=(0:ℝ))))
  have v := m.sub (u.comp measurable_fst)
  have j := project_fiber (measurable_const (a:=(0:ℝ))) r s
    (measurable_const (a:=(1:ℝ))) (ae_of_all _ fun _ => by norm_num)
  refine ⟨_,u,assemble m (u.comp measurable_fst) ?_⟩
  filter_upwards [k,fiber_lp v r,j] with z a b c
  refine lattice_fiber (a:=A z) hd ht (v.comp (measurable_const.prodMk measurable_id)) b ?_ ?_
  · intro n
    filter_upwards [a n] with x h
    exact congrArg (· - g (z,0)) h
  · simp only [mul_one] at c
    exact c

end PureHeat.Ergodic
