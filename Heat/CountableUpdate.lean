module

public import Heat.SectionMeas

/-! Measurable parallel transfer even when the range of the schedule is uncountable. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Wiring
variable {Ω X E : Type*} [MeasurableSpace Ω] [Countable E] {A : Ω → E → ℝ}
  {w : Wiring X E} {Z : Ω → Config X E}

theorem write_meas {S : Ω → Set E} (k : ∀ e, MeasurableSet {z | e ∈ S z})
    {v : E → X} (p : ∀ z, (S z).InjOn v)
    {f : Ω → E → ℝ} {g : Ω → X → ℝ} (m : Measurable f) (q : Measurable g) :
    Measurable fun z => write v (S z) (f z) (g z) := by
  apply Measurable.of_eval; intro i B a
  have h : MeasurableSet {z | onPort v (S z) i} := by
    simp only [onPort,Set.ofPred_exists,Set.ofPred_and]
    exact MeasurableSet.iUnion fun e => (k e).inter (MeasurableSet.const _)
  have r : (fun z => write v (S z) (f z) (g z) i) ⁻¹' B =
      ({z | ¬onPort v (S z) i} ∩ {z | g z i ∈ B}) ∪
      ⋃ e, {z | e ∈ S z} ∩ {z | v e = i} ∩ {z | f z e ∈ B} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · intro u
      by_cases e : onPort v (S z) i
      · obtain ⟨e,b,rfl⟩ := e
        rw [write_used (p z) _ _ b] at u
        exact Or.inr ⟨e,⟨b,rfl⟩,u⟩
      exact Or.inl ⟨e,by rwa [write_off e] at u⟩
    rintro (⟨e,h⟩|⟨e,⟨b,rfl⟩,h⟩)
    · rwa [write_off e]
    · rwa [write_used (p z) _ _ b]
  rw [r]
  exact (h.compl.inter (((measurable_pi_apply i).comp q) a)).union
    (MeasurableSet.iUnion fun e => ((k e).inter (MeasurableSet.const _)).inter
      (((measurable_pi_apply e).comp m) a))

end PureHeat.Bulk
