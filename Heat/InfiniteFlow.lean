module

public import Heat.NoWalls

/-! Infinite-system trajectories under the actual angle limit and arbitrary density changes. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {d : ℕ} {l : Size d} {ν : ProbabilityMeasure (Relative d)}

theorem bulk_heights [NeZero d] :
    ∃ ρ : Measure (Sites d → ℝ), IsProbabilityMeasure ρ ∧
      (∀ f : (Sites d → ℝ) → ℝ, Continuous f → Tendsto
        (fun l => ∫ x, f (centered (x.1 ∘ reduce l)) ∂angles l) (volumes d) (𝓝 (∫ x, f x ∂ρ))) ∧
      ∀ᵐ x ∂ρ, x 0 = 0 ∧ short (axes d) x := by
  obtain ⟨ν,p⟩ := environment_limit (d:=d)
  have a : MeasurableEmbedding (Subtype.val : Relative d → (Sites d → ℝ)) :=
    .subtype_coe (isCompact_iff_compactSpace.mpr
      (inferInstance : CompactSpace (Relative d))).measurableSet
  refine ⟨(ν : Measure (Relative d)).map Subtype.val,⟨?_⟩,?_,a.ae_map_iff.mpr (no_walls p)⟩
  · rw [Measure.map_apply a.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  intro f h
  rw [a.integral_map]
  have g : Continuous (f ∘ (Subtype.val : Relative d → (Sites d → ℝ))) := h.comp continuous_subtype_val
  refine (bounded_test p _ g).congr' (Eventually.of_forall fun l => ?_)
  exact integral_map (environment_cont l).measurable.aemeasurable g.aestronglyMeasurable

theorem shifted_short {x : Sites d → ℝ} (h : short (axes d) x) (t : ℝ) :
    short (axes d) (move 0 t x) := by
  intro j i
  change |gap i (axes d j i) (move 0 t x)| < _
  rw [gap_move]
  exact h j i

theorem bulk_flow (hd : dimensions d)
    {ρ : Measure (Sites d → ℝ)} [IsProbabilityMeasure ρ]
    (p : ∀ᵐ x ∂ρ, x 0 = 0 ∧ short (axes d) x)
    {T : Sites d → ℝ} (ht : ∀ i, 0 < T i)
    (W : ((Sites d → ℝ) × PhaseSpace (Sites d) d) → ENNReal) :
    ∀ᵐ z ∂(ρ.prod (sectionLaw (Links (Sites d) d) T)).withDensity W, safe z.2 ∧
      ∀ t, short (axes d) (move 0 t z.1) ∧ Complete (axes d) (move 0 t z.1) z.2 := by
  have := prob_section (Links (Sites d) d) ht
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p,
    Measure.quasiMeasurePreserving_snd.ae (ae_safe ht)] with z a c
  exact ⟨c,fun t => ⟨shifted_short a.2 t,complete hd (shifted_short a.2 t) c⟩⟩

end PureHeat.PL
