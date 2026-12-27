module

public import Heat.Primitive

/-! Compact integration of a differentiable family. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


variable {d : ℕ} {f g : ℝ → Space d → ℝ} {t : ℝ}
    {s : Set ℝ} {K : Set (Space d)}

theorem compact_derivative (hK : IsCompact K) (hs : IsCompact s) (ht : s ∈ 𝓝 t)
    (hf : ∀ r ∈ s, Continuous (f r)) (hg : ∀ r ∈ s, Continuous (g r))
    (hc : ContinuousOn (Function.uncurry g) (s ×ˢ K))
    (hd : ∀ r ∈ s, ∀ y, HasDerivAt (fun u => f u y) (g r y) r) :
    HasDerivAt (fun u => ∫ y in K, f u y) (∫ y in K, g t y) t := by
  obtain ⟨M,hM⟩ := (hs.prod hK).exists_bound_of_continuousOn hc
  have h : t ∈ s := mem_of_mem_nhds ht
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g)
    (bound:=fun _ => M) ht ?_ ((hf t h).continuousOn.integrableOn_compact hK)
    (hg t h).aestronglyMeasurable ?_ (integrable_const M) ?_).2
  · exact eventually_of_mem ht fun r hr => (hf r hr).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy r hr
    exact hM (r,y) ⟨hr,hy⟩
  · exact ae_of_all _ fun y r hr => hd r hr y

end PureHeat.Lattice
