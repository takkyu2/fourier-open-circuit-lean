module

public import Heat.LocalMeasure
public import Heat.CylinderVariation

/-! Total variation for a full local window under the equilibrium law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open PureHeat.PL
open PureHeat.Spatial (Place dial mark dial_mp index index_inj backLink back_inj
  restrictGas stream_inj)
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {a : Lift l} {r : ℝ} {F G : Reading J → ℝ}

def observedSites (J : Finset (Sites d)) := J ∪
  (J ×ˢ (univ : Finset (Fin d))).image (fun p => axes d p.2 p.1)

theorem color_local (T : ℝ) (F : Reading J → ℝ) :
    LocalOn (observedSites J) (colorAvg T J F) := by
  intro x y p
  refine integral_congr_ae (ae_of_all _ fun z => congrArg F ?_)
  ext1 i
  rcases i with _ | (⟨v,j⟩ | (_ | (_ | _)))
  · rfl
  · have a : v.1 ∈ observedSites J := mem_union_left _ v.2
    have b : axes d j v.1 ∈ observedSites J :=
      mem_union_right _ (mem_image.mpr ⟨(v.1,j),mem_product.mpr ⟨v.2,mem_univ _⟩,rfl⟩)
    simp only [sampleView,gap,p a,p b]
  all_goals rfl

theorem color_mem (ht : 0 < T) (k : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) (x : Sites d → ℝ) :
    colorAvg T J F x ∈ Set.Icc (0:ℝ) 1 := by
  have := colors_prob ht d
  have p := norm_integral_le_of_norm_le_const (μ:=colors T d)
    (f:=fun z => F (sampleView J x z))
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (k _).1).trans_le (k _).2)
  exact ⟨integral_nonneg (fun z => (k _).1),(le_abs_self _).trans (by simpa [colorAvg] using p)⟩

theorem view_limit (ht : 0 < T) (J : Finset (Sites d))
    {ν : ProbabilityMeasure (Relative d)} (p : Tendsto periodLaw (volumes d) (𝓝 ν)) (e : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ F : Reading J → ℝ, Measurable F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
    |(∫ z, F z ∂localMeasure T J (periodLaw l)) - ∫ z, F z ∂localMeasure T J ν| ≤ ε := by
  filter_upwards [variation p (observedSites J) e] with l h F m k
  have := localMeasure_prob ht J (periodLaw l)
  have := localMeasure_prob ht J ν
  rw [integral_local ht _ m (unit_int m k),integral_local ht _ m (unit_int m k)]
  exact h _ (colors_meas ht m) (color_local _ _) (color_mem ht k)

end PureHeat.Charges
