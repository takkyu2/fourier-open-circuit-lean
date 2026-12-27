module

public import Heat.WeightedVariation
public import Heat.StabilityRatio

/-! Unnormalized local tests include the fixed-window partition ratio as the constant-one case. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {K J : Finset (Sites d)}

open PL
open Charges (uniformTime watch)
open Spatial (restrictGas index backLink stream_inj index_inj back_inj)

open Charges (Fits fits_large GasArray)
variable {P : Sites d → ℝ}

open Gibbs
open Spatial (baseLaw)
variable {D : Finset (Sites d)}

variable {F : (↥J → Record d) → ℝ} {ε : ℝ}

theorem bulk_prob (hb : 0 < b) (ν : ProbabilityMeasure (Relative d)) :
    IsProbabilityMeasure (productLaw b (axes d) (clockLaw ν)) := by
  have := prob_eq (Sites d) (Edge d) hb
  unfold productLaw
  infer_instance

theorem uniform_raw (hd : dimensions d) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (g : Range P m U) (hb : b ∈ Set.Icc m U) (u : ∀ v ∉ K, P v = b)
    (J : Finset (Sites d)) (e : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ F : (↥J → Record d) → ℝ,
      Measurable F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |rawAvg P b l J F - unnormalized P b K J ν F| ≤ ε := by
  have t := g.positive.trans_le hb.1
  have := extras_prob t d
  have k := cap_integrable hd t hb.2 (neighbors K)
  have r := joint_variation p (neighbors K ∪ J) k (fun _ => (Real.exp_pos _).le) e
  filter_upwards [r,fits_large (neighbors K),fits_large J] with l a h j F x y
  rw [raw_box hd g hb u h j x,raw_bulk hd p g hb K x]
  exact a _ (sampled_limited P b U K x y)

theorem finite_mass (hd : dimensions d) (g : Range P m U) (hb : b ∈ Set.Icc m U)
    (l : Size d) :
    0 < avg (baseLaw b l) (densityRatio b (P ∘ reprSite l) (geometry l)) := by
  have q : Range (P ∘ reprSite l) m U := ⟨g.positive,g.ordered,fun _ => g.low _,fun _ => g.high _⟩
  have t := g.positive.trans_le hb.1
  have := Spatial.base_prob t l
  exact normalization (change_int hd t hb.2 q) (fun _ => Real.exp_pos _)

end PureHeat.Bulk
