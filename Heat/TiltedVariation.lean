module

public import Heat.LimitDenominator

/-! Local Gibbs convergence in total variation with no restriction on the sign of a temperature change in the finite patch. -/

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

theorem control (hd : dimensions d) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (g : Range P m U) (hb : b ∈ Set.Icc m U) (u : ∀ v ∉ K, P v = b)
    (J : Finset (Sites d)) (e : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ F : (↥J → Record d) → ℝ, Measurable F →
      (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |avg (gibbs U (P ∘ reprSite l) (geometry l) (angles l))
        (fun z => F (observe J (reduce l) z)) -
       avg (tilt (productLaw b (axes d) (clockLaw ν)) (localRatio P b K))
        (fun z => F (observe J id z))| ≤ ε := by
  have t := g.positive.trans_le hb.1
  have := bulk_prob t ν
  have a := density_int hd p g hb K
  have v : ∀ x, 0 < localRatio P b K x := fun _ => Real.exp_pos _
  have h := normalization a v
  have δ : 0 < ε * avg (productLaw b (axes d) (clockLaw ν)) (localRatio P b K) / 2 :=
    half_pos (mul_pos e h)
  filter_upwards [uniform_raw hd p g hb u J δ] with l y F mF k
  have q : Range (P ∘ reprSite l) m U :=
    ⟨g.positive,g.ordered,fun _ => g.low _,fun _ => g.high _⟩
  have := gibbs_prob (b:=geometry l) hd q (angles l)
  have n := y (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [rawAvg,unnormalized,mul_one] at n
  rw [expectation (density_meas hd P b K) a v]
  exact quotient_error (finite_mass hd g hb l) h (unit_mean (fun _ => k _))
    (changing_base hd t hb.2 q _) n (y F mF k)

end PureHeat.Bulk
