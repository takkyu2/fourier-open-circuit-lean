module

public import Heat.DensityReadout
public import Heat.LastingBounds

/-! The same finite energy bound dominates the true infinite temperature change. -/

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

theorem score_box_le (hd : dimensions d) (g : Range P m U) (hb : b ∈ Set.Icc m U)
    (k : Fits (neighbors K) l) :
    ∀ᵐ z ∂(angles l).prod (extras b d),
      onBox l (score P b K) z ≤ cap b U (neighbors K) z.2 := by
  have t := g.positive.trans_le hb.1
  have := extras_prob t d
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (extras_plus t d)] with z r
  exact weight_le hd k g hb z.1 z.2 r

theorem score_limit_le (hd : dimensions d) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (g : Range P m U) (hb : b ∈ Set.Icc m U) (K : Finset (Sites d)) :
    ∀ᵐ z ∂(ν : Measure (Relative d)).prod (extras b d),
      onLimit (score P b K) z ≤ cap b U (neighbors K) z.2 := by
  have := extras_prob (g.positive.trans_le hb.1) d
  exact pass_bound p (cap_meas ..) (score_meas P b K) (score_local P b K)
    ((fits_large (neighbors K)).mono fun _ k => score_box_le hd g hb k)

theorem density_int (hd : dimensions d) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (g : Range P m U) (hb : b ∈ Set.Icc m U) (K : Finset (Sites d)) :
    Integrable (localRatio P b K) (productLaw b (axes d) (clockLaw ν)) := by
  have t := g.positive.trans_le hb.1
  have := extras_prob t d
  have v := cap_integrable hd t hb.2 (neighbors K)
  have m : AEStronglyMeasurable (localRatio P b K) (productLaw b (axes d) (clockLaw ν)) :=
    (density_meas hd P b K).aestronglyMeasurable
  have q := bundle_mp t ν
  apply (q.integrable_comp m).mp
  have k : MeasurePreserving Prod.snd
      ((ν : Measure (Relative d)).prod (extras b d)) (extras b d) := measurePreserving_snd
  refine ((k.integrable_comp v.1).mpr v).mono' ((density_meas hd P b K).comp q.measurable).aestronglyMeasurable ?_
  filter_upwards [score_limit_le hd p g hb K,
    Measure.quasiMeasurePreserving_fst.ae (no_walls p)] with z h a
  have j : 0 ≤ localRatio P b K (bundle z) := (Real.exp_pos _).le
  rw [Function.comp_apply,Real.norm_of_nonneg j]
  change localRatio P b K (bundle (z.1,z.2)) ≤ _
  rw [infinite_weight hd P b K a]
  exact h

end PureHeat.Bulk
