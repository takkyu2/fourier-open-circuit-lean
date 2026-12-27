module

public import Heat.WeightedWindow

/-! Volume convergence of reweighted expectations uniformly over all unit Borel tests in the window. -/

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

def rawAvg (P : Sites d → ℝ) (b : ℝ) (l : Size d) (J : Finset (Sites d))
    (F : (↥J → Record d) → ℝ) :=
  avg (baseLaw b l) (fun x => densityRatio b (P ∘ reprSite l) (geometry l) x *
    F (observe J (reduce l) x))

theorem raw_box (hd : dimensions d) (g : Range P m U) (hb : b ∈ Set.Icc m U)
    (u : ∀ v ∉ K, P v = b) (k : Fits (neighbors K) l) (j : Fits J l)
    (a : Measurable F) :
    rawAvg P b l J F =
      ∫ z, onBox l (weighted P b U K J F) z ∂(angles l).prod (extras b d) := by
  have q := g.positive.trans_le hb.1
  have := extras_prob q d
  have m : Measurable (fun z : Sample (geometry l) =>
      densityRatio b (P ∘ reprSite l) (geometry l) z * F (observe J (reduce l) z)) :=
    (ratio_meas hd _ _ _).mul (a.comp (observe_meas J (reduce l)))
  unfold rawAvg baseLaw avg
  rw [← expect_push (inset_mp q l) m]
  refine integral_congr_ae ?_
  filter_upwards [score_box_le hd g hb k] with z r
  unfold onBox at r
  change densityRatio b (P ∘ reprSite l) (geometry l) (inset l (z.1,z.2)) * F (observe J (reduce l) (inset l (z.1,z.2))) = _
  rw [pull_weight hd k u,finite_draw _ _ j,onBox,weighted,min_eq_left r]
  rfl

theorem raw_bulk (hd : dimensions d) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (g : Range P m U) (hb : b ∈ Set.Icc m U) (K : Finset (Sites d))
    (a : Measurable F) :
    unnormalized P b K J ν F =
      ∫ z, onLimit (weighted P b U K J F) z ∂(ν : Measure (Relative d)).prod (extras b d) := by
  have q := g.positive.trans_le hb.1
  have := extras_prob q d
  have m : Measurable (fun z : Field d => localRatio P b K z * F (observe J id z)) :=
    (density_meas hd P b K).mul (a.comp (observe_meas J id))
  unfold unnormalized avg
  rw [← expect_push (bundle_mp q ν) m]
  refine integral_congr_ae ?_
  filter_upwards [score_limit_le hd p g hb K,Measure.quasiMeasurePreserving_fst.ae
    (no_walls p)] with z r w
  unfold onLimit at r
  change localRatio P b K (bundle (z.1,z.2)) * F (observe J id (bundle (z.1,z.2))) = _
  rw [infinite_weight hd P b K w,infinite_draw w,onLimit,weighted,min_eq_left r]
  rfl

end PureHeat.Bulk
