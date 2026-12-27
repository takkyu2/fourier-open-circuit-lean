module

public import Heat.FiberDensity

/-! The change-of-variables identity for each conditional integral. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Charges (Labels Env Mark)
open Gate (coin)

variable {F : Frame l → ENNReal}

theorem gas_fiber_integral (ht : 0 < T) (h : Measurable F) (a : Lift l) :
    angularWeight (geometry l) a * (∫⁻ z, F (unpack a.1 z) ∂fiberLaw T l) =
      factor l T * (∫⁻ y in fiberSet a.1, expH T y.2.1 * F (mount a.1 y)) := by
  have q : Measurable (F ∘ mount a.1) := h.comp (by unfold mount;fun_prop)
  have m : Measurable (fun y : Fiber l => expH T y.2.1) :=
    (expH_meas _ _).comp (measurable_fst.comp measurable_snd)
  have k := scale_law ht a
  rw [rawF_density ht] at k
  have g := congrArg (fun μ => ∫⁻ y, (F ∘ mount a.1) y ∂μ) k
  simp only [lintegral_smul_measure] at g
  rw [lintegral_map q (scale_at a.1),lintegral_withDensity_eq_lintegral_mul _ m q] at g
  exact g

end PureHeat.Mechanics
