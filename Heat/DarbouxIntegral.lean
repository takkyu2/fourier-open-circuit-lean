module

public import Heat.FiberIntegral
public import Heat.Slicing

/-! Full Gibbs expectation as an ordinary Lebesgue integral on the fundamental cell. -/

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

def massInv (l : Size d) := (angularRaw (geometry l) 0 Set.univ)⁻¹
def gibbsFactor (l : Size d) (T : ℝ) := massInv l * factor l T

theorem factor_finite (ht : 0 < T) (l : Size d) :
    0 < gibbsFactor l T ∧ gibbsFactor l T ≠ ⊤ := by
  have n := (angular_mass (geometry l) 0).1
  have p := (angular_mass (geometry l) 0).2.trans_lt (torus_finite l.L)
  exact ⟨pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr p.ne) (factor_pos ht _).ne'),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr n.ne') ENNReal.ofReal_ne_top⟩

theorem frame_energy_meas (T : ℝ) (l : Size d) :
    Measurable (fun x : Frame l => expH T x.2.1) :=
  (expH_meas _ _).comp (measurable_fst.comp measurable_snd)

theorem full_integral (ht : 0 < T) {F : Frame l → ENNReal} (h : Measurable F) :
    (∫⁻ z, F (coordinates z) ∂Charges.equilibrium T l) =
    gibbsFactor l T * (∫⁻ x in inside l, expH T x.2.1 * F x) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have m : Measurable (fun z : Lift l × Fiber l => F (unpack z.1.1 z.2)) :=
    h.comp (relabel_meas _)
  have r : Measurable (fun a : Lift l => ∫⁻ z, F (unpack a.1 z) ∂fiberLaw T l) :=
    Measurable.lintegral_prod_right (show Measurable (Function.uncurry
      (fun (a : Lift l) z => F (unpack a.1 z))) from m)
  have f : Measurable (fun x : Frame l => expH T x.2.1 * F x) := (frame_energy_meas T l).mul h
  rw [fiber_integral f]
  erw [(bundle_mp ht l).lintegral_comp m,lintegral_prod _ m.aemeasurable]
  rw [angles,angular,lintegral_smul_measure,angularRaw,
    lintegral_withDensity_eq_lintegral_mul _ (angular_meas _) r,gibbsFactor,mul_assoc,
    ← lintegral_const_mul' _ _ (show factor l T ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact congrArg (massInv l * ·) (lintegral_congr fun a => gas_fiber_integral ht h a)

end PureHeat.Mechanics
