module

public import Heat.SpinChart

/-! Radial and angular parts of the full displacement and momentum derivatives. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k m : Turns l} {b : Origin l}

variable {α β : Index l} {p q : State l}

open Real

def posCoeff (b : Bool) (r a : ℝ) := radial r 1 * wave b (2*π*a)
def rotCoeff (b : Bool) (r a : ℝ) := Lattice.radius r * slope b (2*π*a) * (2*π)

theorem probe_gradient (hd : dimensions d) (p : x ∈ model α)
    (b : Bool) (i : SitesOf l) (v : Frame l) :
    fderiv ℝ (probe b i ∘ build α) x v =
      posCoeff b (partE true i (build α x)) (x.1.2 i) * changeOf (radius α) true i x v +
      rotCoeff b (partE true i (build α x)) (x.1.2 i) * v.1.2 i := by
  have h := f_line (smooth_part hd p true i) v
  rw [part_grad hd p] at h
  have r := (h.div_const π).sqrt (div_pos (part_positive hd true i _) pi_pos).ne'
  have k : HasDerivAt (fun t => 2*π*(line x v t).1.2 i) (2*π*v.1.2 i) 0 := by
    have f := ((hasDerivAt_id' (0:ℝ)).mul_const (v.1.2 i)).const_add (x.1.2 i)
    rw [one_mul] at f
    exact f.const_mul (2*π)
  have m := r.mul ((wave_deriv b _).comp 0 k)
  rw [(local_probe hd p b i).fderiv_eq]
  apply (f_line (smooth_input hd p b i) v).unique
  simp only [Function.comp_apply,line_zero] at m
  convert m using 1
  · rfl
  unfold posCoeff rotCoeff radial Lattice.radius
  ring

theorem det_spin (h : 0 < r) (a : ℝ) :
    rotCoeff false r a * posCoeff true r a - posCoeff false r a * rotCoeff true r a = 1 := by
  have p : 0 < Lattice.radius r := Real.sqrt_pos.mpr (div_pos h pi_pos)
  simp only [posCoeff,rotCoeff,radial,slope,wave,Bool.false_eq_true,↓reduceIte]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (2*π*a)]

end PureHeat.Mechanics
