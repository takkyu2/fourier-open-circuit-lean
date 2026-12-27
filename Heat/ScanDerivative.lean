module

public import Heat.StableScan
public import Heat.OrbitCharts

/-! The full ambient Fréchet derivative through a pulse. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

def line (x v : Frame l) (t : ℝ) := x + t • v

@[simp] theorem line_zero (x v : Frame l) : line x v 0 = x := by simp [line]

theorem line_deriv (x v : Frame l) : HasDerivAt (line x v) v 0 := by
  have q := tangent x v 0
  simp only [sub_zero] at q
  exact q

theorem f_line {A : Frame l → ℝ} (p : ContDiffAt ℝ (⊤ : ℕ∞) A x) (v : Frame l) :
    HasDerivAt (A ∘ line x v) (fderiv ℝ A x v) 0 := by
  have k := (p.differentiableAt (by simp)).hasFDerivAt
  have j : HasFDerivAt A (fderiv ℝ A x) (line x v 0) := by simpa only [line_zero]
  exact j.comp_hasDerivAt _ (line_deriv x v)

theorem peak_line (e : Wire l) (m : ℤ) (x v : Frame l) :
    HasDerivAt (fun t => peak e m (line x v t)) (-v.1.1 e.1) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (v.1.1 e.1)).const_add (x.1.1 e.1)).add_const
    ((slot e : ℝ) / (2 * d))).add_const (m:ℝ)
  rw [one_mul] at h
  exact h.neg

theorem scan_line (p : x ∈ domain w l) (e : Wire l) (v : Frame l) :
    HasDerivAt (fun t => scan w G e (line x v t)) (scan w g e x * (-v.1.1 e.1)) 0 := by
  have u : Tendsto (line x v) (𝓝 0) (𝓝 x) := by
    simpa only [line_zero] using (line_deriv x v).continuousAt.tendsto
  refine HasDerivAt.congr_of_eventuallyEq ?_ (u.eventually (scan_locally p G e))
  dsimp only [fixed]
  rw [scan,sum_mul]
  apply HasDerivAt.fun_sum
  intro m _
  have k := ((G_deriv _).comp 0 (peak_line e m x v)).mul_const (delta (loadGate e x.2.1))
  rw [line_zero,mul_right_comm] at k
  exact k

theorem dscan (p : x ∈ domain w l) (e : Wire l) (v : Frame l) :
    fderiv ℝ (scan w G e) x v = scan w g e x * (-v.1.1 e.1) :=
  (f_line (smooth_scan p smooth_G e) v).unique (scan_line p e v)

end PureHeat.Mechanics
