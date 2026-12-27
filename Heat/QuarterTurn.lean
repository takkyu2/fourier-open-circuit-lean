module

public import Heat.AllDrives

/-! Exact two-time displacement correlation at fixed oscillator energies. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

open Process

open Spatial (speedObs)

open Real

theorem spin_turn (x θ t : ℝ) :
    spinX x (Int.fract (θ-(-1/4))+t) = spinP x (θ+t) := by
  have p : spinX x (θ+t+1/4-⌊θ-(-1/4)⌋ • (1:ℝ)) = spinX x (θ+t+1/4) :=
    (spinX_period x).sub_zsmul_eq _
  rw [zsmul_eq_mul,mul_one] at p
  rw [Int.fract,show θ-(-1/4)-⌊θ-(-1/4)⌋+t = θ+t+1/4-⌊θ-(-1/4)⌋ by ring,
    p,spinX,spinP,mul_add,show 2*π*(1/4)=π/2 by ring,cos_add_pi_div_two]
  ring

theorem dot_spin (x y θ t : ℝ) :
    spinX x θ * spinX y (θ+t) + spinP x θ * spinP y (θ+t) =
    radius x * radius y * cos (2*π*t) := by
  conv_rhs => rw [show 2*π*t = 2*π*(θ+t)-2*π*θ by ring,cos_sub]
  unfold spinX spinP
  ring

theorem avg_phase (x y t : ℝ) :
    (∫ θ, spinX x θ * spinX y (θ+t) ∂Gate.coin) =
    radius x * radius y * cos (2*π*t)/2 := by
  let f := fun θ => spinX x θ * spinX y (θ+t)
  let g := fun θ => spinP x θ * spinP y (θ+t)
  have a : Integrable f Gate.coin :=
    ((show Continuous f by unfold f spinX;fun_prop).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have b : Integrable g Gate.coin :=
    ((show Continuous g by unfold g spinP;fun_prop).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have k := expect_push (frac_mp (-1/4)) (g:=f) (by unfold f spinX;fun_prop)
  have q (θ) : f (Int.fract (θ - (-1/4))) = g θ := by
    have z := spin_turn x θ 0
    simp only [add_zero] at z
    unfold f g
    rw [z,spin_turn]
  simp_rw [q] at k
  have e := integral_add a b
  have u (θ) : f θ + g θ = radius x * radius y * cos (2*π*t) := dot_spin x y θ t
  simp only [u,integral_const,probReal_univ,one_smul,k] at e
  change (∫ θ, f θ ∂Gate.coin) = _
  linarith

end PureHeat.Charges
