module

public import Heat.Scaling

/-! Gaussian temperature profile and the continuum characteristic function. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Real ProbabilityTheory
open scoped InnerProductSpace

variable {d : ℕ}

@[simp] theorem position_apply (R : ℝ) (i : Sites d) (j : Fin d) :
    position R i j = (i j:ℝ)/R := rfl

theorem product_wave (R : ℝ) (i : Sites d) (ξ : Space d) :
    ⟪position R i,ξ⟫_ℝ = waves ξ R i := by
  rw [PiLp.inner_apply,waves]
  exact sum_congr rfl fun j _ => by
    change ξ j * ((i j:ℝ)/R) = _
    ring

instance gaussian_prob (x : Space d) (τ : ℝ) : IsProbabilityMeasure (gaussian x τ) := by
  unfold gaussian
  constructor
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem gaussian_formula {T : Space d → ℝ} (h : Continuous T) (x : Space d) (τ : ℝ) :
    theta T x τ = ∫ z, T (x + sqrt (τ/2) • z) ∂stdGaussian (Space d) := by
  rw [theta,gaussian,integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [add_comm x]

@[simp] theorem theta_zero {T : Space d → ℝ} (h : Continuous T) (x : Space d) :
    theta T x 0 = T x := by simp [gaussian_formula h]

theorem gaussian_char (x ξ : Space d) {τ : ℝ} (ht : 0 ≤ τ) :
    charFun (gaussian x τ) ξ = decay ξ τ * Complex.exp (↑⟪x,ξ⟫_ℝ * Complex.I) := by
  rw [gaussian,charFun_map_add_const,charFun_map_smul,charFun_stdGaussian,decay,
    Complex.ofReal_exp,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  push_cast
  rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  ring_nf

end PureHeat.Lattice
