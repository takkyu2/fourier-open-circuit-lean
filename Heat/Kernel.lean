module

public import Heat.Primitive

/-! Identification of the exact Gaussian law with the Euclidean heat kernel. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open GaussianFourier Real
open scoped InnerProductSpace

variable {d : ℕ} {τ : ℝ}

def factor (d : ℕ) (τ : ℝ) : ℝ := ((π * τ) ^ ((d:ℝ)/2))⁻¹
def kernel (τ : ℝ) (y : Space d) : ℝ := factor d τ * exp (-(1/τ)*‖y‖^2)
def kernelLaw (d : ℕ) (τ : ℝ) := volume.withDensity (fun y : Space d => ENNReal.ofReal (kernel τ y))

theorem factor_pos (d : ℕ) (ht : 0 < τ) : 0 < factor d τ := by
  unfold factor; positivity

theorem kernel_pos (ht : 0 < τ) (y : Space d) : 0 < kernel τ y :=
  mul_pos (factor_pos d ht) (exp_pos _)

@[fun_prop] theorem kernel_cont (τ : ℝ) : Continuous (kernel (d:=d) τ) := by
  unfold kernel;fun_prop

theorem kernel_mass (d : ℕ) (ht : 0 < τ) : (∫ y : Space d, kernel τ y) = 1 := by
  unfold kernel factor
  rw [integral_const_mul,integral_rexp_neg_mul_sq_norm (by positivity)]
  simp [Space,inv_mul_cancel₀ (by positivity : (π * τ)^((d:ℝ)/2) ≠ 0)]

theorem kernel_integrable (d : ℕ) (ht : 0 < τ) : Integrable (kernel (d:=d) τ) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (kernel_mass d ht))

theorem density_prob (d : ℕ) (ht : 0 < τ) : IsProbabilityMeasure (kernelLaw d τ) := by
  constructor
  rw [kernelLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (kernel_integrable d ht)
      (ae_of_all _ fun y => (kernel_pos ht y).le),kernel_mass d ht,ENNReal.ofReal_one]

theorem kernel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : 0 < τ) (f : Space d → E) :
    (∫ y, f y ∂kernelLaw d τ) = ∫ y, kernel τ y • f y := by
  rw [kernelLaw,integral_withDensity_eq_integral_toReal_smul
    (kernel_cont _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only;rw [ENNReal.toReal_ofReal (kernel_pos ht y).le])

theorem density_char (ht : 0 < τ) (ξ : Space d) :
    charFun (kernelLaw d τ) ξ = (decay ξ τ : ℂ) := by
  have a : 0 < (↑(1/τ : ℝ) : ℂ).re := by simp [ht]
  rw [charFun_apply,kernel_integral ht]
  calc
    _ = (factor d τ : ℂ) * ∫ y : Space d, Complex.exp
        (-(↑(1/τ : ℝ) : ℂ)*‖y‖^2 + Complex.I*↑⟪ξ,y⟫_ℝ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [Complex.real_smul,kernel,Complex.ofReal_mul,Complex.ofReal_exp,Complex.exp_add,
        real_inner_comm ξ y]
      push_cast
      rw [mul_comm Complex.I _,mul_assoc]
    _ = _ := by
      rw [integral_cexp_neg_mul_sq_norm_add a,← mul_assoc]
      have e : (factor d τ : ℂ) * (↑π / ↑(1/τ : ℝ)) ^ ((Module.finrank ℝ (Space d):ℂ)/2) = 1 := by
        unfold factor
        rw [Complex.ofReal_inv,Complex.ofReal_cpow (by positivity)]
        simp [Space]
        exact inv_mul_cancel₀ (by simp [ht.ne'])
      rw [e,one_mul,Complex.I_sq,decay,Complex.ofReal_exp]
      push_cast
      congr 1
      field_simp


theorem gaussian_eq (x : Space d) (ht : 0 < τ) :
    gaussian x τ = (kernelLaw d τ).map (fun y => y+x) := by
  have := density_prob d ht
  have : IsProbabilityMeasure ((kernelLaw d τ).map (fun y => y+x)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply Measure.ext_of_charFun
  ext1 ξ
  rw [gaussian_char _ _ ht.le,charFun_map_add_const,density_char ht]

theorem convolution {T : Space d → ℝ} (hT : Continuous T) (x : Space d) (ht : 0 < τ) :
    theta T x τ = ∫ y, kernel τ (y-x) * T y := by
  rw [theta,gaussian_eq x ht,integral_map (by fun_prop) hT.aestronglyMeasurable,kernel_integral ht,
    ← integral_add_right_eq_self (fun y => kernel τ (y-x)*T y) x]
  simp [smul_eq_mul]

def FlatOutside (T : Temperature d) := ∃ c : ℝ, HasCompactSupport (fun x => T x - c)

theorem heat_compact (T : Temperature d) (c : ℝ) (x : Space d) (ht : 0 < τ) :
    theta T x τ = c + ∫ y, kernel τ (y-x) * (T y - c) := by
  rw [← convolution (T:=fun y => T y-c) (by fun_prop) x ht,theta,theta,
    integral_sub (T.integrable _) (integrable_const c)]
  simp

end PureHeat.Lattice
