module

public import Heat.Susceptibility

/-! Diffusive dynamic structure factor for the two physical cell energies, including time zero. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response

open Stats Circuit Band Gibbs PureHeat.Lattice Classical
variable {d : ℕ} {l : Size d} {T τ K R B ε : ℝ} {ψ : Temperature d}
    {a : SitesOf l → ℝ} {x : Sites d}

open Real ProbabilityTheory
open scoped InnerProductSpace

def cosine (k : Space d) : Temperature d :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => cos ⟪x,k⟫_ℝ,by fun_prop⟩ 2 fun x y => by
    rw [Real.dist_eq]
    change |cos ⟪x,k⟫_ℝ - cos ⟪y,k⟫_ℝ| ≤ 2
    exact (abs_sub _ _).trans (by linarith [abs_cos_le_one ⟪x,k⟫_ℝ, abs_cos_le_one ⟪y,k⟫_ℝ])

def sine (k : Space d) : Temperature d :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => sin ⟪x,k⟫_ℝ,by fun_prop⟩ 2 fun x y => by
    rw [Real.dist_eq]
    change |sin ⟪x,k⟫_ℝ - sin ⟪y,k⟫_ℝ| ≤ 2
    exact (abs_sub _ _).trans (by linarith [abs_sin_le_one ⟪x,k⟫_ℝ, abs_sin_le_one ⟪y,k⟫_ℝ])

theorem cos_bound (k : Space d) : SlopeBound (cosine k) ‖k‖ := by
  intro x y
  refine (abs_cos_sub_cos_le ⟪x,k⟫_ℝ ⟪y,k⟫_ℝ).trans ?_
  rw [← inner_sub_left,mul_comm]
  exact abs_real_inner_le_norm _ _

theorem sin_bound (k : Space d) : SlopeBound (sine k) ‖k‖ := by
  intro x y
  refine (abs_sin_sub_sin_le ⟪x,k⟫_ℝ ⟪y,k⟫_ℝ).trans ?_
  rw [← inner_sub_left,mul_comm]
  exact abs_real_inner_le_norm _ _

theorem transform (ht : 0 ≤ τ) (k : Space d) :
    theta (cosine k) 0 τ = decay k τ ∧ theta (sine k) 0 τ = 0 := by
  have h := gaussian_char 0 k ht
  rw [charFun_apply,inner_zero_left] at h
  let f (x : Space d) := Complex.exp (↑⟪x,k⟫_ℝ * Complex.I)
  have l : Integrable f (gaussian 0 τ) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold f;fun_prop) ?_
    filter_upwards with y
    simp [f]
  have e : (∫ x, f x ∂gaussian 0 τ) = ↑(decay k τ) := by simpa using h
  constructor
  · have r := integral_re l
    rw [e] at r
    simp only [f,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re] at r
    exact r
  · have r := integral_im l
    rw [e] at r
    simp only [f,RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im,Complex.ofReal_im] at r
    exact r

theorem spectrum_parts (l : Size d) (T R t : ℝ) (k : Space d) :
    (spectrum l T R t k).re = against l T R t (cosine k) ∧
    (spectrum l T R t k).im = -against l T R t (sine k) := by
  unfold spectrum against
  rw [Complex.re_sum,Complex.im_sum,← sum_neg_distrib]
  constructor <;> refine sum_congr rfl fun i _ => ?_
  · rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re,Real.cos_neg,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,sub_zero]
    rfl
  · rw [Complex.mul_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,zero_add,neg_mul]
    rfl

theorem heat_kernel [NeZero d] (hd : dimensions d) (hT : 0 < T) (ht : 0 ≤ τ)
    (k : Space d) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d,
      ‖spectrum l T R (R^2*τ) k - ↑(2 * Real.exp (-(‖k‖^2*τ/4)))‖ ≤ ε := by
  filter_upwards [susceptibility_limit hd hT ht (norm_nonneg k) (cos_bound k) (half_pos he),
    susceptibility_limit hd hT ht (norm_nonneg k) (sin_bound k) (half_pos he)] with R f g
  filter_upwards [f,g] with l p q
  rw [(transform ht k).1] at p
  rw [(transform ht k).2,mul_zero,sub_zero] at q
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    (spectrum_parts ..).1,(spectrum_parts ..).2,abs_neg,
    show ‖k‖^2*τ/4 = τ*(‖k‖^2/4) by ring]
  exact (add_le_add p q).trans_eq (add_halves _)

end PureHeat.Response
