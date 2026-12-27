module

public import Heat.Kernel
public import Heat.CompactDiff

/-! Pointwise spatial and time derivatives of the heat kernel. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Real
open scoped InnerProductSpace
variable {d : ℕ} {τ : ℝ}

@[simp] theorem bump_zero (j : Fin d) (x : Space d) : bumpAt j x 0 = x := by
  simp [bumpAt]

@[simp] theorem bump_same (j : Fin d) (x : Space d) (s : ℝ) :
    bumpAt j x s j = x j + s := by simp [bumpAt]

theorem bump_plus (j : Fin d) (x : Space d) (s u : ℝ) :
    bumpAt j (bumpAt j x s) u = bumpAt j x (s+u) := by
  ext i;by_cases h : i=j <;> simp [bumpAt,h,add_assoc]

theorem bump_dist (j : Fin d) (x : Space d) (s u : ℝ) :
    ‖bumpAt j x s - bumpAt j x u‖ = |s-u| := by
  rw [bumpAt,bumpAt,add_sub_add_left_eq_sub]
  have e : EuclideanSpace.single j s - EuclideanSpace.single j u = EuclideanSpace.single j (s-u) := by
    ext i;by_cases h : i=j <;> simp [h]
  rw [e];simp [EuclideanSpace.single]

theorem bump_norm (j : Fin d) (x y : Space d) (s : ℝ) :
    ‖y - bumpAt j x s‖^2 = ‖y - x‖^2 - 2*(y j-x j)*s + s^2 := by
  rw [bumpAt,← sub_sub,norm_sub_sq_real]
  simp [EuclideanSpace.single,PiLp.inner_apply]
  ring

def kx (j : Fin d) (τ : ℝ) (r : Space d) := (2*r j/τ)*kernel τ r
def kxx (j : Fin d) (τ : ℝ) (r : Space d) := (4*(r j)^2/τ^2-2/τ)*kernel τ r
def kt (τ : ℝ) (r : Space d) := (‖r‖^2/τ^2-d/(2*τ))*kernel τ r

theorem kernel_x (j : Fin d) (τ : ℝ) (x y : Space d) (s : ℝ) :
    HasDerivAt (fun u => kernel τ (y-bumpAt j x u)) (kx j τ (y-bumpAt j x s)) s := by
  have h := ((((hasDerivAt_const s (‖y-x‖^2)).sub
    ((hasDerivAt_id' s).const_mul (2*(y j-x j)))).add ((hasDerivAt_id' s).pow 2)).const_mul
    (-(1/τ))).exp.const_mul (factor d τ)
  unfold kx kernel
  simp only [PiLp.sub_apply,bump_same,bump_norm]
  convert h using 1
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  ring

theorem kernel_xx (j : Fin d) (τ : ℝ) (x y : Space d) (s : ℝ) :
    HasDerivAt (fun u => kx j τ (y-bumpAt j x u)) (kxx j τ (y-bumpAt j x s)) s := by
  have h := ((((hasDerivAt_id' s).const_add (x j)).const_sub (y j)).const_mul 2).div_const τ
  unfold kx kxx
  simp only [PiLp.sub_apply,bump_same]
  convert h.mul (kernel_x j τ x y s) using 1
  simp only [kx,PiLp.sub_apply,bump_same]
  ring

theorem factor_d (d : ℕ) (ht : 0 < τ) :
    HasDerivAt (factor d) (-(d/(2*τ))*factor d τ) τ := by
  have h := ((hasDerivAt_id' τ).const_mul π).rpow_const (p:=-((d:ℝ)/2)) (.inl (by positivity))
  have e : (fun y : ℝ => (π*y)^(-((d:ℝ)/2))) =ᶠ[𝓝 τ] factor d := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.rpow_neg (by positivity) _
  apply HasDerivAt.congr_of_eventuallyEq _ e.symm
  convert h using 1
  rw [Real.rpow_sub_one (by positivity),Real.rpow_neg (by positivity)]
  unfold factor
  field_simp

theorem kernel_t (ht : 0 < τ) (r : Space d) :
    HasDerivAt (fun u => kernel u r) (kt τ r) τ := by
  have h := (factor_d d ht).mul (((((hasDerivAt_const τ (1:ℝ)).div
    (hasDerivAt_id' τ) ht.ne').neg).mul_const (‖r‖^2)).exp)
  unfold kt kernel
  convert h using 1
  simp only [Pi.div_apply,Pi.neg_apply]
  ring

theorem kernel_heat (τ : ℝ) (r : Space d) :
    kt τ r = (1/4:ℝ)*∑ j, kxx j τ r := by
  unfold kt kxx
  rw [← sum_mul,sum_sub_distrib,← sum_div,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  ring

end PureHeat.Lattice
