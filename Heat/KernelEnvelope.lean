module

public import Heat.HeatEquation

/-! Polynomial growth bound for the full derivative family. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


variable {d : ℕ} {τ : ℝ}

def gaussianBudget (d : ℕ) (t : ℝ) : ℝ := 1 + 2/t + 4/t^2 + d/(2*t)

def Moderate (G : ℝ → Space d → ℝ) :=
  ∀ t > 0, ∀ r, |G t r| ≤ gaussianBudget d t * (1+‖r‖^2) * kernel t r

theorem kernel_mod (d : ℕ) : Moderate (kernel (d:=d)) := by
  intro t ht r
  rw [abs_of_pos (kernel_pos ht r)]
  exact le_mul_of_one_le_left (kernel_pos ht r).le (one_le_mul_of_one_le_of_one_le
    (by unfold gaussianBudget;apply sub_nonneg.mp;ring_nf;positivity) (by linarith [sq_nonneg ‖r‖]))

theorem kx_mod (j : Fin d) : Moderate (kx j) := by
  intro t ht r
  have a : |r j| ≤ ‖r‖ := by simpa using PiLp.norm_apply_le r j
  rw [kx,abs_mul,abs_of_pos (kernel_pos ht r),abs_div,abs_of_pos ht,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (kernel_pos ht r).le
  have b : |r j| ≤ 1 + ‖r‖^2 := by nlinarith [sq_nonneg (‖r‖ - 1)]
  have c : 2/t ≤ gaussianBudget d t := by
    unfold gaussianBudget
    linarith [show 0 ≤ 4/t^2 by positivity,show 0 ≤ (d:ℝ)/(2*t) by positivity]
  exact mul_le_mul c b (abs_nonneg _) (by unfold gaussianBudget;positivity)

theorem kxx_mod (j : Fin d) : Moderate (kxx j) := by
  intro t ht r
  have a : |r j| ≤ ‖r‖ := by simpa using PiLp.norm_apply_le r j
  have b : (r j)^2 ≤ ‖r‖^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [kxx,abs_mul,abs_of_pos (kernel_pos ht r)]
  apply mul_le_mul_of_nonneg_right _ (kernel_pos ht r).le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),mul_div_right_comm]
  apply (add_le_add (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ 4/t^2)) (le_refl (2/t))).trans
  unfold gaussianBudget
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem kt_mod (d : ℕ) : Moderate (kt (d:=d)) := by
  intro t ht r
  rw [kt,abs_mul,abs_of_pos (kernel_pos ht r)]
  apply mul_le_mul_of_nonneg_right _ (kernel_pos ht r).le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  unfold gaussianBudget
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

end PureHeat.Lattice
