module

public import Heat.GradientWeight

/-! Control the change of the exact height density near an open edge by a continuous loss. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice
variable {r x y : ℝ}

def lossAt (r x : ℝ) := 2*r/(edge x+r)

theorem loss_nn (hr : 0 < r) (x : ℝ) : 0 ≤ lossAt r x :=
  div_nonneg (by positivity) (add_nonneg (edge_nn x) hr.le)

theorem loss_le (hr : 0 < r) (x : ℝ) : lossAt r x ≤ 2 :=
  (div_le_iff₀ (add_pos_of_nonneg_of_pos (edge_nn _) hr)).mpr (by linarith [edge_nn x])

theorem loss_cont (hr : 0 < r) : Continuous (lossAt r) :=
  continuous_const.div (edge_cont.add continuous_const)
    fun x => (add_pos_of_nonneg_of_pos (edge_nn x) hr).ne'

theorem small_change (hr : 0 < r) :
    ∃ δ > 0, ∀ x y : ℝ, |x-y| < δ → edge x ≤ edge y + edge x * lossAt r x := by
  have c : HasCompactSupport edge := by
    refine HasCompactSupport.of_support_subset_isCompact
      (K:=Set.Icc (-(1/64:ℝ)) (1/64)) isCompact_Icc ?_
    intro z hz
    exact abs_le.mp ((edge_pos _).mp ((edge_nn z).lt_of_ne (Ne.symm hz))).le
  obtain ⟨δ,p,q⟩ := Metric.uniformContinuous_iff.mp (c.uniformContinuous_of_continuous edge_cont) r hr
  refine ⟨δ,p,fun x y h => ?_⟩
  have e : edge x - edge y ≤ r :=
    (le_abs_self _).trans ((Real.dist_eq ..).symm.le.trans (q ((Real.dist_eq ..).trans_lt h)).le)
  unfold lossAt
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (add_pos_of_nonneg_of_pos (edge_nn _) hr)]
  nlinarith [mul_le_mul_of_nonneg_right e (edge_nn x),mul_nonneg (edge_nn y) hr.le]

end PureHeat.PL
