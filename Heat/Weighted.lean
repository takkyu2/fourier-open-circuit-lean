module

public import Heat.Accuracy

/-! Weighted bounds for arbitrarily dependent kinematic currents. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat


open Stats
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℝ}

/-- A deterministic ℓ¹ budget, with no assumption on statistical dependence. -/
theorem weighted_zero (S : Finset I) (c : I → ℝ) {f : I → Ω → ℝ}
    (hM : 0 ≤ M) (h : ∀ i ∈ S, Accuracy μ (f i) 0 M) :
    Accuracy μ (fun z => ∑ i ∈ S, c i*f i z) 0 ((∑ i ∈ S, |c i|)^2*M) := by
  have l (i) (hi : i ∈ S) := (h i hi).lp.const_mul (c i)
  have p (i) (hi : i ∈ S) : ms μ (f i) ≤ M := by simpa using (h i hi).bound
  refine ⟨memLp_finsetSum S l,?_⟩
  simp only [sub_zero]
  rw [← cov_self,cov_sum_left S l (memLp_finsetSum S l),sq,sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [cov_sum_right S (l i hi) l,mul_sum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [cov_mul_left,cov_mul_right,← mul_assoc,← abs_mul]
  have v := (cov_sq (h i hi).lp (h j hj).lp).trans
    (mul_le_mul (p i hi) (p j hj) (ms_pos ..) hM)
  have b : |cov μ (f i) (f j)| ≤ M := by
    rw [← abs_of_nonneg hM];exact sq_le_sq.mp (by rw [sq M];exact v)
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left b (abs_nonneg _))

end PureHeat
