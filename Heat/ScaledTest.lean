module

public import Heat.Accuracy

/-! From an unscaled variance, a uniform mean error and deterministic quadrature to mean square. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats


variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
   {S : Finset I} {F : I → Ω → ℝ} {c g : I → ℝ} {M B V w m ε η : ℝ}

theorem scaled_accuracy (hw : 0 ≤ w) (hv : 0 ≤ V) (hm : 0 ≤ M) (he : 0 ≤ η)
    (hb : S.card * w ≤ B) (hc : ∀ i ∈ S, |c i| ≤ M)
    (l : ∀ i ∈ S, MemLp (F i) 2 μ) (b : ∀ i ∈ S, |avg μ (F i) - g i| ≤ η)
    (v : var μ (fun z => ∑ i ∈ S, c i * F i z) ≤ V * ∑ i ∈ S, c i^2)
    (r : |w*(∑ i ∈ S, c i*g i) - m| ≤ η) :
    Accuracy μ (fun z => w*∑ i ∈ S, c i*F i z) m (w*(V*B*M^2)+((B*M+1)*η)^2) := by
  have lp (i : I) (hi : i ∈ S) : MemLp (fun z => c i * F i z) 2 μ :=
    (l i hi).const_mul _
  refine accuracy_of ((memLp_finsetSum S lp).const_mul _) ?_ ?_
  · rw [var_scale]
    refine (mul_le_mul_of_nonneg_left v (sq_nonneg w)).trans ?_
    have a : ∑ i ∈ S, c i^2 ≤ S.card * M^2 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => sq_le_sq.mpr ((hc i hi).trans (le_abs_self _))
    calc
      _ ≤ w^2*(V*(S.card*M^2)) := by gcongr
      _ = w*(V*(S.card*w)*M^2) := by ring
      _ ≤ _ := by gcongr
  · rw [avg_scale,avg_sum S lp]
    simp only [avg_scale]
    refine (abs_sub_le _ (w*(∑ i ∈ S, c i*g i)) _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg hw,← sum_sub_distrib]
    have a : |∑ i ∈ S, (c i*avg μ (F i) - c i*g i)| ≤ S.card * (M*η) := by
      rw [← nsmul_eq_mul,← sum_const]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hc i hi) (b i hi) (abs_nonneg _) hm
    linarith [mul_le_mul_of_nonneg_left a hw,
      mul_le_mul_of_nonneg_right hb (mul_nonneg hm he)]

omit [IsProbabilityMeasure μ] in
theorem accuracy_margin (hb : 0 ≤ B) (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ η > 0, ((B*M+1)*η)^2 ≤ ε/2 := by
  have h : 0 < B*M+1 := by positivity
  refine ⟨Real.sqrt (ε/2)/(B*M+1),by positivity,?_⟩
  rw [mul_div_cancel₀ _ h.ne',Real.sq_sqrt (by positivity)]

end PureHeat.Stats
