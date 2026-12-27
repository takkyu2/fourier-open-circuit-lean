module

public import Heat.Laplace

/-! An Abelian limit for a measurable bounded function with an improper integral. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Process


open Set
variable {s y B : ℝ} {f : ℝ → ℝ}

theorem rescale_primitive (hs : 0 < s) (hf : Measurable f)
    (hb : ∀ t, |f t| ≤ B) :
    (∫ r, damp 1 r * primitive f (s⁻¹*r) ∂half) = lap s f := by
  have w : (∫ r, damp 1 r * primitive f (s⁻¹*r) ∂half) =
      ∫ r, (fun t => damp s t * primitive f t) (s⁻¹*r) ∂half := by
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp [damp,← mul_assoc,hs.ne']
  rw [w,half,integral_comp_mul_left_Ioi (fun t => damp s t * primitive f t) 0 (inv_pos.mpr hs),
    mul_zero,inv_inv,smul_eq_mul,← lap,(lap_primitive hs hf (regular_bounded hs hf hb)).2]
  field_simp

theorem abelian (hf : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (hy : Tendsto (primitive f) atTop (𝓝 y)) :
    Tendsto (fun s => lap s f) (𝓝[>] 0) (𝓝 y) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds y one_pos))
  let D := |B| * |A|+|y|+1
  have p (t : ℝ) (ht : 0 ≤ t) : |primitive f t| ≤ D := by
    rcases le_total A t with h|h
    · have v := hA t h
      rw [Real.dist_eq,abs_lt] at v
      unfold D
      rw [abs_le]
      constructor <;> linarith [mul_nonneg (abs_nonneg B) (abs_nonneg A),le_abs_self y,neg_le_abs y]
    · have u := intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=f) (a:=0) (b:=t) (C:=|B|) (fun x _ => by
          rw [Real.norm_eq_abs];exact (hb x).trans (le_abs_self B))
      rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht] at u
      exact u.trans ((mul_le_mul_of_nonneg_left (h.trans (le_abs_self A))
        (abs_nonneg B)).trans (by unfold D;linarith [abs_nonneg y]))
  have m := primitive_meas hf
  have v : Tendsto (fun s => ∫ r, damp 1 r * primitive f (s⁻¹*r) ∂half)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ r, damp 1 r*y ∂half)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => damp 1 r * D)
      (Eventually.of_forall fun _ => by unfold damp;fun_prop)
      ?_ ((damp_int one_pos).mul_const D) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _)]
      exact mul_le_mul_of_nonneg_left (p _ (mul_nonneg (inv_nonneg.mpr (le_of_lt hs)) (le_of_lt hr)))
        (damp_pos _ _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact tendsto_const_nhds.mul (hy.comp (tendsto_inv_nhdsGT_zero.atTop_mul_const hr))
  rw [integral_mul_const,damp_mass one_pos,div_one,one_mul] at v
  exact v.congr' ((eventually_mem_nhdsWithin).mono fun _ hs => rescale_primitive hs hf hb)

end PureHeat.Process
