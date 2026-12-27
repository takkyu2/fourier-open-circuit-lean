module

public import Heat.Decay

/-! Integrate the ordered kernel at finite cutoff, separating a diagonal one-half. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

theorem local_continuous {Z : Type*} [TopologicalSpace Z] {a : Z → X → ℝ} {t : Z → ℝ}
    (ha : Continuous a) (ht : Continuous t) (b : Moves X d)
    (x h : Fin d → ℝ) (n : ℕ) (e : Links X d) :
    Continuous (fun z => localKernel b x h (t z) n e (a z)) := by
  unfold localKernel cellMeasure
  simp_rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun z y => kernel b (a z) x h (t z) n e y)
    (kernel_cont (ha.comp continuous_fst) (ht.comp continuous_fst) continuous_snd b x h n e)
    continuous_const

theorem cell_int {f : ℝ → ℝ} (p : Continuous f) : Integrable f cellMeasure :=
  p.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem local_integral (hd : dimensions d) (ha : short b a) (hM : 1 ≤ M)
    (x h : Fin d → ℝ) (n : ℕ) (e : Links X d) :
    (∫ t in (0:ℝ)..M, localKernel b x h t n e a) = drive x e * drive h e /2 +
      ∫ y, drive x e * g y * jump b a h G e 0 (phase d a e+(M+y)) n ∂cellMeasure := by
  have hc : Continuous (Function.uncurry fun t y => kernel b a x h t n e y) :=
    kernel_cont continuous_const continuous_fst continuous_snd b x h n e
  have w : Integrable (Function.uncurry fun t y => kernel b a x h t n e y)
      ((volume.restrict (Set.Ioc 0 M)).prod cellMeasure) := by
    rw [cellMeasure,Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have j (i) := forecast_cont (a:=fun _ : ℝ => a) continuous_const
    (c:=fun _ => (0:Coeff X)) (fun _ => continuous_const)
    (t:=fun y => phase d a e+(M+y)) (by fun_prop) G_cont b h n (index e 0+1) i
  have p : 0 ≤ M := by linarith
  have : SFinite cellMeasure := by unfold cellMeasure;infer_instance
  unfold localKernel
  rw [intervalIntegral.integral_of_le p,integral_integral_swap w]
  simp_rw [← intervalIntegral.integral_of_le p,time_kernel,primitive_diff hd ha hM]
  rw [integral_add (cell_int (by fun_prop)) (cell_int (by simp only [jump];fun_prop)),
    integral_const_mul,cell_diagonal]
  ring


abbrev depthAt (R n : ℕ) := 2*(2*R^2+n)

theorem integrated_bound {α : Sites d → ℝ} {R : ℕ} (hd : dimensions d)
    (ha : short (axes d) α) (hh : ∀ j, |h j| ≤ H) (hR : 0 < R)
    (hr : 4*(R:ℝ)^2+2 ≤ M) (x : Fin d → ℝ) (i : Sites d) (j : Fin d) (n : ℕ) :
    |(∫ t in (0:ℝ)..M, localKernel (axes d) x h t (depthAt R n) (i,j,true) α) -
      x j * h j /2| ≤ |x j| * (H/(2*R)) := by
  rw [local_integral hd ha (by nlinarith [sq_nonneg (R:ℝ)]),drive,drive,ite_eq_left rfl,ite_eq_left rfl,
    add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((cell_int g_cont).const_mul (|x j| * (H/(2*R)))) ?_).trans_eq (by
      rw [integral_const_mul,cell_g,mul_one])
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc
    (a:=-(1/2:ℝ)) (b:=1/2))] with y hy
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (g_nonneg y),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (jump_bound hd ha hh hR hr hy.1.le i j n) (abs_nonneg _)) (g_nonneg _)

end PureHeat.Reply
