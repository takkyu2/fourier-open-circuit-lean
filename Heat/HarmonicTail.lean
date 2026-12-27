module

public import Heat.Modulate

/-! Uniform tail control for one integrated current kernel. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

theorem modulated_single (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (q : M ≤ L)
    {y : ℝ} (hy : -(1/2:ℝ) ≤ y) (θ : ℝ) (x : Fin d → ℝ)
    (i : Sites d) (j : Fin d) (n : ℕ) :
    |∫ t in M..L, cos (θ+ω*t) * kernel (axes d) a x h t (depthAt R n) (i,j,true) y|
      ≤ |x j| * (5604*H/R) * g y := by
  let e := (i,j,true)
  have z : (∫ t in M..L, cos (θ+ω*t) * kernel (axes d) a x h t (depthAt R n) e y) =
      x j * g y * ∫ t in M..L, cos (θ+ω*t) * jump (axes d) a h g e 0
          (phase d a e+(t+y)) (depthAt R n) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le q]
    intro t ht
    have v : g (t+y) = 0 := g_off (.inr (by
      unfold eps;nlinarith [ht.1,sq_nonneg (R:ℝ)]))
    simp only [Reply.kernel,Reply.after,v,e,drive,↓reduceIte]
    ring
  rw [z,abs_mul,abs_mul,abs_of_nonneg (g_nonneg _),mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (modulate_jump hd ha hh hw hu hR hM (hM.trans q) hy θ i j n)
      (abs_nonneg _)) (g_nonneg _)

theorem modulate_local (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (q : M ≤ L)
    (θ : ℝ) (x : Fin d → ℝ) (i : Sites d) (j : Fin d) (n : ℕ) :
    |∫ t in M..L, cos (θ+ω*t) * localKernel (axes d) x h t (depthAt R n) (i,j,true) a|
      ≤ |x j| * (5604*H/R) := by
  let f := fun t y => cos (θ+ω*t)*kernel (axes d) a x h t (depthAt R n) (i,j,true) y
  have hc : Continuous (Function.uncurry f) :=
    Continuous.mul (by fun_prop) (kernel_cont continuous_const continuous_fst continuous_snd _ _ _ _ _)
  have w : Integrable (Function.uncurry f) ((volume.restrict (Set.Ioc M L)).prod cellMeasure) := by
    rw [cellMeasure,Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have : SFinite cellMeasure := by unfold cellMeasure;infer_instance
  unfold localKernel
  simp_rw [← integral_const_mul]
  rw [intervalIntegral.integral_of_le q,integral_integral_swap w,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((cell_int g_cont).const_mul (|x j| * (5604*H/R))) ?_).trans_eq (by
      rw [integral_const_mul,cell_g,mul_one])
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc
    (a:=-(1/2:ℝ)) (b:=1/2))] with y hy
  rw [Real.norm_eq_abs,← intervalIntegral.integral_of_le q]
  exact modulated_single hd ha hh hw hu hR hM q hy.1.le θ x i j n


theorem mod_read (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (q : M ≤ L)
    (θ : ℝ) (x : Fin d → ℝ) (n : ℕ) :
    |∫ t in M..L, cos (θ+ω*t) * readKernel x h t (depthAt R n) a|
      ≤ Reply.weight x * (5604*H/R) := by
  unfold readKernel Reply.weight
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum (f:=fun p t => cos (θ+ω*t) *
    localKernel (axes d) x h t (depthAt R n) (0,p) a)
    (fun p _ => (Continuous.mul (by fun_prop)
      (local_continuous continuous_const continuous_id _ x h _ _)).intervalIntegrable _ _),
    Fintype.sum_prod_type,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_bool]
  have z (t) : localKernel (axes d) x h t (depthAt R n) (0,j,false) a = 0 := by
    simp [localKernel,Reply.kernel,drive]
  simp only [z,mul_zero,intervalIntegral.integral_zero,add_zero]
  exact modulate_local hd ha hh hw hu hR hM q θ x _ _ n

end PureHeat.Frequency
