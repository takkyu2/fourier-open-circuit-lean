module

public import Heat.KernelContinuity

/-! An exact torus identity for every mixed current entry at nonnegative lag. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply

open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

open Process
variable [Fintype X]

theorem integrate_clock (b : Moves X d) (a : X → ℝ)
    (x h : Fin d → ℝ) (t : ℝ) (n : ℕ) :
    (∫ r, ∑ e, tone (phase d a) (kernel b a x h t n e) r e ∂angle) =
      ∑ e, localKernel b x h t n e a := by
  have f (e : Links X d) : Continuous (kernel b a x h t n e) :=
    kernel_cont continuous_const continuous_const continuous_id b x h n e
  have j (e) : Integrable (fun r => tone (phase d a) (kernel b a x h t n e) r e) angle :=
    (tone_cont (kernel_support b a x h t n e) (f e) (phase d a) e).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_finsetSum _ (fun e _ => j e)]
  exact sum_congr rfl fun e _ => tone_integral (kernel_support b a x h t n e) _ _

omit [NeZero d] in
theorem phase_cov (hd : dimensions d) (ha : short b a) (ht : 0 < T) (x h : Fin d → ℝ)
    (t : ℝ) : cov (base X d T) (stationary b a x 0) (stationary b a h t) =
      ∫ r, cov (thermal X d T) (path b a x r) (path b a h (r+t)) ∂angle := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,_,hb⟩ := g_bound
  have y := cov_disintegrate (μ:=thermal X d T) (ν:=angle)
    (f:=fun r => path b a x (r+0)) (g:=fun r => path b a h (r+t))
    ((path_power hd ha ht x hb).shifted.lp 0) ((path_power hd ha ht h hb).shifted.lp t)
  unfold Function.uncurry at y
  unfold stationary Process.shift
  simpa only [add_zero] using y

theorem local_identity (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (x h : Fin d → ℝ) (p : 0 ≤ t) (k : t+2*eps ≤ n*step) :
    mixed T b a x h t = (∑ e, localKernel b x h t n e a) / Fintype.card X := by
  rw [mixed,phase_cov hd ha ht]
  simp_rw [clock_cov hd ha ht x h p k]
  rw [integral_const_mul,integrate_clock b a,density,mul_comm (T^2)]
  exact mul_div_mul_right _ _ (pow_ne_zero _ ht.ne')

end PureHeat.Reply
