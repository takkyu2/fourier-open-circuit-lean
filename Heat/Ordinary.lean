module

public import Heat.ReadLag

/-! The thermodynamic ordered tensor has an ordinary improper Green-Kubo integral. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply

open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

theorem order_limit (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (p : 0 ≤ t) :
    Tendsto (fun l : Size d => entry l T x h t) (volumes d) (𝓝 (ordered T x h t)) := by
  obtain ⟨y,k⟩ := entry_limit hd ht x h p
  rwa [ordered,k.limUnder_eq]

theorem cutoff_limit (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ)
    (hk : M+2*eps ≤ n*step) :
    Tendsto (fun l => ∫ t in Set.Ioc 0 M, avAt x h n l t) (volumes d)
      (𝓝 (∫ t in Set.Ioc 0 M, ordered T x h t)) := by
  obtain ⟨B,p⟩ := lifted_bound x h n M
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun l => (value_int x h n M l).integral_prod_left.aestronglyMeasurable)
    (Eventually.of_forall fun l => ?_) (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h'
    simpa [avAt] using norm_integral_le_of_norm_le_const
      (μ:=angles l) (f:=valueAt x h n l t) (C:=B)
      (ae_of_all _ (p l t (Set.Ioc_subset_Icc_self h')))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h'
    exact (order_limit hd ht x h h'.1.le).congr' (Eventually.of_forall fun l =>
      entry_eq hd ht x h h'.1.le (by linarith [h'.2] : t+2*eps ≤ n*step) l)

theorem order_estimate {R : ℕ} (hd : dimensions d) (ht : 0 < T)
    (hh : ∀ j, |h j| ≤ H) (hR : 0 < R) (hr : 4*(R:ℝ)^2+2 ≤ M) (x : Fin d → ℝ) :
    |(∫ t in (0:ℝ)..M, ordered T x h t) - coefficient x h| ≤ weight x * (H/(2*R)) := by
  obtain ⟨n,y⟩ := exists_nat_gt ((M+2*eps)/step)
  have k : M+2*eps ≤ (depthAt R n:ℝ)*step := by
    have w := (div_lt_iff₀ step_pos).mp y
    exact w.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n ≤ depthAt R n by unfold depthAt;omega)) step_pos.le)
  have p : 0 ≤ M := by nlinarith [sq_nonneg (R:ℝ)]
  rw [intervalIntegral.integral_of_le p]
  exact le_of_tendsto ((cutoff_limit hd ht x h k).sub_const _).abs
    (Eventually.of_forall fun l => averaged_estimate hd hh hR hr x n l)

theorem ordinary (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) :
    Tendsto (fun M => ∫ t in (0:ℝ)..M, ordered T x h t) atTop (𝓝 (coefficient x h)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have wh (j) : |h j| ≤ weight h :=
    single_le_sum (f:=fun j => |h j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  obtain ⟨R,u⟩ := exists_nat_gt (max (weight x * weight h / ε) 0)
  have r := lt_of_le_of_lt (le_max_right _ _) u
  have r' : 0 < R := by exact_mod_cast r
  have q := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) u)
  filter_upwards [eventually_ge_atTop (4*(R:ℝ)^2+2)] with M hM
  rw [Real.dist_eq]
  refine (order_estimate hd ht wh r' hM x).trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

theorem diagonal (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) :
    Tendsto (fun M => ∫ t in (0:ℝ)..M, bulkC T h t) atTop (𝓝 (normSq h / 2)) := by
  have p : coefficient h h = normSq h / 2 := by
    simp [coefficient,normSq,sum_div,sq]
  rw [← p]
  exact ordinary hd ht h h

end PureHeat.Reply
