module

public import Heat.Harmonic
public import Heat.Abelian

/-! Thermodynamic limit at positive width and boundary values at fixed real frequency. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

open Process

theorem real_volume (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (θ ω : ℝ)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun l => lap s (fun t => cos (θ+ω*t)*entry l T x h t))
      (volumes d) (𝓝 (lap s (osc T x h θ ω))) := by
  obtain ⟨B,_,b⟩ := g_bound
  have hm (l) := entry_measurable hd ht x h l
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => Process.damp s t * (B^2*(normSq x+normSq h)))
    (Eventually.of_forall fun l => ?_) (Eventually.of_forall fun l => ae_of_all _ fun t => ?_)
    ((damp_int hs).mul_const _) (ae_of_all _ fun t =>
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (order_all hd ht x h t)))
  · unfold Process.damp;fun_prop
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _),abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
    (abs_cos_le_one _)).trans (order_bounded hd ht x h b l t)) (damp_pos _ _).le

theorem zero_width (hd : dimensions d) (ht : 0 < T)
    (hw : ω ∈ Set.Icc (0:ℝ) (1/2)) (x h : Fin d → ℝ) (θ : ℝ) :
    Tendsto (fun s => lap s (osc T x h θ ω)) (𝓝[>] 0) (𝓝 (harmonic T x h θ ω)) := by
  obtain ⟨B,_,b⟩ := g_bound
  exact abelian (osc_meas hd ht x h θ ω) (osc_bound hd ht x h b θ ω) (converges hd ht hw x h θ)

end PureHeat.Frequency
