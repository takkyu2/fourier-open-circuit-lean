module

public import Heat.Transpose

/-! Finite-cutoff Fourier integrals of the ordered thermal correlations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency

open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

theorem osc_meas (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (θ ω : ℝ) :
    Measurable (osc T x h θ ω) :=
  Measurable.mul (by fun_prop) (ordered_meas hd ht x h)

theorem osc_bound (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) {B : ℝ}
    (hb : ∀ y, |g y| ≤ B) (θ ω t : ℝ) : |osc T x h θ ω t| ≤ B^2*(normSq x+normSq h) := by
  rw [osc,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
    (le_of_tendsto (order_all hd ht x h t).abs
      (Eventually.of_forall fun l => order_bounded hd ht x h hb l t))

theorem osc_int (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (θ ω M : ℝ) :
    IntervalIntegrable (osc T x h θ ω) volume 0 M := by
  obtain ⟨B,_,b⟩ := g_bound
  rw [intervalIntegrable_iff,Set.uIoc]
  exact Integrable.of_bound (osc_meas hd ht x h θ ω).aestronglyMeasurable
    (B^2*(normSq x+normSq h)) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs];exact osc_bound hd ht x h b θ ω t)

theorem osc_cont (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (θ : ℝ) (p : 0 ≤ M) :
    Continuous (fun ω => partialSum T x h θ ω M) := by
  obtain ⟨B,_,b⟩ := g_bound
  simp only [partialSum,Process.primitive,intervalIntegral.integral_of_le p]
  refine continuous_of_dominated (bound:=fun _ => B^2*(normSq x+normSq h))
    (fun ω => (osc_meas hd ht x h θ ω).aestronglyMeasurable)
    (fun ω => ae_of_all _ fun t => ?_) (integrable_const _) (ae_of_all _ fun t => ?_)
  · rw [Real.norm_eq_abs];exact osc_bound hd ht x h b θ ω t
  · unfold osc;fun_prop

end PureHeat.Frequency
