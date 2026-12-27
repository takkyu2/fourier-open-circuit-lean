module

public import Heat.Resample

/-! The tails needed for L² approximation are exactly differences of single-window moments. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {H : Y → ℝ}

def limited (H : Y → ℝ) (n : ℕ) := {y | |H y| ≤ n}.indicator H

theorem limited_meas (m : Measurable H) (n : ℕ) : Measurable (limited H n) :=
  m.indicator (measurableSet_le m.abs measurable_const)

omit [MeasurableSpace Y] in
theorem limited_le (H : Y → ℝ) (n : ℕ) (x : Y) : |limited H n x| ≤ n := by
  unfold limited
  rw [Set.indicator]
  split
  · assumption
  simp

omit [MeasurableSpace Y] in
theorem limited_decomp (H : Y → ℝ) (n : ℕ) (x : Y) :
    (H x-limited H n x)^2 = H x^2 - limited H n x^2 := by
  by_cases p : |H x| ≤ n <;> simp [limited,p]

theorem limited_ms (m : Measurable H) (k : MemLp H 2 μ) (n : ℕ) :
    ms μ (fun y => H y-limited H n y) = ms μ H-ms μ (limited H n) := by
  have h : MemLp (limited H n) 2 μ := k.indicator
    (measurableSet_le m.abs measurable_const).nullMeasurableSet
  simp only [ms,limited_decomp,integral_sub k.integrable_sq h.integrable_sq]

theorem limited_limit (m : Measurable H) (k : MemLp H 2 μ) :
    Tendsto (fun n : ℕ => ms μ (fun x => H x-limited H n x)) atTop (𝓝 0) := by
  conv_rhs => rw [show (0:ℝ) = (∫ _, (0:ℝ) ∂μ) by simp]
  apply tendsto_integral_of_dominated_convergence (fun x => H x^2)
    (fun n => ((m.sub (limited_meas m n)).pow_const 2).aestronglyMeasurable)
    k.integrable_sq
  · intro n
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      ((limited_decomp H n x).trans_le (sub_le_self _ (sq_nonneg _)))
  apply ae_of_all
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |H x|)] with n hn
  simp [limited,hn]

end PureHeat.Charges
