module

public import Heat.WeightedRatio

/-! A variation estimate on normalized positive expectations. The denominator in the bound is the limiting mass. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

theorem quotient_error {A B X Y Z ε : ℝ}
    (a : 0 < A) (b : 0 < B) (k : |Z| ≤ 1) (z : Z = X/A)
    (p : |A-B| ≤ ε*B/2) (q : |X-Y| ≤ ε*B/2) :
    |Z-Y/B| ≤ ε := by
  have h : |Z*(B-A)| ≤ ε*B/2 := by
    rw [abs_mul,abs_sub_comm B A]
    exact (mul_le_of_le_one_left (abs_nonneg _) k).trans p
  have d : Z*A = X := (eq_div_iff a.ne').mp z
  have r : (Z-Y/B)*B = Z*(B-A)+(X-Y) := by
    rw [sub_mul,div_mul_cancel₀ _ b.ne',mul_sub,d]
    ring
  have s : |(Z-Y/B)*B| ≤ ε*B :=
    calc
      _ = |Z*(B-A)+(X-Y)| := by rw [r]
      _ ≤ _ := (abs_add_le ..).trans (by linarith)
  rw [abs_mul,abs_of_pos b] at s
  exact le_of_mul_le_mul_right s b

open Stats

theorem unit_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (u : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    |avg μ F| ≤ 1 := by
  have k := norm_integral_le_of_norm_le_const (μ:=μ) (f:=F)
    (ae_of_all _ fun z => (Real.norm_of_nonneg (u z).1).trans_le (u z).2)
  simpa [avg] using k

end PureHeat.Bulk
