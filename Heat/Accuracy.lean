module

public import Heat.Embed

/-! Mean-square convergence with explicit square integrability. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
  {m n ε δ r : ℝ}

theorem Accuracy.mono (h : Accuracy μ f m ε) (k : ε ≤ δ) : Accuracy μ f m δ :=
  ⟨h.lp,h.bound.trans k⟩

variable [IsProbabilityMeasure μ]

theorem accuracy_of (l : MemLp f 2 μ) (a : var μ f ≤ ε) (b : |avg μ f - m| ≤ δ) :
    Accuracy μ f m (ε+δ^2) := by
  refine ⟨l,?_⟩
  rw [avg_square_gap l]
  exact add_le_add a (sq_le_sq.mpr (b.trans (le_abs_self _)))

theorem Accuracy.shift (h : Accuracy μ f m ε) (b : |m-n| ≤ δ) :
    Accuracy μ f n (2*(ε+δ^2)) := by
  refine ⟨h.lp,?_⟩
  have q := ms_sub_bound (h.lp.sub (memLp_const m)) (memLp_const (n-m))
  have p : ms μ (fun _ => n-m) = (n-m)^2 := by simp [ms]
  rw [p] at q
  simp only [Pi.sub_def,sub_sub_sub_cancel_right] at q
  have t : (n-m)^2 ≤ δ^2 := by rw [← sq_abs,abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
  linarith [h.bound]

theorem Accuracy.add (h : Accuracy μ f m ε) (k : Accuracy μ g n δ) :
    Accuracy μ (fun z => f z + g z) (m+n) (2*(ε+δ)) := by
  refine ⟨h.lp.add k.lp,?_⟩
  simp only [show ∀ z, f z + g z - (m+n) = (f z-m) + (g z-n) by intro;ring]
  exact (ms_add_bound (h.lp.sub (memLp_const m)) (k.lp.sub (memLp_const n))).trans
    (mul_le_mul_of_nonneg_left (add_le_add h.bound k.bound) (by norm_num))

omit [IsProbabilityMeasure μ] in
theorem Accuracy.scale (h : Accuracy μ f m ε) (r : ℝ) :
    Accuracy μ (fun z => r*f z) (r*m) (r^2*ε) := by
  refine ⟨h.lp.const_mul _,?_⟩
  simp only [← mul_sub]
  rw [ms_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

end PureHeat.Stats
