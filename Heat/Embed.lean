module

public import Heat.Rows

/-! Transporting finite test coefficients by an injection, with no change of squared norm. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats


open Classical

variable {X I Ω : Type*} [Fintype X] {S : Finset I} {p : I → X}

def inject (S : Finset I) (p : I → X) (c : I → ℝ) (x : X) :=
  ∑ i ∈ S, if p i = x then c i else 0

theorem inject_sum (S : Finset I) (p : I → X) (c : I → ℝ) (f : X → ℝ) :
    ∑ x, inject S p c x * f x = ∑ i ∈ S, c i * f (p i) := by
  simp only [inject,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype X] in
theorem inject_at (hp : Set.InjOn p ↑S) (c : I → ℝ) (i : I) (hi : i ∈ S) :
    inject S p c (p i) = c i := by
  unfold inject
  rw [sum_eq_single_of_mem i hi]
  · simp
  · exact fun j hj h => ite_eq_right (fun e => h (hp hj hi e))

theorem inject_sq (hp : Set.InjOn p ↑S) (c : I → ℝ) :
    ∑ x, (inject S p c x)^2 = ∑ i ∈ S, (c i)^2 := by
  simp only [sq]
  rw [inject_sum]
  exact sum_congr rfl fun i hi => by rw [inject_at hp _ i hi]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ}

theorem var_sub_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    var μ (fun z => f z - g z) ≤ 2*(var μ f + var μ g) := by
  have h := var_add_le hf (hg.const_mul (-1 : ℝ))
  rw [var_scale] at h
  simpa [sub_eq_add_neg] using h

theorem avg_ms (hf : MemLp f 2 μ) : |avg μ f| ≤ Real.sqrt (ms μ f) := by
  have h : 0 ≤ var μ f := ms_pos ..
  rw [var_eq hf] at h
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs];linarith)

theorem var_three (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    var μ (fun z => f z + g z - h z) ≤ 4*(var μ f + var μ g + var μ h) := by
  refine (var_sub_le (hf.add hg) hh).trans ?_
  have v : 0 ≤ var μ h := ms_pos ..
  simp only [Pi.add_def]
  linarith [var_add_le hf hg]

end PureHeat.Stats
