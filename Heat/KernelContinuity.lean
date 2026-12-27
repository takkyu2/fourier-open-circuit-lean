module

public import Heat.ClockCovariance
public import Heat.PeriodCell

/-! Joint continuity of backward tests and the local integrated current kernel. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

variable {Z : Type*} [TopologicalSpace Z]

theorem forecast_cont {a : Z → X → ℝ} {c : Z → Coeff X} {t : Z → ℝ}
    (ha : Continuous a) (hc : ∀ i, Continuous (fun z => c z i))
    (ht : Continuous t) (hw : Continuous W) (b : Moves X d) (h : Fin d → ℝ)
    (n : ℕ) (k : ℤ) (i : Port X) :
    Continuous (fun z => forecast b (a z) h (c z) W (t z) n k i) := by
  induction n generalizing k i with
  | zero => exact hc i
  | succ n ih =>
    simp only [advance,Stats.average,tick,Lattice.center,phase]
    have q (i) : Continuous fun z => a z i := (continuous_apply i).comp ha
    fun_prop

theorem kernel_cont {a : Z → X → ℝ} {t y : Z → ℝ} (ha : Continuous a)
    (ht : Continuous t) (hy : Continuous y) (b : Moves X d)
    (x h : Fin d → ℝ) (n : ℕ) (e : Links X d) :
    Continuous (fun z => kernel b (a z) x h (t z) n e (y z)) := by
  have q (i) : Continuous fun z => a z i := (continuous_apply i).comp ha
  have p (i) := forecast_cont ha (c:=fun _ => (0:Coeff X)) (fun _ => continuous_const)
    (t:=fun z => phase d (a z) e + (t z+y z))
    (by unfold phase; fun_prop) g_cont b h n (index e 0+1) i
  simp only [kernel,after,jump]
  fun_prop

def localKernel (b : Moves X d) (x h : Fin d → ℝ) (t : ℝ) (n : ℕ)
    (e : Links X d) (a : X → ℝ) := ∫ y, kernel b a x h t n e y ∂cellMeasure

theorem local_cont (b : Moves X d) (x h : Fin d → ℝ) (t : ℝ)
    (n : ℕ) (e : Links X d) : Continuous (localKernel b x h t n e) := by
  unfold localKernel cellMeasure
  simp_rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun a y => kernel b a x h t n e y)
    (kernel_cont continuous_fst continuous_const continuous_snd b x h n e) continuous_const

end PureHeat.Reply
