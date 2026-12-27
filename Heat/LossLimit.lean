module

public import Heat.ProductLoss
public import Heat.NoWalls

/-! The integrated error per changed height can be made arbitrarily small. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d} {ν : ProbabilityMeasure (Relative d)}

def edgeLoss (r : ℝ) (j : Fin d) (x : Relative d) :=
  lossAt r (gap 0 (axes d j 0) x.1)

theorem edgeLoss_cont (hr : 0 < r) (j : Fin d) : Continuous (edgeLoss r j) :=
  (loss_cont hr).comp (gap_cont ..)

def budget (r : ℝ) (ν : ProbabilityMeasure (Relative d)) :=
  2 * ∑ j : Fin d, ∫ x, edgeLoss r j x ∂(ν : Measure (Relative d))

theorem budget_small (p : Tendsto periodLaw (volumes d) (𝓝 ν)) :
    Tendsto (fun r => budget r ν) (𝓝[>] 0) (𝓝 0) := by
  have e (j : Fin d) : Tendsto (fun r =>
      ∫ x, edgeLoss r j x ∂(ν : Measure (Relative d))) (𝓝[>] 0) (𝓝 0) := by
    have g : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    conv_rhs => rw [show (0:ℝ) = (∫ _, (0:ℝ) ∂(ν : Measure (Relative d))) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
      (g.mono fun r h => (edgeLoss_cont h j).aestronglyMeasurable)
      (g.mono fun r h => ae_of_all _ fun x => ?_) (integrable_const _) ?_
    · rw [edgeLoss,Real.norm_eq_abs,abs_of_nonneg (loss_nn h _)]
      exact loss_le h _
    filter_upwards [no_walls p] with x hx
    have a : edge (gap 0 (axes d j 0) x.1) ≠ 0 := ((edge_pos _).mpr (hx.2 j 0)).ne'
    have q : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (q.const_mul 2).div
      (q.const_add (edge (gap 0 (axes d j 0) x.1))) (by simpa)
    rw [mul_zero,zero_div] at h
    exact h
  simpa only [sum_const_zero,mul_zero,budget] using (tendsto_finsetSum univ fun j _ => e j).const_mul 2

theorem charge_small (p : Tendsto periodLaw (volumes d) (𝓝 ν)) (h : 0 < ε) :
    ∃ r > 0, ∀ᶠ l in volumes d, budget r (periodLaw l) < ε := by
  obtain ⟨r,g,a⟩ := (eventually_mem_nhdsWithin.and ((budget_small p).eventually
    (gt_mem_nhds h))).exists
  have u : Tendsto (fun l => budget r (periodLaw l)) (volumes d) (𝓝 (budget r ν)) :=
    (tendsto_finsetSum _ fun j _ => bounded_test p _ (edgeLoss_cont g j)).const_mul _
  exact ⟨r,g,u.eventually (gt_mem_nhds a)⟩

end PureHeat.PL
