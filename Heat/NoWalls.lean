module

public import Heat.EnvironmentLaw

/-! The infinite-volume law gives no mass to the boundary of any clock constraint. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {d : ℕ} {l : Size d} {ν : ProbabilityMeasure (Relative d)}

theorem two_point (l : Size d) (v w : Sites d) (n : ℕ) :
    SymmetricPeak (fun s => ∫ x, tent n (gap v w x.1-s) ∂(periodLaw l : Measure (Relative d))) := by
  let atSite (i : SitesOf l) : (SitesOf l → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let D := atSite (reduce l w) - atSite (reduce l v)
  have h (s : ℝ) : (∫ x, tent n (gap v w x.1-s) ∂(periodLaw l : Measure (Relative d))) =
      mean (regularized (geometry l) 0) (fun x => tent n (D x-s)) := by
    change (∫ x, tent n (gap v w x.1-s) ∂(angles l).map (environment l)) = _
    rw [integral_map (environment_cont l).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by
        have h := gap_cont v w
        unfold tent;fun_prop))]
    simp_rw [period_gap]
    refine angular_reg l (fun x => tent n (gap (reduce l v) (reduce l w) x-s)) ?_
    intro x t
    rw [gap_move]
  simp_rw [h]
  exact SymmetricPeak.finite (regularized_law l.L 0) (anchored_factor _ _) D n

theorem no_walls (p : Tendsto periodLaw (volumes d) (𝓝 ν)) :
    ∀ᵐ x ∂(ν : Measure (Relative d)), x.1 0 = 0 ∧ short (axes d) x.1 := by
  have h : ∀ᵐ x ∂(ν : Measure (Relative d)), |x.1 0| ≤ 0 :=
    closed_bound p (at_cont _).abs period_zero
  refine (h.mono fun x k => abs_nonpos_iff.mp k).and ?_
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
  exact strict_bound p (D:=fun x => gap i (axes d j i) x.1) (gap_cont ..)
    (by norm_num : (0:ℝ) < 1/64) (fun l => period_short l i j)
    (fun n l => two_point l i (axes d j i) n)

end PureHeat.PL
