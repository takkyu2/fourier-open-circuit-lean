module

public import Heat.LossLimit
public import Heat.RootStationary

/-! All neighboring losses have the same origin average. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d}

theorem origin_gap (l : Size d) (j : Fin d) (i : SitesOf l) (x : SitesOf l → ℝ) :
    gap 0 (axes d j 0) (relativeTo l i x) = gap i (geometry l j i) x := by
  have p : recenter l i 0 = i := by
    rw [recenter,show reduce l 0 = 0 by ext; simp [reduce], zero_add]
  simp only [gap,relativeTo,centered,Function.comp_apply,cover_shift l i j,p]
  ring

theorem mean_edge (hr : 0 < r) (l : Size d) (j : Fin d) (i : SitesOf l) :
    (∫ x, lossAt r (gap i (geometry l j i) x.1) ∂angles l) =
      ∫ x, edgeLoss r j x ∂(periodLaw l : Measure (Relative d)) := by
  rw [← (period_mp l).map_eq,integral_map (period_mp l).measurable.aemeasurable (edgeLoss_cont hr j).aestronglyMeasurable]
  have h := root_mean l i (fun x => lossAt r (gap 0 (axes d j 0) x))
  simp_rw [origin_gap] at h
  exact h

theorem loss_int (hr : 0 < r) (l : Size d) (i k : SitesOf l) :
    Integrable (fun x => lossAt r (gap i k x.1)) (angles l) :=
  Integrable.of_bound ((loss_cont hr).comp (((continuous_apply k).comp continuous_subtype_val).sub
    ((continuous_apply i).comp continuous_subtype_val))).aestronglyMeasurable 2
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (loss_nn hr _)).le.trans (loss_le hr _))

theorem loss_mean (hr : 0 < r) (l : Size d) (i : SitesOf l) :
    mean (regularized (geometry l) 0) (siteLoss r (geometry l) i) = budget r (periodLaw l) := by
  rw [← angular_reg l _ (fun x t => by simp [siteLoss,gap_move])]
  unfold siteLoss budget
  rw [integral_finsetSum,mul_sum]
  swap
  · exact fun _ _ => (loss_int hr l _ _).add (loss_int hr l _ _)
  refine sum_congr rfl fun j _ => ?_
  rw [integral_add (loss_int hr l i (geometry l j i)) (loss_int hr l ((geometry l j).symm i) i),
    mean_edge hr,two_mul]
  exact congrArg (_ + ·) (by simpa using mean_edge hr l j ((geometry l j).symm i))

end PureHeat.PL
