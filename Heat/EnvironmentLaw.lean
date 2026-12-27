module

public import Heat.WeakAngles
public import Heat.CompactLaw

/-! The joint weak limit of periodically sampled height differences. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {d : ℕ} {l : Size d} {ν : ProbabilityMeasure (Relative d)}

def periodLaw (l : Size d) : ProbabilityMeasure (Relative d) :=
  ⟨(angles l).map (environment l),
    ⟨by rw [Measure.map_apply (environment_cont l).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

theorem period_mp (l : Size d) :
    MeasurePreserving (environment l) (angles l) (periodLaw l : Measure (Relative d)) :=
  ⟨(environment_cont l).measurable,rfl⟩

theorem environment_limit [NeZero d] :
    ∃ ν : ProbabilityMeasure (Relative d), Tendsto periodLaw (volumes d) (𝓝 ν) := by
  apply limit_of_tests
  intro f h
  obtain ⟨a,p⟩ := gradient_limit f h
  refine ⟨a,p.congr' (Eventually.of_forall fun l => ?_)⟩
  exact (integral_map (environment_cont l).measurable.aemeasurable h.aestronglyMeasurable).symm

theorem period_gap (l : Size d) (v w : Sites d) (x : Heights (geometry l)) :
    gap v w (environment l x).1 = gap (reduce l v) (reduce l w) x.1 := by
  simp only [gap,environment,relative,centered,Function.comp_apply]
  ring

theorem at_cont (v : Sites d) : Continuous (fun x : Relative d => x.1 v) :=
  (continuous_apply v).comp continuous_subtype_val

theorem gap_cont (v w : Sites d) : Continuous (fun x : Relative d => gap v w x.1) :=
  (at_cont w).sub (at_cont v)

theorem period_short (l : Size d) (i : Sites d) (j : Fin d) :
    ∀ᵐ x ∂(periodLaw l : Measure (Relative d)), |gap i (axes d j i) x.1| ≤ 1/64 := by
  refine (ae_map_iff (environment_cont l).measurable.aemeasurable
    (measurableSet_le (gap_cont i (axes d j i)).abs.measurable measurable_const)).2 ?_
  apply ae_of_all
  intro x
  rw [period_gap]
  exact ((covers l).short x.2 j i).le

theorem period_zero (l : Size d) :
    ∀ᵐ x ∂(periodLaw l : Measure (Relative d)), |x.1 0| ≤ 0 := by
  refine (ae_map_iff (environment_cont l).measurable.aemeasurable
    (measurableSet_le (at_cont (0 : Sites d)).abs.measurable measurable_const)).2 ?_
  exact ae_of_all _ fun x => by simp [environment,relative,centered]

end PureHeat.PL
