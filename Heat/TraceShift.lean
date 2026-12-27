module

public import Heat.TiltHeight

/-! Unpinned coordinates of a finite patch in the actual periodic height law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d} {ν : ProbabilityMeasure (Relative d)}
  {J : Finset (Sites d)}

abbrev Patch (J : Finset (Sites d)) := ↥J → ℝ

def trace (J : Finset (Sites d)) (x : Relative d) : Patch J := fun i => x.1 i.1

theorem trace_cont (J : Finset (Sites d)) : Continuous (trace J) :=
  continuous_pi fun i => at_cont i.1

def differences (J : Finset (Sites d)) (l : Size d) (x : SitesOf l → ℝ) : Patch J :=
  fun i => x (reduce l i.1) - x 0

theorem trace_mean (l : Size d) (F : Patch J → ℝ) (h : Continuous F) :
    (∫ x, F (trace J x) ∂(periodLaw l : Measure (Relative d))) =
      mean (regularized (geometry l) 0) (fun x => F (differences J l x)) := by
  have cm : Continuous (fun x => F (trace J x)) := h.comp (trace_cont J)
  rw [← (period_mp l).map_eq,integral_map (period_mp l).measurable.aemeasurable
    cm.aestronglyMeasurable,
    ← angular_reg l _ (fun x t => congrArg F (by ext; simp [differences,move]; ring))]
  have e : reduce l 0 = 0 := by ext; simp [reduce]
  refine integral_congr_ae (ae_of_all _ fun _ => congrArg F ?_)
  ext
  simp only [environment,trace,relative,centered,Function.comp_apply,e,differences]

theorem trace_one (hr : 0 < r)
    (q : ∀ x y : ℝ, |x-y| < δ → edge x ≤ edge y + edge x * lossAt r x)
    (ht : |t| < δ) (u : 0 ∉ J) (a : Set.InjOn (reduce l) ↑(insert 0 J)) (i : ↥J)
    (F : Patch J → ℝ) (h : Continuous F) (k : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    let μ := (periodLaw l : Measure (Relative d))
    |(∫ x, F (trace J x) ∂μ) - ∫ x, F (trace J x - Pi.single i t) ∂μ| ≤ budget r (periodLaw l) := by
  have p : reduce l i.1 ≠ 0 := by
    rw [← show reduce l 0 = 0 by ext; simp [reduce]]
    intro e
    exact u ((a (mem_insert_of_mem i.2) (mem_insert_self ..) e) ▸ i.2)
  have z (x : SitesOf l → ℝ) : differences J l (x - Pi.single (reduce l i.1) t) =
      differences J l x - Pi.single i t := by
    ext v
    have c : reduce l v.1 = reduce l i.1 ↔ v = i :=
      ⟨fun b => Subtype.ext (a (mem_insert_of_mem v.2) (mem_insert_of_mem i.2) b),
        fun b => b ▸ rfl⟩
    simp only [differences,Pi.sub_apply,Pi.single_apply,ite_eq_right p.symm,c,sub_zero]
    ring
  dsimp only
  let G : Patch J → ℝ := fun y => F (y-Pi.single i t)
  have m : Continuous G := h.comp (continuous_id.sub continuous_const)
  have e := trace_mean l G m
  unfold G at e
  rw [trace_mean l F h,e]
  simp_rw [← z]
  exact single_diff (f:=fun x => F (differences J l x)) hr q ht _ p
    (h.comp (continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _))) (fun _ => k _)

end PureHeat.PL
