module

public import Heat.Ray

/-! Factor a Laplace cylinder at two specified ports. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

/-- Inserting zero off a chosen set just drops those factors. -/
theorem Ray.cut (h : Ray H) (D : Set (Port X)) :
    Ray (fun z => H (D.indicator z)) := by
  induction h with
  | unit => exact Ray.unit
  | place i s _ ih =>
    by_cases k : i ∈ D
    · simp only [Set.indicator_of_mem k]
      exact ih.place i s
    · simpa only [Set.indicator_of_notMem k,wave,mul_zero,neg_zero,Real.exp_zero,mul_one] using ih

theorem Ray.plus (h : Ray H) (x y : Coeff X) : H (x+y) = H x * H y := by
  induction h with
  | unit => simp
  | place i s _ ih => simp only [Pi.add_apply,wave_add,ih];ring

def pairOnly (i j : Port X) (z : Pair) : Coeff X :=
  fun k => if k=i then z.1 else if k=j then z.2 else 0

theorem split_pair (d : i ≠ j) (x : Coeff X) :
    ({i,j} : Set (Port X))ᶜ.indicator x + pairOnly i j (x i,x j) = x := by
  ext k
  by_cases h : k = i
  · simp [h,pairOnly]
  by_cases g : k = j
  · simp [g,pairOnly,Ne.symm d]
  simp [pairOnly,h,g]

theorem Ray.split [Countable X] (h : Ray H) (d : i ≠ j) :
    ∃ G f, Ray G ∧ Avoid i j G ∧ Continuous f ∧ Probe 1 f ∧
      ∀ x, H x = G x * f (x i,x j) := by
  refine ⟨_,H ∘ pairOnly i j,h.cut ({i,j} : Set (Port X))ᶜ,?_,?_,?_,?_⟩
  · intro x y r
    refine congrArg H (funext fun k => ?_)
    by_cases u : k ∈ ({i,j} : Set (Port X))ᶜ
    · rw [Set.indicator_of_mem u,Set.indicator_of_mem u]
      exact r k (fun h => u (Or.inl h)) (fun h => u (Or.inr h))
    rw [Set.indicator_of_notMem u,Set.indicator_of_notMem u]
  · refine h.cont.comp (continuous_pi fun k => ?_)
    unfold pairOnly;split
    · fun_prop
    split <;> fun_prop
  · refine ⟨zero_le_one,h.cont.measurable.comp (Measurable.of_eval fun k => ?_),fun p hp => ?_⟩
    · unfold pairOnly;split
      · fun_prop
      split <;> fun_prop
    · apply h.bound
      intro k
      unfold pairOnly
      split
      · exact hp.1.le
      split
      · exact hp.2.1.le
      exact le_rfl
  · intro x
    exact (congrArg H (split_pair d x)).symm.trans (h.plus _ _)

end PureHeat.Ergodic
