module

public import Heat.Realizations
public import Heat.Cutoff

/-! The width-one smooth cutoff works for every temperature in the indicated positive range. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial

open PureHeat.Lattice Gibbs
variable {d : ℕ} {P : Temperature d} {m U K b τ : ℝ}
  {A : ℝ → Temperature d}

theorem regularize (g : Range P m U) (hb : b ∈ Set.Icc m U) :
    ∃ A, Regularization P A m U b :=
  ⟨cutoff P b,fun R => ⟨cutoff_limits g hb R,cutoff_compact P b R⟩,
    fun _ => cutoff_smooth P b⟩

theorem Regularization.matches (p : Regularization P A m U b) : LocalMatch P A m U := by
  refine ⟨fun R => (p.1 R).1,fun R r x hx => ?_⟩
  obtain ⟨f,_,h⟩ := p.2 R r
  rw [(h x).2.2.2,(h x).2.1 hx];ring

theorem Regularization.ordered [NeZero d] (hd : dimensions d) (hb : b ∈ Set.Icc m U)
    (p : Regularization P A m U b) {F : ℝ → Test d} {α : ℝ}
    (w : ∀ R > 0, Realized U (F R)) (q : ScaledMS U A F α) : Ordered U A F α :=
  iterate_local hd p.matches.bounds hb (fun R => (p.1 R).2) w q

end PureHeat.Spatial
