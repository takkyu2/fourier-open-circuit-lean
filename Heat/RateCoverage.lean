module

public import Heat.PairRate

/-! Propagation of the rate equation on a periodic box. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

/-- The local rate identity propagates to any ordered pair of distinct ports. -/
structure Complete (T : ℝ) (F : Config X E → ℝ) : Prop extends Exchange T F where
  rates : ∀ i j, i ≠ j → Rate T F i j

theorem Exchange.complete [Countable X] [Countable E]
    (h : Exchange T F) (b : Balanced T w F) (e : E) : Complete T F := by
  refine ⟨h,?_⟩
  intro i j d
  let a := A w e
  let u := B w e
  let v := Equiv.swap a i u
  have ne : v ≠ i := by
    intro q
    exact ab w e ((Equiv.swap a i).injective ((Equiv.swap_apply_left _ _).trans q.symm))
  have r := (b.rate e).move (σ:=Equiv.swap a i) (h.swaps _ _)
  change Rate T F ((Equiv.swap a i).symm a) v at r
  rw [Equiv.symm_swap,Equiv.swap_apply_left] at r
  have q := r.move (σ:=Equiv.swap v j) (h.swaps _ _)
  rwa [Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ne.symm d] at q

open PureHeat.Lattice
variable {d : ℕ}

theorem Balanced.total {l : Size d} {F : Config (SitesOf l) (Links (SitesOf l) d) → ℝ}
    (h : Balanced T (wiring (geometry l)) F) (hd : dimensions d) : Complete T F := by
  have e : Nonempty (Fin d) := by rcases hd with rfl|rfl <;> exact ⟨0⟩
  exact (h.box hd).complete h (0,e.some,false)

end PureHeat.Ergodic
