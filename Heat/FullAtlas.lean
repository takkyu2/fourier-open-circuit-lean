module

public import Heat.AlongOrbit
public import Heat.Physical

/-! The charted periodic Hamilton system and its relation to all reweighted regular trajectories. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k m : Turns l} {b : Origin l}

variable {α β : Index l} {p q : State l}

open scoped Manifold
open TopologicalSpace

theorem atlas_and_flow (hd : dimensions d) (l : Size d) : Canonical l := by
  refine ⟨book hd l,darboux hd l,fun α => ⟨chart hd α,Set.mem_range_self α,rfl,rfl⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨α,rfl⟩ x h
    exact total_build (α:=α) hd h
  · rintro _ ⟨α,rfl⟩ _ ⟨β,rfl⟩ x h v w
    exact (transition (α:=α) (β:=β) (x:=x) hd h.1 h.2).symplectic v w
  · rintro _ ⟨α,rfl⟩ x h
    exact physical (α:=α) hd h
  intro T ht W
  filter_upwards [weight_flow hd ht l W] with ξ s x p h
  refine ⟨curve x,fun t => ⟨realize_val (s x p h t).1,
    observed hd p.1 (realize_val (s x p h t).1),?_⟩⟩
  rintro _ ⟨α,rfl⟩ m
  exact (s x p h t).2 α m

end PureHeat.Mechanics
