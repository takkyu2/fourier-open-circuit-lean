module

public import Heat.HamiltonPath
public import Heat.CanonicalOrbit

/-! Hamilton paths are continuous in the actual atlas, with no continuity assumption. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {α β : Index l} {p q : State l}

variable {f g : ℝ → State l}

theorem HamiltonPath.continuous (hf : HamiltonPath f) (hd : dimensions d) :
    letI := (book hd l).toTopologicalSpace
    Continuous f := by
  let := (book hd l).toTopologicalSpace
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨α,p,_⟩ := joint_model hd (f t) (f t)
  let C := (book hd l).openPartialHomeomorph (chart hd α) (Set.mem_range_self _)
  have u : ContinuousAt (build α) ((read α ∘ f) t) := C.symm.continuousAt p
  apply (u.comp (hf.velocity p).continuousAt).congr
  filter_upwards [hf.remain p] with s k
  exact identify hd k

theorem path_of_safe (hd : dimensions d) (p : x ∈ clearBox l)
    (h : safe x.2.1) : HamiltonPath (curve x) := by
  exact fun t _ m => ⟨_,orbit_deriv hd p.1 (canonical_orbit hd p h t).1 m,
    (hamiltonian _ _).mpr rfl⟩

end PureHeat.Mechanics
