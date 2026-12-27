module

public import Heat.Hamiltonian
public import Heat.Sections

/-! All Hamilton paths stay locally in every chart they meet. -/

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
theorem HamiltonPath.velocity (hf : HamiltonPath f) (h : read α (f t) ∈ model α) :
    HasDerivAt (read α ∘ f) (wind l) t := by
  obtain ⟨v,p,q⟩ := hf t α h
  rwa [← (hamiltonian _ _).mp q]

theorem HamiltonPath.remain (hf : HamiltonPath f) (h : read α (f t) ∈ model α) :
    ∀ᶠ s in 𝓝 t, read α (f s) ∈ model α :=
  (hf.velocity h).continuousAt.eventually ((model_open α).eventually_mem h)

end PureHeat.Mechanics
