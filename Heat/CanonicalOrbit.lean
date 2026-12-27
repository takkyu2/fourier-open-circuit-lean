module

public import Heat.OrbitCharts
public import Heat.Hamiltonian

/-! The curve solves Hamilton's equations in every applicable chart, even exactly at a simultaneous return. -/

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

theorem total_build (hd : dimensions d) (h : x ∈ model α) : total (build α x) = H x := by
  rw [total,build,realize_val (sound_go hd (width_range α.1) h.1)]
  exact H_go hd h.1.1.short _ _

theorem build_H (hd : dimensions d) (h : x ∈ model α) :
    (total ∘ build α) =ᶠ[𝓝 x] H :=
  ((model_open α).eventually_mem h).mono fun _ => total_build hd

theorem orbit_deriv (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : sound (evolve x t)) (m : read α (curve x t) ∈ model α) :
    HasDerivAt (read α ∘ curve x) (wind l) t := by
  have c : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s-t) by fun_prop).tendsto t
  refine (tangent (read α (curve x t)) (wind l) t).congr_of_eventuallyEq ?_
  filter_upwards [c.eventually (inline_motion hd p h m)] with s k
  dsimp only at k
  rw [show t+(s-t)=s by ring] at k
  rw [Function.comp_apply,k.2.2,recover hd k.1]
  rfl

def Solves (x : Frame l) :=
  ∀ t, sound (evolve x t) ∧ ∀ α, read α (curve x t) ∈ model α →
    ∀ v, HasDerivAt (read α ∘ curve x) v t ↔
      ∀ w, form v w = fderiv ℝ (total ∘ build α) (read α (curve x t)) w

theorem hamilton_equation (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : sound (evolve x t)) (m : read α (curve x t) ∈ model α) (v : Frame l) :
    HasDerivAt (read α ∘ curve x) v t ↔
      ∀ w, form v w = fderiv ℝ (total ∘ build α) (read α (curve x t)) w := by
  rw [(build_H hd m).fderiv_eq,hamiltonian]
  have f := orbit_deriv hd p h m
  exact ⟨fun q => q.unique f,fun h => h.symm ▸ f⟩

theorem canonical_orbit (hd : dimensions d) (p : x ∈ clearBox l)
    (h : safe x.2.1) : Solves x := by
  intro t
  have k := (sound_always hd p h t).1
  exact ⟨k,fun _ => hamilton_equation hd p.1 k⟩

theorem weight_flow (hd : dimensions d) (ht : 0 < T) (l : Size d)
    (W : Gas l → ENNReal) :
    ∀ᵐ ξ ∂(Charges.law T l).withDensity W,
      ∀ x : Frame l, x ∈ clearBox l → x.2.1 = ξ → Solves x := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Charges.gas_safe ht l] with ξ p x h e
  exact canonical_orbit hd h (e.symm ▸ p)

end PureHeat.Mechanics
