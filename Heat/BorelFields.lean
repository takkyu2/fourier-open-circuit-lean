module

public import Heat.BorelApproximation
public import Heat.LocalFields

/-! Lift single-window L² approximation through centering and the entire translation sum. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}
open PureHeat.PL
variable {ν : ProbabilityMeasure (Relative d)} {𝒜 : Set (Family d)}

theorem local_of_approx (ht : 0 < T) (m : Measurable F)
    (b : ∀ᶠ l in volumes d, LocalL2 T l J F)
    (u : ∀ ε > 0, ∃ G : C(Reading J, ℝ),
      ∀ᶠ l in volumes d, singleMS T J (fun x => F x-G x) l ≤ ε) :
    LocalField T 𝒜 (localSum T J F) := by
  refine ⟨b.mono (fun _ v => v.square ht),?_⟩
  intro ε h
  let N := (↑(J.card*J.card:ℕ) : ℝ)
  have n : 0 ≤ N := by unfold N; positivity
  have a : 0 < ε/(N+1) := by positivity
  obtain ⟨G,r⟩ := u _ a
  have w : cylinder T J G ∈ localSpan T 𝒜 :=
    Submodule.subset_span (Or.inr (Or.inr ⟨J,G,rfl⟩))
  refine ⟨cylinder T J G,w,?_⟩
  filter_upwards [b,r,fits_large J] with l v g j
  have y : N*(ε/(N+1)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact (cellError_bound v (continuous_local ht G l) ht a.le
    (fun i => (as_zero ht (F:=fun x => F x-G x) (m.sub G.continuous.measurable) j i).trans_le g)).trans y

theorem bounded_field (ht : 0 < T) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (m : Measurable F) (k : ∀ x, |F x| ≤ B) : LocalField T 𝒜 (localSum T J F) :=
  local_of_approx ht m (Eventually.of_forall (bounded_local ht m k))
    fun _ e => bounded_approx ht p m k e

theorem borel_field (ht : 0 < T) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (m : Measurable F) (a : MemLp F 2 (localMeasure T J ν))
    (b : ∀ᶠ l in volumes d, MemLp (fun x => F (view J 0 x)) 2 (equilibrium T l))
    (k : Tendsto (singleMS T J F) (volumes d) (𝓝 (ms (localMeasure T J ν) F))) :
    LocalField T 𝒜 (localSum T J F) :=
  local_of_approx ht m (all_L2 ht m b) fun _ e =>
    read_approx ht p m a (all_L2 ht m b) k e

end PureHeat.Charges
