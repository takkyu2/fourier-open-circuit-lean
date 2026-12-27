module

public import Heat.VanishingPairing

/-! Sharp completeness at each fixed clock, on a torus and on the infinite lattice. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

variable [Countable X] [Countable E]

theorem Exchange.infinite [Infinite (Port X)] (b : Exchange T F)
    (l : MemLp F 2 (eqLaw X E T)) (z : (∫ x, F x ∂eqLaw X E T) = 0) : Null T F := by
  intro J r
  induction J using Finset.induction_on with
  | empty => intro _;simpa [read,cyl] using z
  | @insert i J a ih =>
    intro h
    have p : ∀ k ∈ J, 0 ≤ r k := fun _ m => h _ (mem_insert_of_mem m)
    rw [funext (cyl_insert a r)]
    exact b.squeeze l p a (h _ (mem_insert_self ..)) (ih p)

open PureHeat.Lattice
variable {d : ℕ}

omit [Countable X] [Countable E] in
theorem box_fiber {l : Size d} {F : Gas l → ℝ} {a : Lift l}
    (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (p : MemLp F 2 (Charges.law T l))
    (k : Fixed (wiring (geometry l)) (phase d a.1) 0 T F)
    (z : Vanishes T F) : F =ᵐ[Charges.law T l] 0 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have v := k.balanced m (p.integrable (by norm_num)) (a.2.spacing hd) ht
  exact ((v.total hd).all_rays z).zero v.bare v.toWeight p

omit [Countable X] [Countable E] in
theorem lattice_fiber {F : PhaseSpace (Sites d) d → ℝ} {a : Heights (axes d)}
    (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (p : MemLp F 2 (eqLaw (Sites d) (Links (Sites d) d) T))
    (k : Fixed (wiring (axes d)) (phase d a.1) 0 T F)
    (z : (∫ x, F x ∂eqLaw (Sites d) (Links (Sites d) d) T) = 0) :
    F =ᵐ[eqLaw (Sites d) (Links (Sites d) d) T] 0 := by
  have : Nonempty (Fin d) := by rcases hd with rfl|rfl <;> exact ⟨0⟩
  have := prob_eq (Sites d) (Links (Sites d) d) ht
  have v := k.balanced m (p.integrable (by norm_num)) (a.2.spacing hd) ht
  exact ((v.lattice hd).infinite p z).zero v.bare v.toWeight p

end PureHeat.Ergodic
