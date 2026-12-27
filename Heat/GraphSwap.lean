module

public import Heat.RaySwap
public import Heat.Coordinates
public import Heat.Rectangles

/-! Exchange on the connected graph of sites and ports, including small boxes. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

open PureHeat.Lattice
variable {d : ℕ} {b : Moves X d} {p : Sites d → X}

structure Exchange (T : ℝ) (F : Config X E → ℝ) : Prop extends Weight T F where
  swaps : ∀ i j, Switch T F i j

theorem Balanced.all [Countable X] {F : Config X (Links X d) → ℝ}
    (h : Balanced T (wiring b) F) (hd : dimensions d)
    (hp : Cover b p) (onto : Function.Surjective p) : Exchange T F := by
  have nonempty : Nonempty (Fin d) := by rcases hd with rfl|rfl <;> exact ⟨0⟩
  have same (x : X) : Switch T F (false,x) (true,x) := h.switch (x,nonempty.some,false)
  have edge (x : X) (q : Fin d) : Switch T F (false,x) (false,b q x) :=
    Switch.chain (j:=(true,b q x)) (h.switch (x,q,true)) (same _).flip
  have reach (x : Sites d) : Switch T F (false,p 0) (false,p x) := by
    induction x using PL.Probe.steps with
    | z => exact Switch.self _ _ _
    | u x j ih => rw [hp j x];exact ih.chain (edge _ _)
    | v x j ih =>
      rw [hp.inverse j x]
      have q := edge ((b j).symm (p x)) j
      rw [Equiv.apply_symm_apply] at q
      exact ih.chain q.flip
  have full (i : Port X) : Switch T F (false,p 0) i := by
    rcases i with ⟨a,x⟩
    obtain ⟨y,rfl⟩ := onto x
    cases a
    · exact reach y
    · exact (reach y).chain (same _)
  exact ⟨h.toWeight,fun i j => (full i).flip.chain (full j)⟩

theorem Balanced.box {l : Size d} {F : Config (SitesOf l) (Links (SitesOf l) d) → ℝ}
    (h : Balanced T (wiring (geometry l)) F) (hd : dimensions d) : Exchange T F :=
  h.all hd (covers l) (fun x => ⟨_,reduce_repr l x⟩)

theorem Balanced.lattice {F : Config (Sites d) (Links (Sites d) d) → ℝ}
    (h : Balanced T (wiring (axes d)) F) (hd : dimensions d) : Exchange T F :=
  h.all hd (p:=id) (fun _ _ => rfl) Function.surjective_id

end PureHeat.Ergodic
