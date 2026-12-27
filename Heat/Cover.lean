module

public import Heat.Trim

/-! Periodic lifts preserve the exact asynchronous averaging rule. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit
variable {X : Type*} {d : ℕ} {a : X → ℝ} {p : Sites d → X} {b : Moves X d}
    {q : ℝ → Coeff X} {t u v : ℝ}

def Cover (b : Moves X d) (p : Sites d → X) : Prop :=
  ∀ j x, p (axes d j x) = b j (p x)

def lifted (p : Sites d → X) (q : ℝ → Coeff X) (t : ℝ) (i : Port (Sites d)) :=
  q t (i.1,p i.2)

theorem Cover.inverse (h : Cover b p) (j : Fin d) (x : Sites d) :
    p ((axes d j).symm x) = (b j).symm (p x) := by
  rw [Equiv.eq_symm_apply,← h,Equiv.apply_symm_apply]

theorem Cover.short (h : Cover b p) (ha : short b a) : short (axes d) (a ∘ p) :=
  fun j x => by simpa only [Function.comp_apply,h j x] using ha j (p x)

theorem Cover.endpt (h : Cover b p) (e : Links (Sites d) d) (r : Bool) :
    p (endAt (axes d) r e) = endAt b r (project p e) := by
  rcases e with ⟨x,j,k⟩
  cases r <;> cases k <;> first | rfl | exact h _ _

theorem Cover.edge (h : Cover b p) (r : Bool) (x : Sites d) (j : Fin d) (k : Bool) :
    project p (wire (axes d) r x j k) = wire b r (p x) j k := by
  cases r <;> cases k <;> simp [project,wire,h.inverse]

theorem Cover.off (h : Cover b p) (r : Bool) (x : Sites d)
    (hi : idle (wiring (axes d)) (active (phase d (a ∘ p)) u v) (r,x)) :
    idle (wiring b) (active (phase d a) u v) (r,p x) := by
  rintro e he s k
  rw [node_eq,Prod.mk.injEq] at k
  obtain ⟨rfl,g⟩ := k
  let f := wire (axes d) s x e.2.1 e.2.2
  have l : project p f = e := by unfold f;rw [h.edge,← g,wire_end]
  have m : f ∈ active (phase d (a ∘ p)) u v := by
    change project p f ∈ active (phase d a) u v
    rwa [l]
  exact hi f m s (by rw [node_eq];simp [f])

theorem Cover.motion (h : Cover b p) (hq : Solves b a t q) :
    Solves (axes d) (a ∘ p) t (lifted p q) := by
  intro u v ht hu hv
  obtain ⟨z,r⟩ := hq u v ht hu hv
  constructor
  · intro e he s
    have f := z (project p e) he s
    rw [node_eq] at f
    rw [node_eq,lifted]
    simp only [h.endpt]
    rw [f]
    unfold Stats.average lifted
    have l := h.endpt e true
    exact congrArg (fun i => (1/2:ℝ)*(q u (A (wiring b) (project p e)) + q u (true,i))) l.symm
  · rintro ⟨s,x⟩ hi
    exact r _ (h.off s x hi)

end PureHeat.Lattice
