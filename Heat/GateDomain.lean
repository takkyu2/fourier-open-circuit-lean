module

public import Heat.FrameDomain

/-! Both partial chart changes respect strict positivity and the open internal rectangles. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Gate
variable {F : Gate.State → Gate.State} {q : Gate.State}

def allowed (z : Gate.State) :=
  0 < z.1.1 ∧ 0 < z.1.2 ∧ z.2.1 ∈ unit ∧ z.2.2 ∈ unit

theorem regular_allowed (h : regular q) : allowed q := by
  obtain ⟨c,k⟩ := h
  have p : patch c q.1 := k.1
  exact ⟨p.cells.1,p.cells.2.1,p.row.inside p.2.1 k.2.1,k.2.2⟩

theorem allowed.rev (p : allowed q) : allowed (flip q) :=
  ⟨p.1,p.2.1,p.2.2.2,p.2.2.1⟩

theorem branch (h : regular q) : regular (flip (scatter q)) := by
  obtain ⟨c,k⟩ := h
  rw [scatter_tile k]
  exact ⟨_,flip_tile k⟩

theorem allowed.forward (p : allowed q) : allowed (scatter q) := by
  by_cases h : regular q
  · exact (regular_allowed (branch h)).rev
  rw [scatter,dite_eq_right h]
  exact p.rev

theorem allowed.reverse (p : allowed q) : allowed (backward q) := p.rev.forward.rev

theorem legal.perGate (p : legal ξ) (e : Wire l) : allowed (loadGate e ξ) :=
  ⟨(p.1 _).1,(p.1 _).2,p.2 _⟩

theorem legal.advance (p : legal ξ) (g : ∀ q, allowed q → allowed (F q))
    (m : (wiring (geometry l)).Matching S) :
    legal ((wiring (geometry l)).update S F ξ) := by
  let w := wiring (geometry l)
  have k (e) (he : e ∈ S) : allowed (w.get (w.update S F ξ) e) := by
    rw [m.get_update ξ F he]
    exact g _ (p.perGate e)
  constructor
  · intro i
    constructor
    · by_cases h : Wiring.onPort w.src S i
      · obtain ⟨e,he,rfl⟩ := h
        exact (k e he).1
      rw [Wiring.off_src (w:=w) _ F h]
      exact (p.1 i).1
    by_cases h : Wiring.onPort w.dst S i
    · obtain ⟨e,he,rfl⟩ := h
      exact (k e he).2.1
    rw [Wiring.off_dst (w:=w) _ F h]
    exact (p.1 i).2
  intro e
  by_cases h : e ∈ S
  · exact (k e h).2.2
  simpa only [Wiring.update,ite_eq_right h] using p.2 e

theorem safe_legal (h : safe ξ) : legal ξ :=
  ⟨fun i => ⟨(h.1 i i).1,(h.1 i i).2.1⟩,fun e => ⟨(h.2.1 e).1,(h.2.2 e).1⟩⟩

theorem regular_open : IsOpen {q | regular q} := by
  simpa only [regular,Set.ofPred_exists,Set.ofPred_mem_eq] using
    isOpen_iUnion (fun c => tile_open c)

theorem gate_cont (e : Wire l) : Continuous (loadGate e) := by
  unfold loadGate Wiring.get
  fun_prop

end PureHeat.Mechanics
