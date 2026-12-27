module

public import Heat.Visit

/-! Locating a cut in the doubly infinite sequence of events on each port. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}

theorem next_exists (hd : dimensions d) (ha : short b a) (u : ℝ) (i : Port X) :
    ∃ k, u < tick b a k i ∧ ∀ l, u < tick b a l i → k ≤ l := by
  let e := (i.2, (0 : Fin d), false)
  have q (m : ℤ) : tick b a (index e m) i = phase d a e + m := by
    have eq := tick_node b a e m i.1
    rw [node_eq,show endAt b i.1 e = i.2 from end_c ..] at eq
    exact eq
  obtain ⟨m,h⟩ := exists_int_lt (u-phase d a e)
  obtain ⟨l,p⟩ := exists_int_gt (u-phase d a e)
  refine Int.exists_least_of_bdd ⟨index e m, fun k hk => ?_⟩ ⟨index e l,by rw [q];linarith⟩
  by_contra! he
  linarith [tick_strict hd ha i he,q m,step_pos]

def first (hd : dimensions d) (ha : short b a) (u : ℝ) (i : Port X) :=
  (next_exists hd ha u i).choose

theorem upcoming (hd : dimensions d) (ha : short b a) (u : ℝ) (i : Port X) :
    u < tick b a (first hd ha u i) i :=
  (next_exists hd ha u i).choose_spec.1

theorem soonest (hd : dimensions d) (ha : short b a) (p : u < tick b a k i) :
    first hd ha u i ≤ k :=
  (next_exists hd ha u i).choose_spec.2 k p

theorem current_visit (hd : dimensions d) (ha : short b a)
    (h : center a e m ∈ Set.Ioc u v) (l : v ≤ u+step) (p : Bool) :
    first hd ha u (node (wiring b) e p) = index e m ∧
    first hd ha v (node (wiring b) e p) = index e m + 1 := by
  let i := node (wiring b) e p
  have p₁ : u < tick b a (index e m) i := by rw [tick_node];exact h.1
  have p₂ : tick b a (index e m) i ≤ v := by rw [tick_node];exact h.2
  constructor
  · apply le_antisymm (soonest hd ha p₁)
    by_contra! g
    linarith [tick_strict hd ha i g,upcoming hd ha u i]
  · have k : v < tick b a (index e m+1) i := by
      linarith [tick_strict hd ha i (by omega : index e m < index e m+1)]
    apply le_antisymm (soonest hd ha k)
    by_contra! g
    have z : first hd ha v i ≤ index e m := Int.lt_add_one_iff.mp g
    rcases lt_or_eq_of_le z with z|z
    · linarith [tick_strict hd ha i z,upcoming hd ha v i,step_pos]
    · have e' := upcoming hd ha v i
      rw [z] at e'
      exact not_lt.mpr p₂ e'

theorem idle_tick (k : ℤ)
    (h : idle (wiring b) (active (phase d a) u v) i) (p : u < tick b a k i) :
    v < tick b a k i := by
  by_contra! e
  exact h _ ⟨year d k,p,e⟩ i.1 (own b k i)

theorem first_same (hd : dimensions d) (ha : short b a) (hu : u ≤ v)
    (h : idle (wiring b) (active (phase d a) u v) i) : first hd ha u i = first hd ha v i :=
  le_antisymm (soonest hd ha (hu.trans_lt (upcoming hd ha v i)))
    (soonest hd ha (idle_tick _ h (upcoming hd ha u i)))

end PureHeat.Reply
