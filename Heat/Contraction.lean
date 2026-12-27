module

public import Heat.ContractV
public import Heat.Returns

/-! Forwards and backwards contraction with the exact number of returns. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Wiring Clock Classical
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {r t u : ℝ}

def shrink (a : E → ℝ) (e : E) (t u : ℝ) := (1/2:ℝ)^(returns a e t u).card

theorem shrink_split (a : E → ℝ) (e : E) {v : ℝ} (h : t ≤ u) (k : u ≤ v) :
    shrink a e t v = shrink a e t u * shrink a e u v := by
  obtain ⟨b,c⟩ := returns_split a e h k
  rw [shrink,b,card_union_of_disjoint c,pow_add]; rfl

theorem shrink_small (hs : Spaced w a) (h : u ≤ t+step) (e : E) (r : ℝ) :
    r * shrink a e t u = if e ∈ active a t u then r/2 else r := by
  unfold shrink
  split
  next p =>
    obtain ⟨m,hm⟩ := p
    have q : returns a e t u = {m} := by
      ext j
      rw [mem_returns,mem_singleton]
      exact ⟨fun z => hs.unique h z hm,by rintro rfl;exact hm⟩
    rw [q,card_singleton,pow_one];ring
  next p =>
    have q : returns a e t u = ∅ :=
      eq_empty_of_forall_notMem (fun m hm => p ⟨m,(mem_returns _).mp hm⟩)
    rw [q,card_empty,pow_zero,mul_one]

theorem past (hs : Spaced w a) (h : t ≤ u) (k : u ≤ t+step) (x : Config X E) :
    route w a u t x = w.update (active a t u) backward x := by
  have p := hs.via u t u x
  rw [hs.run h k,hs.route_self] at p
  conv_rhs => rw [← p]
  rw [(hs.active_matching k).inverse undo]

theorem Close.future (c : Close e r x y) (hs : Spaced w a) (h : t ≤ u) :
    Close e (r * shrink a e t u) (route w a t u x) (route w a t u y) := by
  revert x y r
  refine byIntervals (fun t u => ∀ {x y r}, Close e r x y →
    Close e (r * shrink a e t u) (route w a t u x) (route w a t u y)) ?_ ?_ h
  · intro s t i j x y r c
    rw [hs.run i j,shrink_small hs j]
    exact c.step (hs.active_matching j)
  · intro s t u i j f g x y r c
    have z := g (f c)
    rw [hs.via,hs.via,mul_assoc,← shrink_split a e i j] at z
    exact z

theorem history (c : Close e r (turn x) (turn y)) (hs : Spaced w a) (h : t ≤ u) :
    Close e (r * shrink a e t u) (turn (route w a u t x)) (turn (route w a u t y)) := by
  revert x y r
  refine byIntervals (fun t u => ∀ {x y r}, Close e r (turn x) (turn y) →
    Close e (r * shrink a e t u) (turn (route w a u t x)) (turn (route w a u t y))) ?_ ?_ h
  · intro s t i j x y r c
    rw [past hs i j,past hs i j,turn_rev,turn_rev,shrink_small hs j]
    exact c.step (hs.active_matching j)
  · intro s t u i j f g x y r c
    have z := f (g c)
    rw [hs.via,hs.via,mul_assoc,mul_comm (shrink a e t u),← shrink_split a e i j] at z
    exact z

end PureHeat.Charges
