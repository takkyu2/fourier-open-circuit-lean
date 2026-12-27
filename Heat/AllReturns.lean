module

public import Heat.AllTape

/-! Contraction in both time directions, with every clock counted. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable {r : E → ℝ}

theorem Aligned.future (c : Aligned r x y) (hs : Spaced w a) (h : t ≤ u) :
    Aligned (fun e => r e * shrink a e t u) (route w a t u x) (route w a t u y) := by
  revert x y r
  refine byIntervals (fun t u => ∀ {x y r}, Aligned r x y →
    Aligned (fun e => r e * shrink a e t u) (route w a t u x) (route w a t u y)) ?_ ?_ h
  · intro s t i j x y r c
    rw [hs.run i j]
    simp only [shrink_small hs j]
    exact c.step (hs.active_matching j)
  · intro s t u i j f g x y r c
    have z := g (f c)
    simpa only [hs.via,mul_assoc,fun e => shrink_split a e i j] using z

theorem Aligned.history (c : Aligned r (turn x) (turn y)) (hs : Spaced w a) (h : t ≤ u) :
    Aligned (fun e => r e * shrink a e t u) (turn (route w a u t x)) (turn (route w a u t y)) := by
  revert x y r
  refine byIntervals (fun t u => ∀ {x y r}, Aligned r (turn x) (turn y) →
    Aligned (fun e => r e * shrink a e t u) (turn (route w a u t x)) (turn (route w a u t y))) ?_ ?_ h
  · intro s t i j x y r c
    rw [past hs i j,past hs i j,turn_rev,turn_rev]
    simp only [shrink_small hs j]
    exact c.step (hs.active_matching j)
  · intro s t u i j f g x y r c
    have z := f (g c)
    rw [hs.via,hs.via] at z
    simp only [mul_assoc,fun e => mul_comm (shrink a e t u) (shrink a e s t)] at z
    simpa only [fun e => shrink_split a e i j] using z

end PureHeat.Ergodic
