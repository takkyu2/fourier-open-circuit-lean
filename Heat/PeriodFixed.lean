module

public import Heat.OneTape

/-! A period-two invariant transported to a different cut stays invariant. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

theorem periodic_active (a : E → ℝ) (n : ℤ) (t u : ℝ) :
    active a (n+t) (n+u) = active a t u := by
  ext e
  constructor
  · rintro ⟨m,h,g⟩
    exact ⟨m-n,by push_cast;linarith,by push_cast;linarith⟩
  · rintro ⟨m,h,g⟩
    exact ⟨m+n,by push_cast;linarith,by push_cast;linarith⟩

theorem periodic_route (hs : Spaced w a) (n : ℤ) (t u : ℝ) :
    route w a (n+t) (n+u) = route w a t u := by
  have e {t u : ℝ} (h : t ≤ u) : route w a (n+t) (n+u) = route w a t u := by
    refine byIntervals (fun t u => route w a (n+t) (n+u) = route w a t u) ?_ ?_ h
    · intro r s g k
      rw [hs.run (t:=n+r) (u:=n+s) (by linarith) (by linarith),periodic_active,hs.run g k]
    · intro r s v _ _ g k
      ext1 x
      rw [← hs.via (n+r) (n+s) (n+v) x,g,k,hs.via]
  rcases le_total t u with h|h
  · exact e h
  · ext1 x
    have k := hs.via (n+t) (n+u) (n+t) x
    rw [e h,hs.route_self] at k
    have b := congrArg (route w a t u) k
    rw [hs.via,hs.route_self] at b
    exact b

def Fixed (w : Wiring X E) (a : E → ℝ) (t T : ℝ) (F : Config X E → ℝ) : Prop :=
  ∀ n : ℤ, (F ∘ route w a (n*2+t) t) =ᵐ[eqLaw X E T] F

theorem Fixed.travel [Countable X] [Countable E] {F : Config X E → ℝ}
    (g : Fixed w a t T F) (hs : Spaced w a) (ht : 0 < T) (u : ℝ) :
    Fixed w a u T (F ∘ route w a u t) := by
  intro n
  filter_upwards [(hs.mp ht u t).quasiMeasurePreserving.ae (g n)] with x hx
  have b := periodic_route hs (n*2) u t
  push_cast at b
  simp only [Function.comp_apply,hs.via] at hx ⊢
  rw [← hs.via _ (n*2+t) t x,b,hx]

end PureHeat.Ergodic
