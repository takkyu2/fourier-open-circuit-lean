module

public import Heat.ReplaceTape

/-! Conjugates of independent tape replacement approach the input pointwise. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

def fromTime (b : Bool) (t : ℝ) (n : ℕ) := (((if b then -(n+1 : ℤ) else n+1):ℤ):ℝ)*2+t

def displaced (w : Wiring X E) (a : E → ℝ) (b : Bool) (t : ℝ) (n : ℕ)
    (z : Config X E × (E → ℝ)) :=
  route w a (fromTime b t n) t (fill b (route w a t (fromTime b t n) z.1) z.2)

theorem near (hs : Spaced w a) (b : Bool) (t : ℝ) (n : ℕ)
    (g : safe x) {q : E → ℝ} (u : ∀ e, ready (q e)) :
    Aligned (fun _ => (1/2)^n) (face b x) (face b (displaced w a b t n (x,q))) := by
  have k {r s : ℝ} (h : r + 2*(n+1) = s) (e : E) : 1 * shrink a e r s ≤ (1/2)^n := by
    rw [one_mul,shrink]
    have p := abs_le.mp (returns_error a e (show r ≤ s by linarith [(Nat.cast_nonneg (α:=ℝ) n)]))
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact_mod_cast (show (n:ℝ) ≤ (returns a e r s).card by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have i : safe (route w a t (fromTime b t n) x) := hs.safe _ (t,x) g
  have j := fill_aligned b i u
  unfold displaced
  cases b
  · have p := j.history hs
      (show t ≤ fromTime false t n by simp [fromTime];linarith [(Nat.cast_nonneg (α:=ℝ) n)])
    rw [hs.via,hs.route_self] at p
    exact { p with gap := fun e => (p.gap e).trans (k (by simp [fromTime];ring) e) }
  · simp only [face,↓reduceIte] at j
    have p := j.future hs
      (show fromTime true t n ≤ t by simp [fromTime];linarith [(Nat.cast_nonneg (α:=ℝ) n)])
    rw [hs.via,hs.route_self] at p
    exact { p with gap := fun e => (p.gap e).trans (k (by simp [fromTime];ring) e) }

end PureHeat.Ergodic
