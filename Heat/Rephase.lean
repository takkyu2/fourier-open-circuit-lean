module

public import Heat.StaticMarks
public import Heat.FixedPair

/-! Separating the rotation of the clock from the evolution of the gas in a single-factor test. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

theorem Bounded.of_le (s : InL2 T Y) (p : ∀ᶠ l in volumes d, sqV T (Y l) ≤ B) :
    Bounded T Y := ⟨s,|B|+1,by positivity,p.mono fun _ e => e.trans (by linarith [le_abs_self B])⟩

theorem ZeroMean.bounded (f₀ : ZeroMean T f) (ht : 0 < T) (m : Minor M R) (a : Idx d) :
    Bounded T (simple R a f) := Bounded.of_le (Eventually.of_forall (f₀.sq ht m a))
      (Eventually.of_forall (f₀.budget ht m a))

theorem Invariant.bounded (h : Invariant T X) : Bounded T X :=
  ⟨h.square,h.bound⟩

theorem Invariant.stationary (h : Invariant T X) (k : Bounded T Y) (s : ℝ) :
    Same T X (shift s Y) Y :=
  h.fixed.stationary h.dim h.temp h.square k s

theorem rename_mp (l : Size d) (t : ℝ) : MeasurePreserving (rename t) (base l) (base l) :=
  (rotate_mp l t).prod (MeasurePreserving.id (labelLaw l))

def rotated (t : ℝ) (R : Weights d) : Weights d := fun l i z => R l i (rename t z)

theorem Minor.rotated (m : Minor M R) (t : ℝ) : Minor M (Charges.rotated t R) :=
  ⟨m.nn,fun l i => (m.meas l i).comp (rename_mp l t).measurable,
    fun _ _ _ => m.size _ _ _⟩

theorem Invariant.rephase (h : Invariant T X) (m : Minor M R) (g : Centered T v)
    (a : Idx d) (t : ℝ) :
    Same T X (Charges.simple (rotated t R) a v.eval) (Charges.simple R a v.eval) := by
  refine Same.trans ?_ (h.stationary ((g.zeroMean h.temp).bounded h.temp m a) t)
  have k := h.unread (m.rotated t) (insert a ∅) (Function.update (vacant d) a v) t
  have z : shift t (Charges.simple R a v.eval) =
      read t (Charges.simple (rotated t R) a v.eval) := rfl
  rw [z,as_point]
  exact k.symm

end PureHeat.Charges
