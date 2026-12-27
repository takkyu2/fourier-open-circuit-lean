module

public import Heat.HeatProjection

/-! Static representatives depend only on differences of heights and the passive marks. -/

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

def Stable (Y : Family d) := ∀ t, shift t Y = Y

def Untaped (Y : Family d) :=
  ∀ l z (x y : Gas l), x.1 = y.1 → Y l (z,x) = Y l (z,y)

theorem Frozen.stable (q : Frozen Y) : Stable Y := by
  intro t
  funext l x
  change Y l (rename t x.1,_) = _
  exact (q.1 l _ _ x.2).trans (q.2 l (tickMod (x.1.1.1 0-t)) x.1 x.2)

theorem Environmental.untaped (p : Environmental Y) : Untaped Y :=
  fun _ _ _ _ _ => p _ _ _ _

theorem Untaped.tame (p : Untaped Y) (l : Size d) : Tame 0 (Y l) := by
  intro z b e x y r h
  have a : x.1 = y.1 := by
    cases b <;> exact h.p
  rw [fiber,fiber,p l z x y a,sub_self,abs_zero,zero_mul]

theorem Untaped.mass (T : ℝ) (d : ℕ) : Untaped (Charges.mass T d) := by
  intro l z x y h
  simp only [Charges.mass,Circuit.energy,h]

theorem Environmental.period_static (p : Environmental Y) (k : ∀ l, Measurable (Y l)) :
    Frozen (period Y) := by
  constructor
  · intro l z x y
    unfold period projectClock
    exact integral_congr_ae (ae_of_all _ fun _ => p _ _ _ _)
  · intro l t z x
    unfold period
    rw [reset_average (k l),reset_average (k l)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change Y l (redraw u (redraw t z),x) = Y l (redraw u z,x)
    have r : redraw u (redraw t z) = redraw u z := by
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      ext i
      simp only [redraw,reset,PL.move,Pi.add_apply]
      ring
    rw [r]

theorem Untaped.word (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) :
    Untaped (Charges.word R J φ) := by
  intro l z x y h
  simp only [Charges.word,total,totalOf,script,jot,value,h]

theorem Untaped.simple (R : Weights d) (a : Idx d) (f : ℝ → ℝ) :
    Untaped (Charges.simple R a f) := by
  intro l z x y h
  simp only [Charges.simple,value,h]

end PureHeat.Charges
