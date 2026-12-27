module

public import Heat.EverySector

/-! The two conditional-mean tests at an arbitrary fixed edge, with no timing condition. -/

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

def coupled (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) (j : Edge d) (f : Pair → ℝ) :=
  transfer (line j) (script R J φ) f

def Away (J : Finset (Idx d)) (j : Edge d) := ∀ a ∈ J, a ∉ mates j

theorem coupled_plus (R S : Weights d) (J : Finset (Idx d)) (φ : Alphabet d)
    (j : Edge d) (f : Pair → ℝ) :
    coupled (R+S) J φ j f = coupled R J φ j f + coupled S J φ j f := by
  funext l x
  simp only [coupled,transfer,attach,totalOf,marked,script,Pi.add_apply,add_mul,sum_add_distrib]

theorem Minor.coupled (w : Minor M R) (ht : 0 < T) (r : Away J j) (φ : Alphabet d)
    (f : Probe B f₀) : InL2 T (Charges.coupled R J φ j f₀) :=
  (w.reserve r φ).mono fun _ v => (v.shield false).square f ht

def Movable (T : ℝ) (X : Family d) (M : ℝ) (J : Finset (Idx d)) (φ : Alphabet d)
    (j : Edge d) (f : Pair → ℝ) :=
  ∀ R, Minor M R → ∀ t, Same T X (read t (coupled R J φ j f)) (coupled R J φ j f)

theorem Invariant.relate (h : Invariant T X) (w : Minor M R)
    (r : Away J j) (f : Probe B f₀) (g : Probe C f₁)
    (a : Access f₀ f₁) (p : Movable T X M J φ j f₀) (q : Movable T X M J φ j f₁) :
    Same T X (coupled R J φ j f₀) (coupled R J φ j f₁) := by
  apply sectors w j (fun W => Same T X (coupled W J φ j f₀) (coupled W J φ j f₁))
  · intro t u W b c m y
    refine (p _ m t).symm.trans (Same.trans ?_ (q _ m t))
    have k := m.reserve r φ
    refine h.access (t:=t) (u:=u) (n:=2*J.card) (A:=line j) (D:=script W J φ) f g a m.nn ?_
      (k.mono fun l e => ⟨line_aligned _ _,e⟩)
    filter_upwards [k] with l v
    apply v.frame h.dim b c (line_aligned j l)
    intro i x e
    simp [script,y l i x.1 e]
  · intro V W m n p q
    rw [coupled_plus,coupled_plus]
    exact p.plus q h.square (m.coupled h.temp r φ f) (m.coupled h.temp r φ g)
      (n.coupled h.temp r φ f) (n.coupled h.temp r φ g)

end PureHeat.Charges
