module

public import Heat.ResolventLetter

/-! One centered Laplace factor and separation of the product term. -/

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

def simple (R : Weights d) (a : Idx d) (f : ℝ → ℝ) : Family d :=
  fun l x => ∑ i, R l i x.1 * f (value (loc a l i) x.2)

def lone (R : Weights d) (T s : ℝ) (a : Idx d) := simple R a (deltaLap T s)

def vacant (d : ℕ) : Alphabet d := fun _ => blank

theorem as_point (R : Weights d) (a : Idx d) (v : Letter) :
    simple R a v.eval = pointed R ∅ (vacant d) a v := by
  funext l x
  simp [simple,pointed,word,total,totalOf,script,jot]

theorem Minor.simple (m : Minor M R) (ht : 0 < T) (a : Idx d) (v : Letter) :
    InL2 T (Charges.simple R a v.eval) := by
  rw [as_point];exact m.pointed ht _ _ _ _

theorem Minor.lone (m : Minor M R) (ht : 0 < T) (hs : 0 ≤ s) (a : Idx d) :
    InL2 T (Charges.lone R T s a) := m.simple ht a (fluctLap ht hs)

theorem Invariant.simple (h : Invariant T X) (m : Minor M R) (a c : Idx d) (v : Letter) :
    Same T X (Charges.simple R a v.eval) (Charges.simple R c v.eval) := by
  rw [as_point,as_point]
  exact h.move m _ _ (notMem_empty _) (notMem_empty _)

theorem Invariant.lone (h : Invariant T X) (m : Minor M R) (hs : 0 ≤ s) (a c : Idx d) :
    Same T X (Charges.lone R T s a) (Charges.lone R T s c) :=
  h.simple m a c (fluctLap h.temp hs)

theorem Invisible.mul (h : Invisible T X Y) (c : ℝ) : Invisible T X (c • Y) := by
  unfold Invisible at *
  have r := h.const_mul c
  rw [mul_zero] at r
  refine r.congr fun l => ?_
  simp only [innerV,cov,Pi.smul_apply,smul_eq_mul,mul_left_comm (X l _ ) c,integral_const_mul]
  ring

theorem away_nil (j : Edge d) : Away ∅ j := fun _ h => False.elim (notMem_empty _ h)

def jointTest (R : Weights d) (j : Edge d) (v w : Letter) :=
  coupled R ∅ (vacant d) j (duplex v w)

theorem Invariant.joint_zero (h : Invariant T X) (m : Minor M R) (j : Edge d)
    (p : Centered T v) (q : Centered T w) : Invisible T X (jointTest R j v w) := by
  rw [jointTest,two_word _ (away_nil j)]
  apply h.product_zero m (a:=left j) (c:=right j) (by simp) ?_ (by simp) ?_ (lr j)
  · rwa [Function.update_of_ne (lr j),Function.update_self]
  · rwa [Function.update_self]

end PureHeat.Charges
