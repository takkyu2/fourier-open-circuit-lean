module

public import Heat.LocalDispersal

/-! A local gradient coefficient can be replaced by its equilibrium mean. -/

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

theorem Same.of_minus (p : Invisible T X (Y-Z)) (x : InL2 T X) (y : InL2 T Y) (z : InL2 T Z) :
    Same T X Y Z := by
  unfold Invisible at p
  refine p.congr' ?_
  filter_upwards [x,y,z] with l a b c
  change innerV T (X l) (fun r => Y l r - Z l r) = _
  rw [innerV,cov_sub_right a.lp b.lp c.lp,sub_div]
  rfl

theorem Same.diff (p : Same T X Y Z) (x : InL2 T X) (y : InL2 T Y) (z : InL2 T Z) :
    Invisible T X (Y-Z) := by
  unfold Same at p
  refine p.congr' ?_
  filter_upwards [x,y,z] with l a b c
  change _ = innerV T (X l) (fun r => Y l r - Z l r)
  rw [innerV,innerV,innerV,cov_sub_right a.lp b.lp c.lp,sub_div]

theorem Invisible.plus (p : Invisible T X Y) (q : Invisible T X Z)
    (x : InL2 T X) (y : InL2 T Y) (z : InL2 T Z) :
    Invisible T X (Y+Z) := by
  unfold Invisible at *
  have r := p.add q
  rw [add_zero] at r
  refine r.congr' ?_
  filter_upwards [x,y,z] with l a b c
  change _ = innerV T (X l) (fun r => Y l r + Z l r)
  rw [innerV,innerV,innerV,cov_add_right a.lp b.lp c.lp,add_div]

theorem simple_sub (R S : Weights d) (a : Idx d) (f : ℝ → ℝ) :
    simple (R-S) a f = simple R a f - simple S a f := by
  funext l x
  simp only [simple,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem Invariant.average_gradient (h : Invariant T X) (F : PL.LocalGradient d)
    (g : Centered T v) (a : Idx d) :
    Same T X (Charges.simple (rooted F) a v.eval) (Charges.simple (flat F.avgAt) a v.eval) := by
  obtain ⟨_,m,q⟩ := local_minor F
  have z := h.disperse (m.minus q) (local_disperses h.dim F) g a
  rw [simple_sub] at z
  exact Same.of_minus z h.square (m.simple h.temp a v) (q.simple h.temp a v)

end PureHeat.Charges
