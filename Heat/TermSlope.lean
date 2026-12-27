module

public import Heat.SingleSlope

/-! A uniform single-coordinate Lipschitz estimate for the translated sum. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {D H : Panel d} {P Q : Finset (Idx d)} {U : Finset (Tape d)}
  {a c : Idx d} {R S : Weights d} {φ : Alphabet d} {b : Bool} {e : Wire l}

namespace Term

theorem term_meas (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) (i : SitesOf l) : Measurable (p.term J P U l i) :=
  ((p.env_bounded J).script_meas P p.letters i).mul
    (Finset.measurable_fun_prod _ fun a _ =>
      (p.internal a).meas.comp ((seed_meas _ _).comp measurable_snd))

theorem term_insert (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    {a : Tape d} (u : a ∉ U) (i : SitesOf l) (x : Box l) :
    p.term J P (insert a U) l i x =
      p.term J P U l i x * (p.internal a).ev (reread a i x.2) := by
  rw [term,prod_insert u,term]; ring

theorem term_bd (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) (i : SitesOf l) (x : Box l) (hx : safe x.2) :
    |p.term J P U l i x| ≤ 1 := by
  induction U using Finset.induction_on with
  | empty =>
    rw [term,prod_empty,mul_one];exact (p.env_bounded J).script_bound _ _ _ _ hx
  | @insert a U h ih =>
    rw [p.term_insert J P h]
    exact prod_small ih ((p.internal a).bd _)

def slopes (p : Term d) (U : Finset (Tape d)) := ∑ a ∈ U, (p.internal a).slope

theorem slopes_nn (p : Term d) (U : Finset (Tape d)) :
    0 ≤ p.slopes U := sum_nonneg fun _ _ => TapeFn.nn _

theorem variation (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) (z : Env l) {r : ℝ} (q : Close e r (face b x) (face b y)) :
    (∑ i, |p.term J P U l i (z,x) - p.term J P U l i (z,y)|) ≤ p.slopes U * r := by
  induction U using Finset.induction_on with
  | empty =>
    have g : x.1 = y.1 := by cases b <;> exact q.p
    simp [term,script,jot,value,g,slopes]
  | @insert a U u ih =>
    rw [slopes,sum_insert u,add_comm,add_mul]
    refine le_trans ?_ (add_le_add ih (single_slope q a (p.internal a)))
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [p.term_insert J P u,p.term_insert J P u]
    exact prod_shift ((p.internal a).bd _) (p.term_bd _ _ _ i (z,y) (face_back b q.second))

theorem tame (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) (l : Size d) :
    Tame (p.slopes U) (total (p.term J P U) l) := by
  intro z b e x y r q
  unfold fiber total totalOf
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (p.variation J P U z q)

end Term

end PureHeat.Charges
