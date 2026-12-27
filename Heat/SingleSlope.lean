module

public import Heat.LabelProducts

/-! At most one translated copy of a given internal coordinate changes. -/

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

variable {r : ℝ}

theorem face_back (b : Bool) (p : safe (face b x)) : safe x := by
  cases b
  · exact turn_safe p
  · exact p

theorem Close.apart (p : Close e r (face b x) (face b y)) {f : Wire l} (h : f ≠ e)
    (c : Bool) : seed c f x = seed c f y := by
  have a := p.other f h
  have k := congrFun p.fresh f
  cases b <;> cases c <;> first | exact a | exact k

theorem Close.at_seed (p : Close e r (face b x) (face b y)) (c : Bool) :
    |seed c e x-seed c e y| ≤ r := by
  have h : 0 ≤ r := (abs_nonneg _).trans p.gap
  have a := p.gap
  have k := congrFun p.fresh e
  have t : |(face b x).2.1 e-(face b y).2.1 e| ≤ r := by rwa [k,sub_self,abs_zero]
  cases b <;> cases c <;> first | exact a | exact t

theorem single_slope (q : Close e r (face b x) (face b y)) (a : Tape d) (f : TapeFn) :
    (∑ i, |f.ev (reread a i x) - f.ev (reread a i y)|) ≤ f.slope * r := by
  have h : 0 ≤ r := (abs_nonneg _).trans q.gap
  have off (i : SitesOf l) (k : line a.2 l i ≠ e) :
      |f.ev (reread a i x)-f.ev (reread a i y)| = 0 := by
    rw [reread,reread,q.apart k,sub_self,abs_zero]
  by_cases m : ∃ i, line a.2 l i = e
  · obtain ⟨i,hi⟩ := m
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [reread,reread,hi]
      exact (f.diff _ _).trans (mul_le_mul_of_nonneg_left (q.at_seed _) f.nn)
    · intro k _ hk
      exact off _ fun g => hk ((line_aligned a.2 l).inj (g.trans hi.symm))
  · push Not at m
    rw [sum_eq_zero (fun i _ => off i (m i))]
    exact mul_nonneg f.nn h

theorem inject_tapes (U : Finset (Tape d)) :
    ∀ᶠ l in volumes d, ∀ i : SitesOf l,
      Set.InjOn (fun a : Tape d => (a.1,line a.2 l i)) (U : Set (Tape d)) := by
  filter_upwards [inject_sites (U.image (fun a => a.2.1))] with l p
  intro i a ha c hc k
  have m := Prod.mk.inj k
  have n : (PL.recenter l i a.2.1,a.2.2) = (PL.recenter l i c.2.1,c.2.2) := m.2
  have u := Prod.mk.inj n
  exact Prod.ext m.1 (Prod.ext (p i (mem_image_of_mem _ ha) (mem_image_of_mem _ hc) u.1) u.2)

end PureHeat.Charges
