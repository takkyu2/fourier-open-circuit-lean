module

public import Heat.Flank

/-! The difference of two measurements is the difference of two centered tests. -/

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

/-- A matching of length at most 1/8, with a specified choice of a gate at each translate. -/
structure Frame (t u : ℝ) (E : ColumnAt l) (M : ℝ) (n : ℕ) (W : Window l) : Prop where
  left : t ≤ u
  right : u ≤ t+step
  inj : Function.Injective E
  before : Shield false E M n W
  after : Shield true E M n (fun i x => W i (slide u t x))
  absent : ∀ i x, E i ∉ hits x.1 t u → W i x = 0

theorem at_gate (hd : dimensions d) (h : t ≤ u) (k : u ≤ t+step) {z : Env l} {e : Wire l}
    (he : e ∈ hits z t u) (x : Gas l) :
    look e (path t u z x) = scatter (look e x) := by
  have p := z.1.2.spacing hd
  unfold look path mesh
  rw [p.run h k]
  exact (p.active_matching k).get_update _ _ he

theorem Frame.difference (h : Frame t u E M n W) (hd : dimensions d) (P : State → ℝ)
    (f g : Pair → ℝ) (x : Box l) :
    attach E W f x - attach E (fun i z => W i (slide u t z)) g (slide t u x) =
      totalOf (marked E (fun i z => W i (slide u t z)) (rightError P g)) (slide t u x) -
        totalOf (marked E W (leftError P f)) x := by
  simp only [totalOf,attach,marked,leftError,rightError,slide_via hd,slide_self hd]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : E i ∈ hits x.1 t u
  · simp only [slide,at_gate hd h.left h.right e,undo]
    ring
  · simp [h.absent i x e]

theorem Same.of_errors {U V : Family d} (h : Invariant T X)
    (a : Invisible T X U) (b : Invisible T X V)
    (e : ∀ᶠ l in volumes d, Square T (Y l) ∧ Square T (Z l) ∧ Square T (U l) ∧
      Square T (V l) ∧ ∀ x, Y l x-Z l x = U l x-V l x) :
    Same T X Y Z := by
  unfold Invisible at *
  have g := a.sub b
  rw [sub_zero] at g
  refine g.congr' ?_
  filter_upwards [h.square,e] with l f p
  obtain ⟨q,r,s,t,y⟩ := p
  simp only [innerV,← sub_div,← cov_sub_right f.lp s.lp t.lp,← cov_sub_right f.lp q.lp r.lp]
  simp_rw [y]


def transfer (A : ColumnFamily d) (D : Panel d) (f : Pair → ℝ) : Family d :=
  fun l => attach (A l) (D l) f

def observe (t u : ℝ) (D : Panel d) : Panel d :=
  fun l i x => D l i (slide t u x)

theorem Invariant.link (h : Invariant T X) {A : ColumnFamily d} {D : Panel d}
    (m : 0 ≤ M) (p : ∀ᶠ l in volumes d, Frame t u (A l) M n (D l))
    (f : Probe B f₀) (g : Probe C f₁) (r : Link f₀ f₁ L P) :
    Same T X (read t (transfer A D f₀))
      (read u (transfer A (observe u t D) f₁)) := by
  let U : Panel d := fun l => marked (A l) (observe u t D l) (rightError P f₁)
  let V : Panel d := fun l => marked (A l) (D l) (leftError P f₀)
  have a : ∀ᶠ l in volumes d, Reject true (M*(|L|+C)) (((n+1:ℕ):ℝ)*(2*(M*(|L|+C)))) (U l) :=
    p.mono fun _ k => k.after.outgoing k.inj r g
  have b : ∀ᶠ l in volumes d, Reject false (M*(|L|+B)) (((n+1:ℕ):ℝ)*(2*(M*(|L|+B)))) (V l) :=
    p.mono fun _ k => k.before.incoming k.inj r f
  have i := f.nonneg
  have j := g.nonneg
  refine Same.of_errors h (h.erase (by positivity) (by positivity) a u)
    (h.erase (by positivity) (by positivity) b t) ?_
  filter_upwards [p,a,b] with l k hu hv
  have v := slide_mp h.dim h.temp l 0 t
  have w := slide_mp h.dim h.temp l 0 u
  refine ⟨(k.before.square f h.temp).pull v,(k.after.square g h.temp).pull w,
    (hu.square h.temp).pull w,(hv.square h.temp).pull v,fun x => ?_⟩
  have eq := k.difference h.dim P f₀ f₁ (slide 0 t x)
  rw [slide_via h.dim] at eq
  exact eq

theorem Invariant.test (h : Invariant T X) {A : ColumnFamily d} {D : Panel d}
    (m : 0 ≤ M) (p : ∀ᶠ l in volumes d, Frame t u (A l) M n (D l))
    (f : Probe B f₀) (g : Probe C f₁) (r : Link f₀ f₁ L P) :
    Same T X (read t (transfer A D f₀)) (read t (transfer A D f₁)) :=
  (h.link m p f g r).trans (h.link m p g g (identity_link g)).symm

end PureHeat.Charges
