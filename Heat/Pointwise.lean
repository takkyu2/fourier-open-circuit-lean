module

public import Heat.Marks
public import Heat.RotateMean

/-! A finite observation depends only on an eventually stable set of data. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {p : Bool} {j : Port X} {L D : ℤ}

variable {C : Size d → Coeff (Sites d)} {f : Coeff (Sites d)}

def Exact (C : Size d → Coeff (Sites d)) (f : Coeff (Sites d)) :=
  ∀ i, ∀ᶠ l in volumes d, C l i = f i

omit [NeZero d] in
theorem Exact.pair (p : Exact C f) (e : Links (Sites d) d) :
    ∀ᶠ l in volumes d, average (wiring (axes d)) e (C l) =
      average (wiring (axes d)) e f := by
  filter_upwards [p (A (wiring (axes d)) e),p (B (wiring (axes d)) e)] with l y z
  rw [Stats.average,Stats.average,y,z]

theorem Exact.future (p : Exact C f) (t : ℝ) (n : ℕ) (k : ℤ) (i : Port (Sites d)) :
    ∀ᶠ l in volumes d, ∀ a, forecast (axes d) a 0 (C l) g t n k i =
      forecast (axes d) a 0 f g t n k i := by
  induction n generalizing i k with
  | zero => exact (p i).mono fun _ h _ => h
  | succ n ih =>
    let e := visit (axes d) k i
    filter_upwards [p i,p.pair e,ih (k+1) (A (wiring (axes d)) e),
      ih (k+1) (B (wiring (axes d)) e)] with l z y x w a
    have r : average (wiring (axes d)) e (forecast (axes d) a 0 (C l) g t n (k+1)) =
        average (wiring (axes d)) e (forecast (axes d) a 0 f g t n (k+1)) := by
      rw [Stats.average,Stats.average,x,w]
    rw [advance,advance _ f,z,y,r]

theorem Exact.read (p : Exact C f) (t : ℝ) (n : ℕ) (i : Port (Sites d)) :
    ∀ᶠ l in volumes d, ∀ a, scatteringRead (axes d) a (C l) t n i =
      scatteringRead (axes d) a f t n i := by
  have v (k : ℤ) : ∀ᶠ l in volumes d, ∀ a, taggedFrom (axes d) a (C l) t n i k =
      taggedFrom (axes d) a f t n i k := by
    filter_upwards [p i,p.pair (visit (axes d) (k-1) i),p.future t n k i] with l z y x a
    rw [taggedFrom,taggedFrom,z,y,x]
  filter_upwards [(eventually_all_finset (Finset.Icc (-12:ℤ) 1)).mpr
    (fun k _ => v k)] with l u a
  exact sum_congr rfl fun k hk => by rw [u k hk]

end PureHeat.Reply
