module

public import Heat.Visit

/-! A finite continuous backward evaluation of energy and current tests. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

def dir (p : Bool) := if p then (-1 : ℝ) else 1

/-- Backward evaluation, starting at the indicated event on the port. The additive
term with 1-G treats the last partial collision in the physical energy. -/
def forecast (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (c : Coeff X)
    (W : ℝ → ℝ) (t : ℝ) : ℕ → ℤ → Coeff X
  | 0, _ => c
  | n+1, k => fun i =>
    let e := visit b k i
    let u := t - tick b a k i
    average (wiring b) e (forecast b a h c W t n (k+1))
      + (1-G u)*(c i - average (wiring b) e c)
      + dir i.1 * drive h e * W u / 2

def VanishLeft (W : ℝ → ℝ) : Prop := ∀ x ≤ -eps, W x = 0


omit [NeZero d] in
theorem avg_eq {f g : Coeff X} (p : ∀ r,
    f (node (wiring b) e r) = g (node (wiring b) e r)) :
    average (wiring b) e f = average (wiring b) e g :=
  congrArg ((1/2:ℝ)*·) (congrArg₂ (· + ·) (p false) (p true))


theorem advance (h : Fin d → ℝ) (c : Coeff X) (W : ℝ → ℝ) (t : ℝ) (n : ℕ)
    (b : Moves X d) (a : X → ℝ) (k : ℤ) (i : Port X) :
    forecast b a h c W t (n+1) k i =
      average (wiring b) (visit b k i) (forecast b a h c W t n (k+1))
      + (1-G (t-tick b a k i))*(c i - average (wiring b) (visit b k i) c)
      + dir i.1 * drive h (visit b k i) * W (t-tick b a k i) / 2 := by
  rw [forecast]

theorem forecast_off (hd : dimensions d) (ha : short b a) (hw : VanishLeft W) (h : Fin d → ℝ)
    (c : Coeff X) (l : t+eps ≤ tick b a k i) (n : ℕ) :
    forecast b a h c W t n k i = c i := by
  induction n generalizing k i with
  | zero => rfl
  | succ n ih =>
    have p (r) := ih (i:=node (wiring b) (visit b k i) r) (k:=k+1)
      (by linarith [tick_next hd ha i k r,step_pos])
    have q : t - tick b a k i ≤ -eps := by linarith
    rw [advance,avg_eq p,G_left q,hw _ q]
    ring

theorem forecast_depth (hd : dimensions d) (ha : short b a) (hw : VanishLeft W)
    (h : Fin d → ℝ) (c : Coeff X)
    (l : t+eps ≤ tick b a k i + n*step) :
    forecast b a h c W t (n+1) k i = forecast b a h c W t n k i := by
  induction n generalizing k i with
  | zero =>
    exact forecast_off hd ha hw h c (by simpa using l) _
  | succ n ih =>
    push_cast at l
    have p := avg_eq (b:=b) (e:=visit b k i) (fun r =>
      ih (i:=node (wiring b) (visit b k i) r) (k:=k+1)
        (by linarith [tick_next hd ha i k r]))
    rw [advance,p,advance h c W t n b a k i]

end PureHeat.Reply
