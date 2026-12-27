module

public import Heat.KernelContinuity

/-! Exact naturality under a spatial cover and a change of clock origin. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply

open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

variable {p : Sites d → X}

def pull (p : Sites d → X) (c : Coeff X) := c ∘ projectPort p

omit [NeZero d] in
theorem project_node (hp : Cover b p) (e : Links (Sites d) d) (r : Bool) :
    projectPort p (node (wiring (axes d)) e r) = node (wiring b) (project p e) r := by
  simp only [projectPort,node_eq,hp.endpt]

omit [NeZero d] in
theorem project_avg (hp : Cover b p) (e : Links (Sites d) d) {c' : Coeff (Sites d)}
    (q : ∀ i, c' i = c (projectPort p i)) :
    average (wiring (axes d)) e c' = average (wiring b) (project p e) c := by
  have f (r) := q (node (wiring (axes d)) e r)
  simp_rw [project_node hp] at f
  exact congrArg ((1/2:ℝ)*·) (congrArg₂ (· + ·) (f false) (f true))

theorem project_visit (hp : Cover b p) (k : ℤ) (i : Port (Sites d)) :
    project p (visit (axes d) k i) = visit b k (projectPort p i) :=
  hp.edge ..

theorem cover_test (hp : Cover b p) (a : X → ℝ) (h : Fin d → ℝ) (c : Coeff X)
    (W : ℝ → ℝ) (t z : ℝ) (n : ℕ) (k : ℤ) (i : Port (Sites d)) :
    forecast (axes d) (fun x => a (p x) - z) h (pull p c) W (t-z) n k i =
    forecast b a h c W t n k (projectPort p i) := by
  induction n generalizing k i with
  | zero => rfl
  | succ n ih =>
    have te : tick (axes d) (fun x => a (p x) - z) k i = tick b a k (projectPort p i) - z := by
      unfold tick Lattice.center
      rw [← project_visit hp]
      simp only [phase,project,slot,sub_add_eq_add_sub]; rfl
    have dh : drive h (visit (axes d) k i) = drive h (visit b k (projectPort p i)) := by
      rw [← project_visit hp]
      rfl
    rw [advance,advance h c W t n b,te,sub_sub_sub_cancel_right,dh,project_avg hp _ (ih _),
      project_avg hp _ (c:=c) (c':=pull p c) (fun _ => rfl),project_visit hp]
    rfl

theorem jump_cover (hp : Cover b p) (a : X → ℝ) (h : Fin d → ℝ)
    (W : ℝ → ℝ) (t z : ℝ) (n : ℕ) (e : Links (Sites d) d) (m : ℤ) :
    jump (axes d) (fun x => a (p x) - z) h W e m (t-z) n =
    jump b a h W (project p e) m t n := by
  have g (r) := cover_test hp a h 0 W t z n (index e m + 1)
    (node (wiring (axes d)) e r)
  have y : pull p 0 = 0 := rfl
  simp only [project_node hp,y] at g
  exact congrArg (·/2) (congrArg₂ (· - ·) (g true) (g false))

theorem local_cover (hp : Cover b p) (a : X → ℝ) (x h : Fin d → ℝ)
    (t z : ℝ) (n : ℕ) (e : Links (Sites d) d) :
    localKernel (axes d) x h t n e (fun i => a (p i) - z) =
    localKernel b x h t n (project p e) a := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have g : phase d (fun i => a (p i)-z) e + (t+y) = phase d a (project p e) + (t+y)-z := by
    simp only [phase,project,slot,sub_add_eq_add_sub]; rfl
  rw [kernel,after,g,jump_cover hp]
  rfl

end PureHeat.Reply
