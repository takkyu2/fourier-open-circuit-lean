module

public import Heat.Probe
public import Heat.Fractions

/-! Exact reversal of each equilibrium tagged physical response. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

open Band
variable [Fintype X] {T : ℝ} {i j : Port X}

abbrev thermal (X : Type*) (d : ℕ) (T : ℝ) := eqLaw X (Links X d) T

def tagTrace (T : ℝ) (b : Moves X d) (a : X → ℝ) (u : ℝ) (i : Port X) :=
  trace (thermal X d T) (wiring b) (phase d a) u id (tag T i)

def answer (T : ℝ) (b : Moves X d) (a : X → ℝ) (u t : ℝ) (i j : Port X) :=
  cov (thermal X d T) (tag T i) (observing b a u t j)

omit [Fintype X] in
theorem starts (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u : ℝ) (i : Port X) :
    tagTrace T b a u i u = atom i := by
  rw [tagTrace,trace_initial _ (ha.spacing hd)]
  exact funext fun j => tag_cov hT i j

theorem advancing (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u : ℝ) (i : Port X) :
    Solves b a u (tagTrace T b a u i) := by
  have := prob_eq X (Links X d) hT
  exact (stage_tag hT i).evolves (ha.spacing hd) u

omit [Fintype X] in
theorem washed (hd : dimensions d) (ha : short b a) (hq : Solves b a u q) (h : u ≤ t-eps) :
    q (t+eps) = wash (wiring b) (inside a d t) (q (t-eps)) := by
  obtain ⟨m,g⟩ := hq (t-eps) (t+eps) h (by linarith [eps_pos]) (eps_step t)
  exact wash_unique (matching hd ha t) m g

theorem raw_lp (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u t : ℝ) (i : Port X) :
    MemLp (fun z => value i (mesh b a u t z)) 2 (thermal X d T) :=
  (port_L2 (t:=fun _ => T) (fun _ => hT) i.1 i.2).comp_measurePreserving
    ((ha.spacing hd).mp hT u t)

theorem observed_lp (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u t : ℝ) (i : Port X) :
    MemLp (observing b a u t i) 2 (thermal X d T) := by
  rw [funext (observed hd ha u t i)]
  exact ((raw_lp hd ha hT u (t-eps) i).const_mul _).add ((raw_lp hd ha hT u (t+eps) i).const_mul _)

theorem observed_mean (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u t : ℝ) (i : Port X) :
    avg (thermal X d T) (observing b a u t i) = T := by
  have := prob_eq X (Links X d) hT
  have k (v) : avg (thermal X d T) (fun z => value i (mesh b a u v z)) = T :=
    (expect_push ((ha.spacing hd).mp hT u v) (value_meas i)).trans (port_mean (fun _ => hT) i.1 i.2)
  rw [funext (observed hd ha u t i),
    avg_add ((raw_lp hd ha hT u (t-eps) i).const_mul _) ((raw_lp hd ha hT u (t+eps) i).const_mul _),
    avg_scale,avg_scale,k,k]
  ring

theorem answer_eq (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u t : ℝ) (i j : Port X) :
    answer T b a u t i j = (1-fraction b a t j)*tagTrace T b a u i (t-eps) j +
      fraction b a t j*tagTrace T b a u i (t+eps) j := by
  have := prob_eq X (Links X d) hT
  rw [answer,funext (observed hd ha u t j),
    cov_add_right (tag_lp hT i) ((raw_lp hd ha hT u (t-eps) j).const_mul _)
      ((raw_lp hd ha hT u (t+eps) j).const_mul _),cov_mul_right,cov_mul_right]
  rfl

def damp (b : Moves X d) (a : X → ℝ) (t : ℝ) :=
  partialAvg (wiring b) (inside a d t) (fraction b a t)

theorem answer_forward (hd : dimensions d) (ha : short b a) (hT : 0 < T) (h : u ≤ t-eps)
    (i : Port X) (c : Coeff X) :
    pairing c (answer T b a u t i) =
      pairing (damp b a t c) (tagTrace T b a u i (t-eps)) := by
  have k : answer T b a u t i = damp b a t (tagTrace T b a u i (t-eps)) := by
    ext j
    rw [answer_eq hd ha hT,washed hd ha (advancing hd ha hT u i) h]
    rfl
  rw [k]
  exact partial_self (matching hd ha t) (same_shade (matching hd ha t) _) c _

theorem reverse_answer (hd : dimensions d) (ha : short b a) (hT : 0 < T) (h : u ≤ t-eps)
    (i : Port X) (c : Coeff X) :
    ∃ v p, Solves b (reverseHeights d a) v p ∧ p v = damp b a t c ∧
      pairing c (answer T b a u t i) = p (v+(t-eps-u)) i := by
  obtain ⟨v,p,hp,f,s⟩ := quiet_pair hd ha (advancing hd ha hT u i) h (damp b a t c)
    (fun v => evolution hd (reverse_short ha) v _)
  exact ⟨v,p,hp,f,by rw [answer_forward hd ha hT h,s,starts hd ha hT,pair_atom]⟩

end PureHeat.Response
