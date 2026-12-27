module

public import Heat.BackAtom
public import Heat.EqualTag

/-! Raw tag covariances on both sides of one short matching. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {p : Bool} {j : Port X} {L D : ℤ}

omit [NeZero d] in
theorem pulse_value (hd : dimensions d) (ha : short b a)
    (q : center a e m ∈ Set.Ioc (t-eps) (t+eps)) (p : Bool) :
    fraction b a t (node (wiring b) e p) = G (t-center a e m) := by
  rw [fraction,shade_on (matching hd ha t) (show e ∈ inside a d t from ⟨m,q⟩),
    part,tone_eq (ha.spacing hd) G q,Lattice.center]

theorem skips (hd : dimensions d) (ha : short b a) (p : Bool)
    (hu : center a e m ≤ u) (hv : v ≤ center a e m + step) :
    idle (wiring b) (active (phase d a) u v) (node (wiring b) e p) := by
  rintro f ⟨r,hr⟩ q g
  have w (k) : tick b a k (node (wiring b) f q) = tick b a k (node (wiring b) e p) := by rw [g]
  have y := tick_node b a f r q
  rw [w] at y
  change u < center a f r ∧ center a f r ≤ v at hr
  have z := tick_node b a e m p
  rcases lt_trichotomy (index f r) (index e m) with a|a|a
  · linarith [tick_strict hd ha (node (wiring b) e p) a,step_pos]
  · rw [a] at y;linarith
  · linarith [tick_strict hd ha (node (wiring b) e p) a]

variable [Fintype X]
omit [NeZero d] in
theorem short_tag (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (l : u ≤ v) (r : v ≤ u+step) (i j : Port X) :
    tagTrace T b a u i v j = wash (wiring b) (active (phase d a) u v) (atom j) i := by
  obtain ⟨m,g⟩ := advancing hd ha ht u i u v le_rfl l r
  have hm := (ha.spacing hd).active_matching r
  rw [wash_unique hm m g,starts hd ha ht,wash_atom hm]


theorem near_pre (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (hv : t ≤ 2*eps) (q : center a e m ∈ Set.Ioc (-eps) eps)
    (p : Bool) (j : Port X) :
    tagTrace T b a eps (node (wiring b) e p) (t-eps) j =
      if t-eps < center a e m then average (wiring b) e (atom j)
      else atom (node (wiring b) e p) j := by
  have k : eps ≤ t-eps+step := by unfold eps step;linarith
  have w := (ha.spacing hd).active_matching k
  rw [tag_reverse hd ha ht,short_tag hd ha ht (by linarith) k,wash_atom w]
  split
  · rename_i r
    exact wash_on w (show e ∈ active (phase d a) (t-eps) eps from ⟨m,r,q.2⟩) _ p
  · rename_i r
    have v : eps ≤ center a e m + step := by
      have l := q.1
      unfold step eps at *
      linarith
    rw [wash_off (skips hd ha p (le_of_not_gt r) v)]
    simp [atom,eq_comm]

theorem near_post (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (hv : t ≤ 2*eps) (q : center a e m ∈ Set.Ioc (-eps) eps)
    (p : Bool) (j : Port X) :
    tagTrace T b a eps (node (wiring b) e p) (t+eps) j = atom (node (wiring b) e p) j := by
  have v : t+eps ≤ center a e m + step := by
    have l := q.1
    unfold step eps at *
    linarith
  rw [short_tag hd ha ht (by linarith) (v.trans (by linarith [q.2])),
    wash_off (skips hd ha p q.2 v)]
  simp [atom,eq_comm]

end PureHeat.Reply
