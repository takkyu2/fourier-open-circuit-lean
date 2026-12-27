module

public import Heat.ShortLag

/-! Exact overlap correction when the energy measurements share a collision. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {p : Bool} {j : Port X} {L D : ℤ}

variable [Fintype X]

theorem near_entry (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (hv : t ≤ 2*eps) (q : center a e m ∈ Set.Ioc (-eps) eps)
    (p : Bool) (j : Port X) :
    answer T b a eps t (node (wiring b) e p) j =
      atom (node (wiring b) e p) j -
        (1-G (t-center a e m))*(atom (node (wiring b) e p) j - average (wiring b) e (atom j)) := by
  rw [answer_eq hd ha ht,near_pre hd ha ht hy hv q,near_post hd ha ht hy hv q]
  split
  · rename_i u
    have v : center a e m ∈ Set.Ioc (t-eps) (t+eps) := ⟨u,by linarith [q.2]⟩
    by_cases f : fraction b a t j = G (t-center a e m)
    · rw [f];ring
    have y (r : Bool) : node (wiring b) e r ≠ j := by
      intro z
      exact f (z ▸ pulse_value hd ha v r)
    have y₁ : A (wiring b) e ≠ j := y false
    have y₂ : B (wiring b) e ≠ j := y true
    simp only [Stats.average,atom,y₁,y₂,(y p).symm,↓reduceIte]
    ring
  · rename_i u
    rw [G_right (by linarith : eps ≤ t-center a e m)]
    ring

theorem near_pair (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (hv : t ≤ 2*eps) (q : center a e m ∈ Set.Ioc (-eps) eps)
    (p : Bool) (c : Coeff X) :
    pairing c (answer T b a eps t (node (wiring b) e p)) =
      c (node (wiring b) e p) -
        (1-G (t-center a e m))*(c (node (wiring b) e p) - average (wiring b) e c) := by
  let i := node (wiring b) e p
  have w := matching hd ha 0
  have u : e ∈ inside a d 0 := ⟨m,by simpa only [zero_sub,zero_add,Lattice.center] using q⟩
  have g (j : Port X) : average (wiring b) e (atom j) =
      wash (wiring b) (inside a d 0) (atom i) j := by
    rw [wash_atom w,show i = node (wiring b) e p from rfl,wash_on w u]
  have z := wash_self w c (atom i)
  rw [pair_atom,show i = node (wiring b) e p from rfl,wash_on w u] at z
  have k := pair_atom (node (wiring b) e p) c
  rw [← z,← k]
  unfold pairing
  rw [mul_sub,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [near_entry hd ha ht hy hv q,g];ring


def taggedFrom (b : Moves X d) (a : X → ℝ) (c : Coeff X) (t : ℝ) (n : ℕ)
    (i : Port X) (k : ℤ) :=
  forecast b a 0 c g t n k i -
    (1-G (t-tick b a (k-1) i))*(c i - average (wiring b) (visit b (k-1) i) c)

theorem after_tag (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (q : center a e m ∈ Set.Ioc (-eps) eps)
    (p : Bool) (c : Coeff X) (k : t+2*eps ≤ n*step) :
    pairing c (answer T b a eps t (node (wiring b) e p)) =
      taggedFrom b a c t n (node (wiring b) e p) (index e m+1) := by
  rw [taggedFrom,add_sub_cancel_right,tick_node,at_node]
  rcases le_total t (2*eps) with h|h
  · have y : t+eps ≤ tick b a (index e m+1) (node (wiring b) e p) := by
      have u := tick_strict hd ha (node (wiring b) e p) (by omega : index e m < index e m+1)
      rw [tick_node] at u
      have z := q.1
      unfold eps step at *
      linarith
    rw [near_pair hd ha ht hy h q,forecast_off hd ha (fun _ r => g_off (.inl r)) _ _ y]
  · have v : eps ≤ t-center a e m := by linarith [q.2]
    rw [G_right v,sub_self,zero_mul,sub_zero,
      tag_energy hd ha ht c (by linarith) (by linarith [eps_pos] : t+eps ≤ eps+n*step),backTest,
      (current_visit hd ha q (by norm_num [step,eps]) p).2]

end PureHeat.Reply
