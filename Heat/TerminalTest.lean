module

public import Heat.BackTest

/-! Terminal coefficients for a band of partially completed collisions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

def multiplier (h : Fin d → ℝ) (a : X → ℝ) (t : ℝ) (e : Links X d) :=
  drive h e * tone (phase d a) g t e

def force (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t : ℝ) (i : Port X) :=
  dir i.1 * shade (wiring b) (inside a d t) (multiplier h a t) i / 2

theorem finish (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (c : Coeff X) (t : ℝ) (k : t+eps ≤ t-eps+n*step) :
    backTest hd ha h c t n (t-eps) = damp b a t c + force b a h t := by
  ext i
  rw [Pi.add_apply,damp,partialAvg,force]
  have hm := matching hd ha t
  rcases port_cases (wiring b) (inside a d t) i with hi|⟨e,he,p,rfl⟩
  · have q := idle_tick _ hi (upcoming hd ha (t-eps) i)
    rw [backTest,forecast_off hd ha g_left h c q.le,wash_off hi,shade_off hi]
    ring
  obtain ⟨m,hx⟩ := he
  have z (r) :
      forecast b a h c g t n (index e m+1) (node (wiring b) e r) = c (node (wiring b) e r) := by
    apply forecast_off hd ha g_left
    have g₀ := tick_strict hd ha (node (wiring b) e r) (by omega : index e m < index e m + 1)
    rw [tick_node] at g₀
    change center a e m ∈ Set.Ioc _ _ at hx
    linarith [hx.1,eps_step t]
  have he : e ∈ inside a d t := ⟨m,hx⟩
  rw [next_test hd ha h c k,(current_visit hd ha (m:=m) hx (eps_step t) p).1,advance,
    at_node,tick_node,avg_eq z,wash_on hm he,shade_on hm he,multiplier,
    tone_eq (ha.spacing hd) g hx,fraction,shade_on hm he,part,tone_eq (ha.spacing hd) G hx,Lattice.center]
  ring


variable [Fintype X]

omit [NeZero d] in
theorem force_sum (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (c : Coeff X) (t : ℝ) (p : Bool) :
    ∑ i, force b a h t (p,i) * c (p,i) =
      ∑ e, dir p * multiplier h a t e / 2 * c (node (wiring b) e p) := by
  let S := events (phase d a) (t-eps) (t+eps)
  have s : (↑S : Set _) = inside a d t := events_set ..
  have hm := matching hd ha t
  have m : Set.InjOn (endAt b p) (↑S) := by
    rw [s]
    cases p
    · exact hm.1
    · exact hm.2
  have idle₀ (i : X) (hi : ¬Wiring.onPort (endAt b p) (↑S) i) :
      idle (wiring b) (inside a d t) (p,i) := by
    rw [s] at hi
    intro e he r hr
    rw [node_eq,Prod.mk.injEq] at hr
    exact hi ⟨e,he,hr.1 ▸ hr.2⟩
  rw [byPorts m (g:=fun i => force b a h t (p,i)*c (p,i)) (fun i hi => by
    rw [force,shade_off (idle₀ i hi)];ring)]
  refine Eq.trans ?_ (sum_subset (subset_univ S) ?_)
  · refine sum_congr rfl (fun e he => ?_)
    have k : e ∈ inside a d t := mem_events.mp he
    have u := shade_on hm k (multiplier h a t) p
    rw [node_eq] at u
    rw [node_eq,force,u]
  · intro e _ he
    rw [multiplier,tone_off g (fun h => he (mem_events.mpr h))]
    ring

end PureHeat.Reply
