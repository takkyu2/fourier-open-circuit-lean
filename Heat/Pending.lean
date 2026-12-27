module

public import Heat.PhysicalMean

/-! The exact open-edge time integral and both fractional endpoints. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R : ℝ}
  {z : PhaseSpace X d} {i : Port X}

variable {e : Links X d}

def segment (b : Moves X d) (a : X → ℝ) (t u : ℝ) :=
  trial (wiring b) (phase d a) t u (arrive b a t)

/-- Continuous physical heat crossing an oriented gate, starting at time zero. -/
def through (b : Moves X d) (a : X → ℝ) (t : ℝ) (e : Links X d) (z : PhaseSpace X d) :=
  ∫ v in (0:ℝ)..t, current (wiring b) (phase d a) e v (arrive b a v z)

/-- Heat still to be transferred in the currently active pulse. -/
def pending (b : Moves X d) (a : X → ℝ) (t : ℝ) (e : Links X d) (z : PhaseSpace X d) :=
  segment b a t (t+eps) e z -
    partialFlow (wiring b) (phase d a) e t (arrive b a t z)

theorem segment_add {v : ℝ} (hd : dimensions d) (ha : short b a) (ht : t ≤ u)
    (hu : u ≤ v) (e : Links X d) (z : PhaseSpace X d) :
    segment b a t v e z = segment b a t u e z + segment b a u v e z := by
  unfold segment trial arrive mesh
  rw [(ha.spacing hd).wire_add _ ht hu,(ha.spacing hd).via]

theorem through_split (hd : dimensions d) (ha : short b a) (ht : 0 ≤ t)
    (e : Links X d) (z : PhaseSpace X d) :
    through b a t e z = whole b a t e z + pending b a 0 e z - pending b a t e z := by
  have q := integral_edge (ha.spacing hd) e ht (arrive b a 0 z)
  have eq (v) := arriving hd ha 0 v z
  unfold mesh at eq
  simp only [eq] at q
  have f : through b a t e z = segment b a 0 t e z +
      (partialFlow (wiring b) (phase d a) e t (arrive b a t z) -
        partialFlow (wiring b) (phase d a) e 0 (arrive b a 0 z)) := q
  have h := segment_add hd ha ht (le_add_of_nonneg_right eps_pos.le) e z
  have k := segment_add hd ha eps_pos.le (le_add_of_nonneg_left ht) e z
  rw [f,pending,pending,zero_add]
  change _ = segment b a eps (eps+t) e z + _ - _
  rw [add_comm eps t]
  linarith

theorem pending_off (hd : dimensions d) (ha : short b a) (he : e ∉ inside a d t)
    (z : PhaseSpace X d) : pending b a t e z = 0 := by
  have hs := ha.spacing hd
  have h : e ∉ active (phase d a) t (t+eps) := by
    rintro ⟨m,g,r⟩
    exact he ⟨m,lt_trans (sub_lt_self _ eps_pos) g,r⟩
  have k : t+eps ≤ t+step := by linarith [eps_step t,eps_pos]
  rw [pending,segment,trial,hs.wire_small _ k,ite_eq_right h,partialFlow,Band.sample hs,tone_off dG he,
    zero_mul,sub_zero]

theorem pending_port (hd : dimensions d) (ha : short b a) (he : e ∈ inside a d t)
    (z : PhaseSpace X d) :
    pending b a t e z =
      seen b a t (A (wiring b) e) z - value (A (wiring b) e) (arrive b a (t+eps) z) := by
  have eq := balance_port hd ha false (endAt b false e)
    (show t ≤ t+eps by linarith [eps_pos]) (arrive b a t z)
  rw [arriving hd ha] at eq
  have q := ha.sumAt_active hd (eps_step t) he false (F:=fun f => pending b a t f z)
    (fun _ hf => pending_off hd ha hf z)
  change _ = component b a false (endAt b false e) t (arrive b a t z) -
    port false (endAt b false e) (arrive b a (t+eps) z)
  rw [← q,component]
  simp only [sumAt,pending,segment,trial,sum_sub_distrib,orientation,Bool.false_eq_true,ite_false]
    at eq ⊢
  linarith

end PureHeat.Lattice
