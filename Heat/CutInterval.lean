module

public import Heat.HeatRead

/-! Choose the unique incident port for an integrated microscopic flux on a short interval. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

open Charges (Sector actualLaw Actual)


variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

open Stats
variable {f h : Notice d}

section
variable {X : Type} {B : Moves X d} {A : X → ℝ} {E : Links X d}

def visits (a : X → ℝ) (t u : ℝ) := active (phase d a) (t-eps) (u+eps)

theorem skipped (h : t ≤ r) (k : r ≤ u) (e : E ∉ visits A t u) (z : PhaseSpace X d) :
    current (wiring B) (phase d A) E r z = 0 := by
  unfold current train
  apply sum_eq_zero
  intro n hn
  have q := (mem_returns _).mp hn
  exact (e ⟨n,lt_of_le_of_lt (show t-eps ≤ r-eps by linarith) q.1,
    q.2.trans (show r+eps ≤ u+eps by linarith)⟩).elim

theorem transmitted (hd : dimensions d) (ha : short B A) (h : t ≤ r) (k : r ≤ u)
    (s : u+eps ≤ t-eps+step) (e : E ∈ visits A t u) (z : PhaseSpace X d) :
    current (wiring B) (phase d A) E r z = -Lattice.rate B A false E.1 r z := by
  have g := ha.sumAt_active hd s e false (F:=fun f => current (wiring B) (phase d A) f r z)
    (fun _ p => skipped h k p z)
  change sumAt B _ false E.1 = _ at g
  rw [Lattice.rate,g,orientation]
  simp

theorem short_amount (hd : dimensions d) (ha : short B A) (h : t ≤ u)
    (s : u+eps ≤ t-eps+step) (E : Links X d) (z : PhaseSpace X d) :
    (∫ r in t..u, current (wiring B) (phase d A) E r (mesh B A 0 r z)) =
      if E ∈ visits A t u then
        component B A false E.1 t (mesh B A 0 t z) - component B A false E.1 u (mesh B A 0 u z)
      else 0 := by
  split_ifs with p
  · rw [← neg_sub,← integral_rate hd ha,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le h]
    exact fun _ a => transmitted hd ha a.1 a.2 s p _
  rw [← intervalIntegral.integral_zero (a:=t) (b:=u)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le h]
  exact fun _ a => skipped a.1 a.2 p _

end


def selected (t u : ℝ) (e : Edge d) (f : Notice d) : Notice d := fun l i z =>
  if project (recenter l i) e ∈ visits z.1.1 t u then f l i z else 0

theorem Nearby.selected (p : Nearby T f) (t u : ℝ) (e : Edge d) :
    Nearby T (Spatial.selected t u e f) := by
  have m (l : Size d) (i : SitesOf l) : MeasurableSet {z : Sample (geometry l) |
      project (recenter l i) e ∈ visits z.1.1 t u} := by
    change MeasurableSet {z : Sample (geometry l) | ∃ n : ℤ,
      phase d z.1.1 (project (recenter l i) e) + n ∈ Set.Ioc (t-eps) (u+eps)}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n : ℤ =>
      ((phase_env (geometry l) _).add_const (n:ℝ)) measurableSet_Ioc
  refine ⟨fun l i => Measurable.ite (m l i) (p.meas l i) measurable_const,
    fun l i => (p.lp l i).indicator (m l i).nullMeasurableSet,?_,?_,?_⟩
  · intro x
    apply (p.bound x).controls
    intro o r z _
    unfold prepare see Spatial.selected
    split_ifs <;> simp
  · intro x
    filter_upwards [p.converges x,eventually_action x (t-eps) (u+eps)] with r h k z a
    obtain ⟨c,hc⟩ := h z a
    obtain ⟨P,hP⟩ := k e
    refine ⟨if P then c else 0,?_⟩
    have eq (o : Place d) : prepare (see (Spatial.selected t u e f)) o r z =
        if link o e ∈ active (zone o r) (t-eps) (u+eps)
          then prepare (see f) o r z else 0 := rfl
    by_cases b : P
    · rw [ite_eq_left b]
      apply hc.congr'
      filter_upwards [hP] with o v
      rw [eq,ite_eq_left (v.mpr b)]
    rw [ite_eq_right b]
    apply tendsto_const_nhds.congr'
    filter_upwards [hP] with o v
    rw [eq,ite_eq_right (fun w => b (v.mp w))]
  filter_upwards [p.near] with D h o y w a
  simp only [Spatial.selected,h o y w a]


theorem Nearby.minus (p : Nearby T f) (q : Nearby T h) :
    Nearby T (fun l i z => f l i z - h l i z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using p.plus (q.scale (-1))

def crossing (e : Edge d) (u : ℝ) : Notice d :=
  fun l i => amountAt (geometry l) (project (recenter l i) e) u

def increment (e : Edge d) (t u : ℝ) : Notice d :=
  fun l i z => crossing e u l i z - crossing e t l i z

theorem short_read (hd : dimensions d) (ht : 0 < T) (e : Edge d) (k : t ≤ u)
    (s : u+eps ≤ t-eps+step) : Nearby T (increment e t u) := by
  have h := ((near_unit hd ht t false e.1).minus
    (near_unit hd ht u false e.1)).selected t u e
  have p : increment e t u = selected t u e (fun l i z =>
      unitRead t false e.1 l i z - unitRead u false e.1 l i z) := by
    funext l i z
    let E := project (recenter l i) e
    have a (x y : ℝ) := (current_cont (z.1.2.spacing hd) E 0 z.2).intervalIntegrable
      (μ:=volume) x y
    unfold increment crossing amountAt Lattice.mesh
    rw [← intervalIntegral.integral_add_adjacent_intervals (a 0 t) (a t u),add_sub_cancel_left]
    exact short_amount hd z.1.2 k s E z.2
  rwa [p]

theorem join_read (p : Nearby T (increment e t u)) (q : Nearby T (increment e u s)) :
    Nearby T (increment e t s) := by
  unfold increment at *
  simpa only [sub_add_sub_cancel] using q.plus p

theorem near_increment (hd : dimensions d) (ht : 0 < T) (e : Edge d) (k : t ≤ u) :
    Nearby T (increment e t u) := by
  refine byIntervals (fun t u => Nearby T (increment e t u)) ?_
    (fun _ _ _ _ _ p q => join_read p q) k
  intro t u a b
  unfold step at b
  exact join_read (u:=(t+u)/2) (short_read hd ht e (by linarith)
    (by unfold step eps;linarith)) (short_read hd ht e (by linarith) (by unfold step eps;linarith))

theorem near_crossing (hd : dimensions d) (ht : 0 < T) (e : Edge d) (t : ℝ) :
    Nearby T (crossing e t) := by
  unfold crossing amountAt
  rcases le_total 0 t with k|k
  · have g := near_increment hd ht e k
    unfold increment crossing amountAt at g
    simpa only [intervalIntegral.integral_same,sub_zero] using g
  have g := (near_increment hd ht e k).scale (-1)
  unfold increment crossing amountAt at g
  simpa only [intervalIntegral.integral_same,zero_sub,neg_one_mul,neg_neg] using g

end PureHeat.Spatial
