module

public import Heat.Equilibrium

/-! Absolute times and incoming data of the actual deterministic returns. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Clock

open Gate Wiring Classical
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ} {e : E} {t u v : ℝ}

/- `Clock.route` is defined in Heat.Specification.
From time t to time u, on sections just after any identification at the endpoints. -/

theorem Spaced.route_self (hs : Spaced w a) (t : ℝ) (s : Config X E) :
    route w a t t s = s := by rw [route, sub_self,sectionAt,hs.zero]

theorem Spaced.via (hs : Spaced w a) (t u v : ℝ) (s : Config X E) :
    route w a u v (route w a t u s) = route w a t v s := by
  have h := hs.sections t (u-t) (v-u) s
  rw [add_sub_cancel,show u-t+(v-u) = v-t by ring] at h
  exact h.symm

theorem Spaced.mp [Countable X] [Countable E] (hs : Spaced w a) {T : ℝ} (ht : 0 < T) (t u : ℝ) :
    MeasurePreserving (route w a t u) (Circuit.eqLaw X E T) (Circuit.eqLaw X E T) :=
  Product.time_preserving ht hs _ _

theorem byIntervals (P : ℝ → ℝ → Prop) (sm : ∀ t u, t ≤ u → u ≤ t+step → P t u)
    (add : ∀ t u v, t ≤ u → u ≤ v → P t u → P u v → P t v)
    (h : t ≤ u) : P t u := by
  have hg (d) (hd : 0 ≤ d) : ∀ r, P r (r+d) := by
    refine generate_pos (fun t => ∀ r, P r (r+t)) ?_ ?_ d hd
    · intro v hv r; exact sm _ _ (by linarith [hv.1]) (by linarith [hv.2])
    · intro u v hu hv h1 h2 t
      rw [← add_assoc]
      exact add _ _ _ (by linarith) (by linarith) (h1 t) (h2 _)
  simpa using hg (u-t) (sub_nonneg.mpr h) t

theorem mem_returns (m : ℤ) : m ∈ returns a e t u ↔ a e + m ∈ Set.Ioc t u := by
  simp only [returns,mem_Ioc,Int.floor_lt,Int.le_floor,Set.mem_Ioc]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem active_eq (a : E → ℝ) (t u : ℝ) : active a t u = hit a t (u-t) := by
  unfold hit; rw [add_sub_cancel]; rfl

theorem Spaced.active_matching (hs : Spaced w a) (h : u ≤ t + step) : w.Matching (active a t u) := by
  rw [active_eq]; exact hs.matching _ (by linarith)

theorem Spaced.run (hs : Spaced w a) (h : t ≤ u) (h' : u ≤ t+step) :
    route w a t u = w.update (active a t u) scatter := by
  ext1 s
  rw [active_eq,route,sectionAt,hs.small (u := u-t) ⟨by linarith,by linarith⟩]; rfl

theorem returns_split (a : E → ℝ) (e : E) (h : t ≤ u) (k : u ≤ v) :
    returns a e t v = returns a e t u ∪ returns a e u v ∧
    Disjoint (returns a e t u) (returns a e u v) := by
  constructor
  · ext m
    simp only [mem_returns,mem_union,Set.mem_Ioc]
    constructor
    · intro ⟨b,c⟩
      by_cases f : a e + m ≤ u
      · exact .inl ⟨b,f⟩
      · exact .inr ⟨lt_of_not_ge f,c⟩
    · rintro (⟨b,c⟩|⟨b,c⟩) <;> constructor <;> linarith
  · apply Finset.disjoint_left.mpr
    intro m hm hk
    exact (mem_returns m |>.mp hk).1.not_ge (mem_returns m |>.mp hm).2

theorem returns_count (a : E → ℝ) (e : E) (h : t ≤ u) :
    ((returns a e t u).card : ℝ) = ⌊u-a e⌋ - (⌊t-a e⌋ : ℝ) := by
  have b := Int.floor_mono (show t-a e ≤ u-a e by linarith)
  rw [returns,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr b),Int.cast_sub]

theorem returns_error (a : E → ℝ) (e : E) (h : t ≤ u) :
    |((returns a e t u).card : ℝ) - (u-t)| ≤ 1 := by
  rw [returns_count a e h,abs_le]
  constructor <;> linarith [Int.floor_le (t-a e),Int.lt_floor_add_one (t-a e),
    Int.floor_le (u-a e),Int.lt_floor_add_one (u-a e)]

theorem Spaced.unique (hs : Spaced w a) {m n : ℤ} (h : u ≤ t + step)
    (hm : a e + m ∈ Set.Ioc t u) (hn : a e + n ∈ Set.Ioc t u) : m = n := by
  apply (hs e e (.inl rfl) m n _).2
  rw [abs_le]; constructor <;> linarith [hm.1,hm.2,hn.1,hn.2]

theorem Spaced.input_via (hs : Spaced w a) (t u : ℝ) (e : E) (m : ℤ) (s : Config X E) :
    input w a u e m (route w a t u s) = input w a t e m s := by
  rw [input,input,hs.via]

theorem Spaced.read (hs : Spaced w a) {m : ℤ} (h : t < a e + m) (h' : a e + m ≤ t+step)
    (s : Config X E) : input w a t e m s = w.get s e := by
  let v := a e + m - step
  have hv : v ≤ t := by dsimp [v]; linarith
  have hv' : t ≤ v+step := by dsimp [v]; linarith
  let S := active a v t
  have hm : w.Matching (S ∪ {e}) := by
    refine (hs.active_matching (t := v) (u := a e + m) (by dsimp [v]; linarith)).mono ?_
    rintro f (⟨n,hn,hn'⟩|he)
    · exact ⟨n,hn,hn'.trans h.le⟩
    · obtain rfl : f = e := he
      exact ⟨m,by dsimp [v]; linarith [step_pos],le_rfl⟩
  have hd : Disjoint S {e} := by
    apply Set.disjoint_singleton_right.mpr
    rintro ⟨n,hn⟩
    have mn := hs.unique (t := v) (u := a e+m) (e := e) (by dsimp [v]; linarith)
      (m := m) (n := n) ⟨by dsimp [v]; linarith [step_pos],le_rfl⟩ ⟨hn.1,hn.2.trans h.le⟩
    subst n
    exact h.not_ge hn.2
  have rr := hs.via t v t s
  rw [hs.route_self,hs.run hv hv'] at rr
  exact (hm.other hd (route w a t v s) scatter (Set.mem_singleton e)).symm.trans
    (congrArg (fun z => w.get z e) rr)

theorem Spaced.after (hs : Spaced w a) {m : ℤ} (h : a e + m ≤ t) (h' : t < a e + m + step)
    (s : Config X E) : w.get s e = scatter (input w a t e m s) := by
  let v := (t + (a e + m) - step) / 2
  have hv : v < a e + m := by dsimp [v]; linarith
  have hv' : t ≤ v + step := by dsimp [v]; linarith
  have he : e ∈ active a v t := ⟨m,hv,h⟩
  have f := (hs.active_matching hv').get_update (route w a t v s) scatter he
  rw [← hs.run (hv.le.trans h) hv',hs.via,hs.route_self,
    ← hs.read hv (h.trans hv') (route w a t v s),hs.input_via] at f
  exact f

def events (a : E → ℝ) [Fintype E] (t u : ℝ) : Finset E :=
  univ.filter (· ∈ active a t u)

@[simp] theorem mem_events [Fintype E] : e ∈ events a t u ↔ e ∈ active a t u := by
  simp [events]

@[simp] theorem events_set [Fintype E] : (↑(events a t u) : Set E) = active a t u := by
  ext; simp

def onWire (w : Wiring X E) (a : E → ℝ) (F : E → Gate.State → ℝ) (t u : ℝ)
    (e : E) (s : Config X E) : ℝ := ∑ m ∈ returns a e t u, F e (input w a t e m s)

def total [Fintype E] (w : Wiring X E) (a : E → ℝ) (F : E → Gate.State → ℝ)
    (t u : ℝ) (s : Config X E) : ℝ := ∑ e, onWire w a F t u e s

theorem Spaced.wire_add (hs : Spaced w a) (F : E → Gate.State → ℝ)
    (h : t ≤ u) (k : u ≤ v) (e : E) (s : Config X E) :
    onWire w a F t v e s =
      onWire w a F t u e s + onWire w a F u v e (route w a t u s) := by
  obtain ⟨p,q⟩ := returns_split a e h k
  simp only [onWire,p,sum_union q,hs.input_via]

theorem Spaced.wire_small (hs : Spaced w a) (F : E → Gate.State → ℝ)
    (h : u ≤ t+step) (e : E) (s : Config X E) :
    onWire w a F t u e s = if e ∈ active a t u then F e (w.get s e) else 0 := by
  unfold onWire
  split
  · next he =>
      obtain ⟨m,hm⟩ := he
      rw [sum_eq_single_of_mem m ((mem_returns _).mpr hm),hs.read hm.1 (hm.2.trans h)]
      exact fun n hn ne => (ne (hs.unique h ((mem_returns _).mp hn) hm)).elim
  · next he =>
      exact sum_eq_zero fun n hn => (he ⟨n,(mem_returns _).mp hn⟩).elim

variable [Fintype E]

theorem Spaced.total_add (hs : Spaced w a) (F : E → Gate.State → ℝ)
    (h : t ≤ u) (k : u ≤ v) (s : Config X E) :
    total w a F t v s = total w a F t u s + total w a F u v (route w a t u s) := by
  simp only [total,hs.wire_add F h k,sum_add_distrib]

theorem Spaced.total_small (hs : Spaced w a) (F : E → Gate.State → ℝ)
    (h : u ≤ t+step) (s : Config X E) :
    total w a F t u s = ∑ e ∈ events a t u, F e (w.get s e) := by
  simp only [total,hs.wire_small F h,events,sum_filter]

theorem Spaced.total_meas (hs : Spaced w a) {F : E → Gate.State → ℝ}
    (h : ∀ e, Measurable (F e)) (t u : ℝ) : Measurable (total w a F t u) := by
  unfold total onWire input route
  exact Finset.measurable_fun_sum _ fun e _ => Finset.measurable_fun_sum _ fun m _ =>
    (h e).comp ((w.measurable_get e).comp (hs.meas _ _))

end PureHeat.Clock
