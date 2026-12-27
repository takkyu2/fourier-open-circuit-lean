module

public import Heat.LocalEnergy

/-! Convex interpolation between the two physical cuts of a band, including partial initial events. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Band Classical Gate

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u v : ℝ} {e : Links X d}
  {m : ℤ} {z : PhaseSpace X d}

def inside (a : X → ℝ) (d : ℕ) (t : ℝ) := active (phase d a) (t-eps) (t+eps)
def front (b : Moves X d) (a : X → ℝ) (t : ℝ) := mesh b a t (t-eps)
def back (b : Moves X d) (a : X → ℝ) (t : ℝ) := mesh b a t (t+eps)
def part (a : X → ℝ) (t : ℝ) (e : Links X d) := tone (phase d a) G t e

theorem part_range (hd : dimensions d) (ha : short b a) (t : ℝ) (e : Links X d) :
    part a t e ∈ Set.Icc (0:ℝ) 1 := by
  unfold part
  by_cases h : e ∈ inside a d t
  · obtain ⟨m,hm⟩ := h
    rw [tone_eq (ha.spacing hd) G hm]
    exact G_range _
  · rw [tone_off G h]; exact ⟨le_rfl,zero_le_one⟩

theorem side_band (hd : dimensions d) (ha : short b a) (he : e ∈ inside a d t) (side : Bool)
    (s : PhaseSpace X d) :
    component b a side (endAt b side e) t s =
      (1 - part a t e) * port side (endAt b side e) (front b a t s) +
      part a t e * port side (endAt b side e) (back b a t s) ∧
    rate b a side (endAt b side e) t s =
      tone (phase d a) g t e * (port side (endAt b side e) (back b a t s) -
      port side (endAt b side e) (front b a t s)) := by
  have hs := ha.spacing hd
  let w := wiring b
  let A := phase d a
  let p := front b a t s
  let i := endAt b side e
  have F (f : ℝ → ℝ) :
      sumAt b (fun g => train w A f g t t s) side i = tone A f t e * transfer w e p := by
    refine (ha.sumAt_active hd (eps_step t) he side ?_).trans (Band.sample hs f t e s)
    intro k hk
    rw [Band.sample hs,tone_off f hk,zero_mul]
  have lt : t-eps ≤ t := by linarith [eps_pos]
  have le : t ≤ t+eps := by linarith [eps_pos]
  have lb := le.trans (eps_step t)
  have sub : active A (t-eps) t ⊆ inside a d t :=
    fun _ ⟨n,h,k⟩ => ⟨n,h,k.trans le⟩
  have q : port side i (back b a t s) - port side i p = orientation side * transfer w e p := by
    have f := jump side _ _ (hs.active_matching (eps_step t)) he p
    rw [← hs.run (lt.trans le) (eps_step t)] at f
    unfold p front mesh at f
    rw [hs.via] at f
    exact f
  have a₁ := balance_port hd ha side i lt p
  have off (k) (h : k ∉ inside a d t) :
      onWire w A (fun _ => delta) (t-eps) t k p = 0 := by
    rw [hs.wire_small _ lb,ite_eq_right (fun he => h (sub he))]
  rw [ha.sumAt_active hd (eps_step t) he side off,hs.wire_small _ lb] at a₁
  have eq : mesh b a (t-eps) t p = s := by
    unfold p front mesh
    rw [hs.via,hs.route_self]
  rw [eq] at a₁
  obtain ⟨m,hm⟩ := he
  have iff : e ∈ active A (t-eps) t ↔ 0 ≤ t - (A e + m) := by
    constructor
    · rintro ⟨n,h,k⟩
      have mn := hs.unique (eps_step t) hm (n := n) ⟨h,k.trans le⟩
      subst n; exact sub_nonneg.mpr k
    · intro h; exact ⟨m,hm.1,sub_nonneg.mp h⟩
  change port side i s - port side i p = orientation side *
    (if e ∈ active A (t-eps) t then transfer w e p else 0) at a₁
  rw [iff] at a₁
  unfold component partialFlow rate current part
  rw [F dG,F g,q,tone_eq hs dG hm,tone_eq hs G hm,dG]
  change port side i s + orientation side *
    ((G (t - (A e + m)) - if 0 ≤ t - (A e + m) then 1 else 0) * transfer w e p) =
    (1-G (t - (A e + m)))*port side i p + G (t - (A e + m))*port side i (back b a t s) ∧ _
  constructor
  · split at a₁ <;> rename_i h <;> simp only [h,ite_false,ite_true] <;>
      linarith [congrArg (fun y => G (t - (A e + m))*y) q]
  · ring

theorem side_clear (hd : dimensions d) (ha : short b a) {side : Bool} {i : X}
    (h : ¬Wiring.onPort (endAt b side) (inside a d t) i) (s : PhaseSpace X d) :
    component b a side i t s = port side i s ∧ rate b a side i t s = 0 := by
  have f (F : ℝ → ℝ) :
      sumAt b (fun e => train (wiring b) (phase d a) F e t t s) side i = 0 := by
    refine sumAt_off h (fun e he => ?_)
    rw [Band.sample (ha.spacing hd),tone_off _ he,zero_mul]
  simp [component,partialFlow,rate,current,f]


theorem clear_ports (hd : dimensions d) (ha : short b a) {side : Bool} {i : X}
    (h : ¬Wiring.onPort (endAt b side) (inside a d t) i) (s : PhaseSpace X d) :
    port side i (front b a t s) = port side i s ∧ port side i (back b a t s) = port side i s := by
  have hs := ha.spacing hd
  have lt : t-eps ≤ t := by linarith [eps_pos]
  have le : t ≤ t+eps := by linarith [eps_pos]
  have f (v : ℝ) (l : t-eps ≤ v) (r : v ≤ t+eps) :
      port side i (mesh b a t v s) = port side i (front b a t s) := by
    have k : ¬Wiring.onPort (endAt b side) (active (phase d a) (t-eps) v) i :=
      fun ⟨e,⟨m,k,k'⟩,eq⟩ => h ⟨e,⟨m,k,k'.trans r⟩,eq⟩
    rw [mesh,← hs.via t (t-eps),hs.run l (r.trans (eps_step t)),untouched k]; rfl
  have g := f t lt le
  rw [mesh,hs.route_self] at g
  exact ⟨g.symm,(f (t+eps) (lt.trans le) le_rfl).trans g.symm⟩

theorem interpolate (hd : dimensions d) (ha : short b a) (side : Bool) (i : X) (t : ℝ) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ s : PhaseSpace X d, component b a side i t s =
      (1-r) * port side i (front b a t s) + r * port side i (back b a t s) := by
  by_cases q : Wiring.onPort (endAt b side) (inside a d t) i
  · obtain ⟨e,he,rfl⟩ := q
    exact ⟨_,part_range hd ha t e,fun s => (side_band hd ha he side s).1⟩
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,fun s => ?_⟩
    simp [(side_clear hd ha q s).1,(clear_ports hd ha q s).1]

theorem mesh_safe (hd : dimensions d) (ha : short b a) (t u : ℝ) (hz : safe z) :
    safe (mesh b a t u z) :=
  (ha.spacing hd).safe (u-t) (t,z) hz

theorem port_pos (hz : safe z) (side : Bool) (i : X) : 0 < port side i z := by
  cases side
  · exact (hz.1 i i).1
  · exact (hz.1 i i).2.1

theorem component_pos (hd : dimensions d) (ha : short b a) (hz : safe z)
    (side : Bool) (i : X) (t : ℝ) : 0 < component b a side i t z := by
  obtain ⟨r,⟨hr,hr'⟩,e⟩ := interpolate hd ha side i t
  rw [e]
  have hf : 0 < port side i (front b a t z) := port_pos (mesh_safe hd ha _ _ hz) side i
  have hb : 0 < port side i (back b a t z) := port_pos (mesh_safe hd ha _ _ hz) side i
  rcases hr'.eq_or_lt with g|g
  · simpa [g]
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hf) (mul_nonneg hr hb.le)

end PureHeat.Lattice
