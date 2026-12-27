module

public import Heat.Manifold

/-! The actual deterministic trajectory in physical coordinates, with real lifts and periodic angles. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k m : Turns l} {b : Origin l}

variable {α β : Index l} {p q : State l}

def curve (x : Frame l) (t : ℝ) := realize (evolve x t)

theorem move_id (x : Frame l) : moveClock 0 x = x := by simp [moveClock]

theorem move_plus (x : Frame l) (t u : ℝ) :
    moveClock u (moveClock t x) = moveClock (t+u) x := by
  simp only [moveClock,add_smul,add_assoc]

theorem move_gas (x : Frame l) (t : ℝ) : (moveClock t x).2 = x.2 := by
  simp [moveClock,wind]

theorem move_deck (x : Frame l) (k : Turns l) (t : ℝ) :
    moveClock t (deck k x) = deck k (moveClock t x) := by
  rw [deck_diff k x (moveClock t x)]
  simp [moveClock]

theorem go_clock (hd : dimensions d) (h : short (geometry l) x.1.1) (s t u : ℝ) :
    go t u (moveClock s x) = moveClock s (go (s+t) (s+u) x) := by
  apply Prod.ext
  · rfl
  rw [move_gas,go,move_angle,move_gas,
    same_mesh hd (short_offset h s) h (offset_active x.1.1 s)]
  simp only [replaceGas,move_gas,go]

theorem evolve_first (x : Frame l) (t : ℝ) : (evolve x t).1.1 = clockOffset t x.1.1 :=
  move_angle _ _

theorem evolve_second (x : Frame l) (t : ℝ) (i : SitesOf l) :
    (evolve x t).1.2 i = x.1.2 i + t := by
  simp [evolve,moveClock,wind,go,replaceGas]

theorem evolve_gas (x : Frame l) (t : ℝ) :
    (evolve x t).2.1 = mesh (geometry l) x.1.1 0 t x.2.1 := congrArg Prod.fst (move_gas _ _)

theorem evolve_deck (hd : dimensions d) (h : short (geometry l) x.1.1) (k : Turns l) (t : ℝ) :
    evolve (deck k x) t = deck k (evolve x t) := by
  rw [evolve,deck_go hd h,move_deck]
  rfl

theorem evolve_add (hd : dimensions d) (h : short (geometry l) x.1.1) (t u : ℝ) :
    evolve (evolve x t) u = evolve x (t+u) := by
  rw [evolve,evolve,go_clock hd (x:=go 0 t x) h,add_zero,go_then hd h,move_plus]
  rfl

theorem sound_always (hd : dimensions d) (p : x ∈ clearBox l) (h : safe x.2.1) (t : ℝ) :
    sound (evolve x t) ∧ safe (evolve x t).2.1 := by
  have a : safe (evolve x t).2.1 := by
    rw [evolve_gas]
    exact mesh_safe hd p.1 0 t h
  refine ⟨safe_sound ?_ a,a⟩
  rw [clearBox,Set.mem_ofPred_eq,evolve_first,evolve,move_gas]
  exact ⟨short_offset p.1 _,allowed_offset p _⟩

theorem clear.idle (h : clear a t) :
    ∀ᶠ r in 𝓝 t, active (phase d a) t r = ∅ ∧ active (phase d a) r t = ∅ := by
  have k (e : Wire l) : ∀ᶠ r in 𝓝 t, indexed a r e = indexed a t e := by
    let y := t - phase d a e
    have p : (⌊y⌋ : ℝ) < y := (Int.floor_le y).lt_of_ne (h e _).symm
    have m : Continuous (fun z : ℝ => z - phase d a e) := by fun_prop
    filter_upwards [m.continuousAt.eventually (lt_mem_nhds p),
      m.continuousAt.eventually (gt_mem_nhds (Int.lt_floor_add_one y))] with r i j
    exact Int.floor_eq_iff.mpr ⟨le_of_lt i,j⟩
  filter_upwards [eventually_all.mpr k] with r v
  constructor <;> ext e <;>
    simp only [active,Set.mem_ofPred_eq,← mem_returns,returns,
      show ⌊r-phase d a e⌋ = ⌊t-phase d a e⌋ from v e] <;> simp

theorem clear.still (hd : dimensions d) (h : short (geometry l) x.1.1) (q : clear x.1.1 t) :
    ∀ᶠ r in 𝓝 t, go t r x = x := by
  have m := h.spacing hd
  filter_upwards [q.idle,lt_mem_nhds (show t-step < t by linarith [step_pos]),
    gt_mem_nhds (show t < t+step by linarith [step_pos])] with r p l u
  rcases le_total t r with a|a
  · rw [go,Lattice.mesh,m.run a (le_of_lt u),p.1,Wiring.update_empty]
    rfl
  rw [go,Lattice.mesh,Charges.past m a (by linarith),p.2,Wiring.update_empty]
  rfl

theorem slide_read (hd : dimensions d) (h : x ∈ domain w l) :
    ∀ᶠ t in 𝓝 (0:ℝ), evolve (go (-w) 0 x) t = go (-w) 0 (moveClock t x) := by
  have a : Tendsto (fun t : ℝ => t + -w) (𝓝 0) (𝓝 (-w)) := by
    simpa only [zero_add,id_eq] using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).add_const (-w)
  filter_upwards [a.eventually (clear.still hd h.1.short h.2.1)] with t k
  rw [evolve,go_then hd h.1.short,go_clock hd h.1.short,add_zero,
    ← go_then hd h.1.short (-w) (t+ -w) t,k]

theorem pull (hd : dimensions d) (h : sound x) (α : Index l) :
    go (-radius α) 0 (read α (realize x)) = wrap α.2 x := by
  rw [read,realize_val h,wrap_go hd h.1.short,wrap_twice,
    wrap_go hd (x:=go 0 (-radius α) x) h.1.short,identity_go hd x h.1.short]

theorem sound_of_deck (p : sound (deck k x)) : sound x := by
  have h := p.deck (-k)
  rwa [deck_twice,neg_add_cancel,deck_zero] at h

theorem tangent {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => x + (u-t) • v) v t := by
  simpa only [one_smul] using
    (((hasDerivAt_id' t).sub_const t).smul_const v).const_add x

theorem move_cont (x : Frame l) : Continuous (fun s => moveClock s x) := by
  have a {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V) :
      Continuous (fun s : ℝ => x + s • v) := by fun_prop
  exact a _ _

theorem inline_motion (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : sound (evolve x t)) (m : read α (curve x t) ∈ model α) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let y := moveClock s (read α (curve x t))
      y ∈ model α ∧ sound (evolve x (t+s)) ∧ curve x (t+s) = build α y := by
  let z := read α (curve x t)
  have b : moveClock 0 z ∈ model α := (move_id z).symm ▸ m
  filter_upwards [(move_cont z).continuousAt.eventually ((model_open α).mem_nhds b),
    slide_read hd (w:=radius α) (x:=z) m.1] with s u j
  have k : go (-radius α) 0 z = wrap α.2 (evolve x t) := pull hd h _
  rw [k,wrap,evolve_deck hd h.1.short,evolve_add hd p] at j
  have f := sound_go hd (width_range α.1) u.1
  have a : sound (evolve x (t+s)) := sound_of_deck (j.symm ▸ f)
  refine ⟨u,a,?_⟩
  change curve x (t+s) = realize (go (-radius α) 0 (moveClock s z))
  rw [← j]
  apply State.ext
  rw [curve,realize_val a,realize_val (a.deck _),wrap_deck]

end PureHeat.Mechanics
