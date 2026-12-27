module

public import Heat.TurnMesh

/-! Periodic physical states and the explicit partial equivalences to the model vector space. -/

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

theorem State.ext {p q : State l} (h : p.val = q.val) : p = q := by
  cases p;cases q
  congr

theorem safe_sound (p : x ∈ clearBox l) (k : safe x.2.1) : sound x := by
  refine ⟨⟨p,safe_legal k⟩,fun e _ => ?_⟩
  have a := k.edge (wiring (geometry l)) e
  exact ⟨fun _ => a.regular,fun _ => a.flip_clean.regular⟩

def store (x : Frame l) (p : sound x) : State l :=
  ⟨wrap 0 x, p.deck _,wrap_twice _ _ _⟩

instance (l : Size d) : Nonempty (State l) := by
  have := prob_eq (SitesOf l) (Wire l) (show (0:ℝ)<1 by norm_num)
  obtain ⟨ξ,h⟩ := (Charges.gas_safe zero_lt_one l).exists
  let z : Frame l := (0,ξ,(fun _ => 1/2),fun _ => 1/2)
  have k : z ∈ clearBox l := by
    constructor
    · intro i j
      simp [z]
    intro b
    norm_num [broad,jumpDist,wall,z,Gate.unit]
  exact ⟨store z (safe_sound k h)⟩

def realize (x : Frame l) : State l :=
  if h : sound x then store x h else Classical.choice inferInstance

theorem realize_val (h : sound x) : (realize x).val = wrap 0 x := by
  rw [realize,dite_eq_left h]
  rfl

def build (a : Index l) (x : Frame l) := realize (go (-radius a) 0 x)

variable {α β : Index l} {p q : State l}

theorem recover (hd : dimensions d) (h : x ∈ model α) : read α (build α x) = x := by
  have k := sound_go hd (width_range α.1) h.1
  unfold read build
  rw [realize_val k,wrap_go hd k.1.short,identity_go hd x h.1.1.short,
    wrap_twice,wrap_eq h.2]

theorem identify (hd : dimensions d) (h : read α p ∈ model α) : build α (read α p) = p := by
  apply State.ext
  rw [build,realize_val (sound_go hd (width_range α.1) h.1),read,
    wrap_go hd (x:=go 0 (-radius α) p.val) p.ok.1.short,
    identity_go hd p.val p.ok.1.short,wrap_twice,p.gauge]

def chart (hd : dimensions d) (α : Index l) : PartialEquiv (State l) (Frame l) where
  source := read α ⁻¹' model α
  target := model α
  toFun := read α
  invFun := build α
  map_source' _ h := h
  map_target' _ h := by rw [Set.mem_preimage,recover hd h]; exact h
  left_inv' _ := identify hd
  right_inv' _ := recover hd

theorem model_open (α : Index l) : IsOpen (model α) :=
  (domain_open _ _).inter (sector_open _)

theorem joint_model (hd : dimensions d) (p q : State l) :
    ∃ α : Index l, read α p ∈ model α ∧ read α q ∈ model α := by
  obtain ⟨b,u,v⟩ := joint_angles p.val q.val
  obtain ⟨n,h,k⟩ := ((chart_cover hd p.ok).and (chart_cover hd q.ok)).exists
  refine ⟨(n,b),⟨deck_domain h _,?_⟩,⟨deck_domain k _,?_⟩⟩
  · unfold read
    rw [← wrap_go hd p.ok.1.short,sector_go]
    exact u
  unfold read
  rw [← wrap_go hd q.ok.1.short,sector_go]
  exact v

theorem read_build (hd : dimensions d) (h : x ∈ model α) (β : Index l) :
    read β (build α x) = wrap β.2 (go (-radius α) (-radius β) x) := by
  have k := sound_go hd (width_range α.1) h.1
  rw [build,read,realize_val k,wrap_go hd k.1.short,go_then hd h.1.1.short,wrap_twice]

theorem domain_wrap (p : wrap b x ∈ domain w l) : x ∈ domain w l := by
  have k := deck_domain p (-(laps b x))
  rwa [wrap,deck_twice,neg_add_cancel,deck_zero] at k

theorem DarbouxAt.wrap {A : Frame l → Frame l} (d : DarbouxAt A x)
    (p : Mechanics.wrap b (A x) ∈ sector b) :
    DarbouxAt (Mechanics.wrap b ∘ A) x := by
  have g := d.smooth.continuousAt.eventually (constant_laps p)
  obtain ⟨h,k,v⟩ := d
  refine ⟨h,k,?_⟩
  filter_upwards [g,v] with y a u
  simp only [Function.comp_apply,Mechanics.wrap,a]
  rw [deck_diff _ (A x),u,add_sub_cancel_left]

theorem transition (hd : dimensions d) (h : x ∈ model α)
    (k : read β (build α x) ∈ model β) : DarbouxAt (read β ∘ build α) x := by
  rw [read_build hd h] at k
  have a := overlap hd (width_range α.1) (width_range β.1) h.1 (domain_wrap k.1)
  obtain ⟨m,g,u⟩ := a.wrap k.2
  refine ⟨m,g,?_⟩
  filter_upwards [(model_open _).mem_nhds h,u] with y hy r
  rw [Function.comp_apply,Function.comp_apply,read_build hd hy,read_build hd h]
  exact r

end PureHeat.Mechanics
