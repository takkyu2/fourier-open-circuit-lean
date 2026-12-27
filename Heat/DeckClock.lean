module

public import Heat.Turn

/-! Lift changes, integer deck shifts and the free angular motion. -/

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

def clockOffset (t : ℝ) (a : SitesOf l → ℝ) := fun i => a i - t

theorem short_offset (p : short (geometry l) a) (t : ℝ) :
    short (geometry l) (clockOffset t a) := by
  intro i j
  simpa only [clockOffset,sub_sub_sub_cancel_right] using p i j

theorem offset_d (a : SitesOf l → ℝ) (t : ℝ) (b : MainEdge l) :
    jumpDist (clockOffset t a) b = jumpDist a b := by
  simp only [jumpDist,clockOffset,sub_sub_sub_cancel_right]

theorem allowed_offset (p : x ∈ clearBox l) (t : ℝ) :
    ∀ b : MainEdge l, x.2.2.1 b ∈ Set.Ioo 0 (broad (clockOffset t x.1.1) b) ∧
      x.2.2.2 b ∈ Gate.unit := by
  intro b
  simpa only [broad,offset_d] using p.2 b

theorem fit.deck (p : fit x) (k : Turns l) : fit (Mechanics.deck k x) :=
  ⟨⟨short_offset p.short _,allowed_offset p.1 _⟩,p.2⟩

theorem move_angle (s : ℝ) (x : Frame l) :
    (moveClock s x).1.1 = clockOffset s x.1.1 := by
  ext i
  simp [moveClock,wind,clockOffset,sub_eq_add_neg]

theorem phase_offset (a : SitesOf l → ℝ) (t : ℝ) (e : Wire l) :
    phase d (clockOffset t a) e = phase d a e - t := by
  unfold phase clockOffset
  ring

theorem deck_phase (k : Turns l) (x : Frame l) (e : Wire l) (m : ℤ) :
    phase d (deck k x).1.1 e + m = phase d x.1.1 e + ((m - 2*k none : ℤ) : ℝ) := by
  simp only [deck,phase]
  push_cast
  ring

theorem deck_active (k : Turns l) (x : Frame l) (t u : ℝ) :
    active (phase d (deck k x).1.1) t u = active (phase d x.1.1) t u := by
  ext e
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m-2*k none,by rwa [← deck_phase]⟩
  rintro ⟨m,h⟩
  exact ⟨m+2*k none,by rwa [deck_phase,add_sub_cancel_right]⟩

theorem deck_clear (p : clear x.1.1 t) (k : Turns l) :
    clear (deck k x).1.1 t := by
  intro e m h
  apply p e (m - 2*k none)
  linarith [deck_phase k x e m]

theorem sound.deck (p : sound x) (k : Turns l) : sound (Mechanics.deck k x) := by
  refine ⟨p.1.deck _,?_⟩
  intro e m
  rw [deck_phase]
  exact p.2 e _

theorem deck_domain (p : x ∈ domain w l) (k : Turns l) : deck k x ∈ domain w l := by
  refine ⟨p.1.deck _,deck_clear p.2.1 _,deck_clear p.2.2.1 _,?_⟩
  unfold window
  rw [deck_active]
  exact p.2.2.2

end PureHeat.Mechanics
