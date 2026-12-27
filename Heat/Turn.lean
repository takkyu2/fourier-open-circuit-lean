module

public import Heat.DarbouxAt

/-! The common height period is two and each oscillator has its own unit period. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

theorem deck_zero (x : Frame l) : deck 0 x = x := by simp [deck]

theorem deck_twice (k m : Turns l) (x : Frame l) : deck k (deck m x) = deck (k+m) x := by
  ext <;> simp [deck] <;> ring

theorem deck_angle (k : Turns l) (x : Frame l) (i) :
    readAngle (deck k x) i = readAngle x i - k i := by
  cases i <;> simp [deck,readAngle]
  ring

theorem wrap_deck (b : Origin l) (k : Turns l) (x : Frame l) : wrap b (deck k x) = wrap b x := by
  have a : laps b (deck k x) = laps b x - k := by
    ext i
    rw [laps,deck_angle,sub_right_comm,Int.floor_sub_intCast]
    rfl
  rw [wrap,a,deck_twice,sub_add_cancel]
  rfl

theorem wrap_twice (b c : Origin l) (x : Frame l) : wrap b (wrap c x) = wrap b x :=
  wrap_deck b (laps c x) x

theorem wrap_eq {b : Origin l} (h : x ∈ sector b) : wrap b x = x := by
  have k : laps b x = 0 := by
    ext i
    obtain ⟨p,q⟩ := h i
    exact Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  rw [wrap,k,deck_zero]

theorem angle_cont (i : Option (SitesOf l)) : Continuous (fun x : Frame l => readAngle x i) := by
  cases i <;> simp only [readAngle] <;> fun_prop

theorem sector_open (b : Origin l) : IsOpen (sector b) := by
  unfold sector
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (angle_cont i)

variable {k m : Turns l} {b : Origin l}

theorem deck_sector (p : deck k x ∈ sector b) : laps b x = k := by
  funext i
  have v := p i
  rw [deck_angle,Set.mem_Ioo] at v
  exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩

theorem deck_cont (k : Turns l) : Continuous (deck k) := by
  unfold deck
  fun_prop

theorem constant_laps (p : wrap b x ∈ sector b) :
    ∀ᶠ y in 𝓝 x, laps b y = laps b x := by
  filter_upwards [((sector_open b).preimage (deck_cont (laps b x))).mem_nhds p] with y h
  exact deck_sector h

theorem common_cut (s t : ℝ) :
    ∃ a : ℚ, (∀ k : ℤ, s - a ≠ k) ∧ (∀ k : ℤ, t - a ≠ k) := by
  obtain ⟨a,g,h⟩ := exists_rat_btwn
    (max_lt (Int.fract_lt_one s) (Int.fract_lt_one t))
  have u (x : ℝ) (p : Int.fract x < a) (k : ℤ) (e : x - a = k) : False := by
    unfold Int.fract at p
    have f : k < ⌊x⌋ := by exact_mod_cast (show (k:ℝ) < (⌊x⌋:ℝ) by linarith)
    have r : (k:ℝ)+1 ≤ (⌊x⌋:ℝ) := by exact_mod_cast (show k+1 ≤ ⌊x⌋ from f)
    linarith [Int.floor_le x]
  exact ⟨a,u s ((le_max_left ..).trans_lt g),u t ((le_max_right ..).trans_lt g)⟩

theorem interior (p : ∀ i, ∀ k : ℤ, readAngle x i - b i ≠ k) :
    wrap b x ∈ sector b := by
  intro i
  rw [wrap,deck_angle,Set.mem_Ioo]
  let y := readAngle x i - b i
  have s : (⌊y⌋:ℝ) < y := (Int.floor_le y).lt_of_ne (p i _).symm
  have u := Int.lt_floor_add_one y
  unfold laps
  dsimp [y] at s u
  constructor <;> linarith

theorem joint_angles (x y : Frame l) :
    ∃ b : Origin l, wrap b x ∈ sector b ∧ wrap b y ∈ sector b := by
  choose b p q using fun i => common_cut (readAngle x i) (readAngle y i)
  exact ⟨b,interior p,interior q⟩

theorem deck_diff (k : Turns l) (x y : Frame l) :
    deck k y = deck k x + (y-x) := by
  ext <;> simp [deck]

end PureHeat.Mechanics
