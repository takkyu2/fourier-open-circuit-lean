module

public import Heat.EnergyGradient

/-! The real displacement and its conjugate are smooth across every identification. -/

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

open Real

def probe (b : Bool) (i : SitesOf l) := if b then momP i else posX i
def wave (b : Bool) (t : ℝ) := if b then -sin t else cos t
def slope (b : Bool) (t : ℝ) := if b then -cos t else -sin t

theorem wave_deriv (b : Bool) (t : ℝ) : HasDerivAt (wave b) (slope b t) t := by
  cases b
  · exact hasDerivAt_cos t
  exact (hasDerivAt_sin t).neg

theorem wave_smooth (b : Bool) : ContDiff ℝ (⊤ : ℕ∞) (wave b) := by
  unfold wave
  cases b <;> simp <;> fun_prop

theorem wave_turn (b : Bool) (t : ℝ) (n : ℤ) :
    wave b (2*π*(t-n)) = wave b (2*π*t) := by
  rw [show 2*π*(t-(n:ℝ)) = 2*π*t - n*(2*π) by ring,wave,wave,
    cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]

def inputSpin (b : Bool) (i : SitesOf l) (α : Index l) (x : Frame l) :=
  Lattice.radius (partE true i (build α x)) * wave b (2*π*x.1.2 i)

theorem sample_spin (b : Bool) (i : SitesOf l) (p : State l) :
    probe b i p = Lattice.radius (partE true i p) * wave b (2*π*p.val.1.2 i) := by
  cases b
  · rfl
  simp [probe,momP,spinP,wave]

theorem input_spin (hd : dimensions d) (p : x ∈ model α) (b : Bool) (i : SitesOf l) :
    probe b i (build α x) = inputSpin b i α x := by
  rw [sample_spin,inputSpin]
  congr 1
  have k := sound_go hd (width_range α.1) p.1
  rw [build,realize_val k]
  exact wave_turn b (x.1.2 i) _

theorem part_positive (hd : dimensions d) (o : Bool) (i : SitesOf l) (p : State l) :
    0 < partE o i p := positive_component hd p.ok.1 o i

theorem local_probe (hd : dimensions d) (p : x ∈ model α) (b : Bool) (i : SitesOf l) :
    (probe b i ∘ build α) =ᶠ[𝓝 x] inputSpin b i α :=
  ((model_open α).eventually_mem p).mono fun _ h => input_spin hd h b i

theorem smooth_input (hd : dimensions d) (p : x ∈ model α) (b : Bool) (i : SitesOf l) :
    ContDiffAt ℝ (⊤ : ℕ∞) (inputSpin b i α) x := by
  have h := smooth_part hd p true i
  have u : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => Lattice.radius ((partE true i ∘ build α) y)) x :=
    (h.div_const π).sqrt (div_pos (part_positive hd _ _ _) pi_pos).ne'
  exact u.mul ((wave_smooth b).contDiffAt.comp x (by fun_prop))

theorem smooth_probe (hd : dimensions d) (p : x ∈ model α) (b : Bool) (i : SitesOf l) :
    ContDiffAt ℝ (⊤ : ℕ∞) (probe b i ∘ build α) x :=
  (smooth_input hd p b i).congr_of_eventuallyEq (local_probe hd p b i)

end PureHeat.Mechanics
