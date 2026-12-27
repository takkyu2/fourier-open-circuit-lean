module

public import Heat.MovingWindow

/-! A single continuous pulse coefficient for the two neighboring cuts. -/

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

def pulseAt (r t : ℝ) (b : Bool) (v : Sites d) (f : ℝ → ℝ) (o : Place d) :=
  sumAt (geometry o.size) (tone (zone o r) f t) b (siteMap o v)

theorem pulse_formula (r t : ℝ) (b : Bool) (v : Sites d) (f : ℝ → ℝ) (o : Place d) :
    pulseAt r t b v f o = ∑ p : Kind d, tone (zone o r) f t (link o (through b v p)) := by
  simp only [pulseAt,sumAt,edge_eq]

theorem converge_pulse (x : Relative d) (t : ℝ) (b : Bool) (v : Sites d)
    {f : ℝ → ℝ} (h : Continuous f) :
    ∀ᵐ r ∂uniformTime, Converges x (pulseAt r t b v f) := by
  have k : ∀ᵐ r ∂uniformTime, ∀ p : Kind d, Converges x
      (fun o => tone (zone o r) f t (link o (through b v p))) :=
    ae_all_iff.mpr (fun p => tone_converges x t (through b v p) h)
  filter_upwards [k] with r w
  choose V g using w
  refine ⟨∑ p, V p,?_⟩
  rw [show pulseAt r t b v f = fun o => ∑ p : Kind d,
    tone (zone o r) f t (link o (through b v p)) from funext (pulse_formula r t b v f)]
  exact tendsto_finsetSum _ (fun p _ => g p)

theorem wave_formula {A : Type*} {B : Moves A d} {h : A → ℝ} (hd : dimensions d)
    (ha : short B h) (t : ℝ) (b : Bool) (i : A) (z : PhaseSpace A d) :
    let c := sumAt B (tone (phase d h) G t) b i
    let w := sumAt B (tone (phase d h) g t) b i
    let p := port b i (front B h t z)
    let q := port b i (back B h t z)
    c ∈ Set.Icc (0:ℝ) 1 ∧ component B h b i t z = (1-c)*p + c*q ∧
      Lattice.rate B h b i t z = w*(q-p) := by
  dsimp only
  have k (f : ℝ → ℝ) : ∀ e, e ∉ inside h d t → tone (phase d h) f t e = 0 :=
    fun _ => tone_off f
  by_cases p : Wiring.onPort (endAt B b) (inside h d t) i
  · obtain ⟨e,m,rfl⟩ := p
    rw [ha.sumAt_active hd (eps_step t) m b (k G),ha.sumAt_active hd (eps_step t) m b (k g)]
    exact ⟨part_range hd ha t e,side_band hd ha m b z⟩
  rw [sumAt_off p (k G),sumAt_off p (k g)]
  simp [(side_clear hd ha p z).1,(side_clear hd ha p z).2,(clear_ports hd ha p z).1]

end PureHeat.Spatial
