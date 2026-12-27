module

public import Heat.MixedZero
public import Heat.Cool

/-! The mean and redistribution equation for centered Laplace tests. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

def meanLap (T s : ℝ) := 1/(1+s*T)
def deltaLap (T s x : ℝ) := wave s x - meanLap T s
def betaLap (T s : ℝ) := -s/(1+s*T)^2

theorem meanLap_range (ht : 0 < T) (hs : 0 ≤ s) : meanLap T s ∈ Set.Icc (0:ℝ) 1 := by
  unfold meanLap
  exact ⟨by positivity,div_le_self zero_le_one (by nlinarith)⟩

theorem lap_integral (ht : 0 < T) (hs : 0 ≤ s) :
    (∫ x, wave s x ∂Gate.law T) = meanLap T s := by
  let U := T / (1+s*T)
  have b : 0 < U := by unfold U;positivity
  have k : wave s = discount T U := by
    have e : beta T U = s := by unfold beta U;field_simp;ring
    funext x
    rw [wave,discount,e,neg_mul]
  rw [k,cool_norm ht b]
  unfold U meanLap
  field_simp

theorem delta_small (ht : 0 < T) (hs : 0 ≤ s) {x : ℝ} (hx : 0 < x) :
    |deltaLap T s x| ≤ 1 := by
  have m := meanLap_range ht hs
  have n := wave_range hs hx.le
  rw [deltaLap,abs_le]
  constructor <;> linarith [m.1,m.2,n.1,n.2]

def fluctLap (ht : 0 < T) (hs : 0 ≤ s) : Letter :=
  ⟨deltaLap T s,(wave_cont s).sub continuous_const,fun _ hx => delta_small ht hs hx⟩

theorem lap_center (ht : 0 < T) (hs : 0 ≤ s) : Centered T (fluctLap ht hs) := by
  have := prob ht
  have i : Integrable (wave s) (Gate.law T) := by
    refine (integrable_const (1:ℝ)).mono' (wave_cont s).measurable.aestronglyMeasurable ?_
    filter_upwards [ae_positive T] with x p
    rw [Real.norm_eq_abs,abs_of_nonneg (wave_range hs p.le).1]
    exact (wave_range hs p.le).2
  change (∫ x, wave s x - meanLap T s ∂Gate.law T) = 0
  rw [integral_sub i (integrable_const _),lap_integral ht hs]
  simp

def rate (T s t : ℝ) := t*(1+s*T)/(1+t*T)

theorem skew_center (ht : 0 < T) (hs : 0 ≤ s) (hu : 0 ≤ u) (p : Pair) :
    skew s u p =
      rate T s u * deltaLap T s p.1 - rate T u s * deltaLap T u p.2 +
      (u-s) * (deltaLap T s p.1 * deltaLap T u p.2) := by
  unfold skew rate deltaLap meanLap ramp
  field_simp
  ring

theorem rate_ratio (ht : 0 < T) (hs : 0 ≤ s) (hu : 0 < u) :
    rate T u s / rate T s u = betaLap T s / betaLap T u := by
  unfold rate betaLap
  field_simp

end PureHeat.Charges
