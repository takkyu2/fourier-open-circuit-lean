module

public import Heat.Link

/-! Bounded Laplace test functions and their one-sided difference quotients. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

variable {f g : Pair → ℝ} {L : State → ℝ} {B C M : ℝ}

open Real
variable {s t x y h : ℝ}

def wave (s x : ℝ) := exp (-(s*x))
def ramp (s x : ℝ) := 1 - wave s x
def slope0 (s h : ℝ) := ramp s h / h

@[fun_prop] theorem wave_cont (s : ℝ) : Continuous (wave s) := by unfold wave; fun_prop
@[fun_prop] theorem ramp_cont (s : ℝ) : Continuous (ramp s) := by unfold ramp; fun_prop

theorem wave_add (s x h : ℝ) : wave s (x+h) = wave s x * wave s h := by
  unfold wave
  rw [mul_add,neg_add,exp_add]

theorem wave_range (hs : 0 ≤ s) (hx : 0 ≤ x) : wave s x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))⟩

theorem ramp_le (s x : ℝ) : ramp s x ≤ s*x := by
  unfold ramp wave
  linarith [add_one_le_exp (-(s*x))]

theorem ramp_range (hs : 0 ≤ s) (hx : 0 ≤ x) : ramp s x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (wave_range hs hx).2,sub_le_self _ (wave_range hs hx).1⟩

@[simp] theorem ramp_zero (s : ℝ) : ramp s 0 = 0 := by simp [ramp,wave]

theorem slope0_range (hs : 0 ≤ s) (hh : 0 < h) : slope0 s h ∈ Set.Icc 0 s :=
  ⟨div_nonneg (ramp_range hs hh.le).1 hh.le,(div_le_iff₀ hh).mpr (ramp_le s h)⟩

theorem slope0_limit (s : ℝ) : Tendsto (slope0 s) (𝓝[>] 0) (𝓝 s) := by
  have p : HasDerivAt (ramp s) s 0 := by
    have k := ((((hasDerivAt_id' (0:ℝ)).const_mul s).neg).exp).const_sub 1
    unfold ramp wave
    simpa using k
  unfold slope0
  simpa only [zero_add,ramp_zero,sub_zero,smul_eq_mul,← div_eq_inv_mul] using
    p.tendsto_slope_zero_right


def crossRate (s t h x y : ℝ) :=
  slope0 s h * wave s x * ramp t y - slope0 t h * wave t y * ramp s x

def skew (s t : ℝ) (p : Pair) :=
  s * wave s p.1 * ramp t p.2 - t * wave t p.2 * ramp s p.1

def bins (s t : ℝ) (r : ℕ) (p : Pair) :=
  let h := mesh r (p.1+p.2)
  crossRate s t h (firstBin p r * h) (lastBin p r * h)

theorem bins_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (p : Pair) (r : ℕ) :
    |bins s t r p| ≤ s+t := by
  have h {x y h s t : ℝ} (a : 0 ≤ s) (b : 0 ≤ t) (c : 0 ≤ x) (d : 0 ≤ y) (e : 0 < h) :
      |slope0 s h * wave s x * ramp t y| ≤ s := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (slope0_range a e).1 (wave_range a c).1)
      (ramp_range b d).1)]
    simpa using mul_le_mul (mul_le_mul (slope0_range a e).2 (wave_range a c).2
      (wave_range a c).1 a) (ramp_range b d).2 (ramp_range b d).1 (by positivity)
  have m := mesh_pos r (p.1+p.2)
  unfold bins crossRate
  exact (abs_sub _ _).trans (add_le_add (h hs ht (by positivity) (by positivity) m)
    (h ht hs (by positivity) (by positivity) m))

theorem bins_limit (hp : fuel p) (s t : ℝ) :
    Tendsto (fun r => bins s t r p) atTop (𝓝 (skew s t p)) := by
  have h := cell_limit (p.1+p.2) hp.1.le
  have k := cell_limit (p.1+p.2) hp.2.1.le
  have a : Tendsto (fun r => mesh r (p.1+p.2)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨mesh_limit (p.1+p.2),Eventually.of_forall (fun r => Set.mem_Ioi.mpr (mesh_pos r _))⟩
  exact (((slope0_limit s).comp a |>.mul ((wave_cont s).continuousAt.tendsto.comp h)).mul
    ((ramp_cont t).continuousAt.tendsto.comp k)).sub
      (((slope0_limit t).comp a |>.mul ((wave_cont t).continuousAt.tendsto.comp k)).mul
        ((ramp_cont s).continuousAt.tendsto.comp h))

end PureHeat.Charges
