module

public import Heat.Counts
public import Heat.Symbol

/-! Exact caloric plane waves for every height configuration. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Real

variable {d : ℕ}

def waves (ξ : Space d) (R : ℝ) (x : Sites d) := ∑ j, (x j:ℝ) * (ξ j/R)

def Fourier (ξ : Space d) (R θ : ℝ) (x : Sites d) := cos (waves ξ R x + θ)

theorem waves_step (ξ : Space d) (R : ℝ) (x : Sites d) (j : Fin d) :
    waves ξ R (axes d j x) = waves ξ R x + ξ j/R ∧
    waves ξ R ((axes d j).symm x) = waves ξ R x - ξ j/R := by
  unfold waves
  simp [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul]

theorem lazy_wave (ξ : Space d) (R θ : ℝ) (x : Sites d) (j : Fin d) :
    lazyStep (axes d) j (Fourier ξ R θ) x = rho R (ξ j) * Fourier ξ R θ x := by
  unfold lazyStep Fourier rho
  rw [(waves_step ξ R x j).1,(waves_step ξ R x j).2,
    add_right_comm (waves ξ R x) (ξ j/R) θ,sub_add_eq_add_sub,cos_add (waves ξ R x+θ),
    cos_sub (waves ξ R x+θ)]
  ring

def expense (ξ : Space d) (R : ℝ) := ∑ j, cost R (ξ j)

theorem expense_limit (ξ : Space d) :
    Tendsto (fun R => R^2 * expense ξ R) atTop (𝓝 (‖ξ‖^2/4)) := by
  have h := tendsto_finsetSum univ (fun (i : Fin d) _ => cost_limit (ξ i))
  simp only [← sum_div,← mul_sum] at h
  simpa only [expense,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] using h

def Regular (R : ℝ) (ξ : Space d) := ∀ j, 0 < rho R (ξ j)

theorem regular_eventually (ξ : Space d) : ∀ᶠ R in atTop, Regular R ξ :=
  eventually_all.mpr fun i => (rho_tendsto (ξ i)).eventually (lt_mem_nhds zero_lt_one)

variable {R : ℝ} {ξ : Space d}

theorem Regular.nonneg (h : Regular R ξ) : 0 ≤ expense ξ R :=
  sum_nonneg fun i _ => cost_pos (h i)

def exponent (ξ : Space d) (R : ℝ) (n k : ℤ) :=
  ∑ i, (countAt i n - countAt i k)*cost R (ξ i)

theorem exponent_step [NeZero d] (hd : dimensions d) (ξ : Space d) (R : ℝ) (n k : ℤ) :
    exponent ξ R n (k+1) = exponent ξ R n k - cost R (ξ (axis d k)) := by
  unfold exponent
  simp [count_step hd,← sub_sub,sub_mul,ite_mul,sum_sub_distrib]

theorem Walk.plane [NeZero d] {w : Ancestry d} {x : Sites d} {k : ℤ}
    {a : Sites d → ℝ} {t : ℝ} (hw : Walk a t x k w)
    (hd : dimensions d) (hr : Regular R ξ) (θ : ℝ) :
    w.val (fun z => exp (exponent ξ R k z.2) * Fourier ξ R θ z.1) = Fourier ξ R θ x := by
  let f (n : ℤ) (y : Sites d) := exp (exponent ξ R k n) * Fourier ξ R θ y
  have h := hw.represent f (by
    intro y m _
    have e := lazy_wave ξ R θ y (axis d m)
    unfold lazyStep at e
    unfold f
    rw [exponent_step hd,cost,sub_neg_eq_add,exp_add,exp_log (hr _),mul_assoc,← e]
    unfold lazyStep
    ring)
  simpa [f,show exponent ξ R k k = 0 by simp [exponent]] using h

end PureHeat.Lattice
