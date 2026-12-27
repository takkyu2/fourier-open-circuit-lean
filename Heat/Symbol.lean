module

public import Heat.Rounds

/-! The exact multiplier of a single-axis average and its real logarithm. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Real
variable {d : ℕ}

def rho (R u : ℝ) := (1 + cos (u/R))/2
def cost (R u : ℝ) := -log (rho R u)

theorem rho_identity (R u : ℝ) : rho R u = 1 - sin (u/(2*R))^2 := by
  unfold rho
  rw [show u/R = 2*(u/(2*R)) by ring,Real.cos_two_mul',Real.sin_sq]
  ring

theorem rho_tendsto (u : ℝ) : Tendsto (fun R => rho R u) atTop (𝓝 1) := by
  have g := (tendsto_const_nhds (x:=u)).div_atTop tendsto_id
  have f := ((tendsto_const_nhds (x:=(1:ℝ))).add ((continuous_cos.tendsto 0).comp g)).div_const 2
  norm_num at f
  exact f

theorem cost_pos {R u : ℝ} (h : 0 < rho R u) : 0 ≤ cost R u :=
  neg_nonneg.mpr (Real.log_nonpos h.le (by rw [rho_identity];linarith [sq_nonneg (sin (u/(2*R)))]))

theorem cost_estimate {R u : ℝ} (h : 0 < rho R u) :
    (R * sin (u/(2*R)))^2 ≤ R^2 * cost R u ∧
    R^2 * cost R u ≤ (R * sin (u/(2*R)))^2 / rho R u := by
  have g := log_le_sub_one_of_pos h
  have f := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at f
  unfold cost
  rw [mul_pow,mul_div_assoc]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  · linarith [rho_identity R u]
  · refine f.trans (le_of_eq ?_)
    field_simp; linarith [rho_identity R u]

theorem cost_limit (u : ℝ) : Tendsto (fun R => R^2 * cost R u) atTop (𝓝 (u^2/4)) := by
  have s : Tendsto (fun R : ℝ => R * sin (u/(2*R))) atTop (𝓝 (u/2)) := by
    have g : Tendsto (fun R : ℝ => u/(2*R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
    have c := (continuous_sinc.tendsto 0).comp g
    rw [sinc_zero] at c
    apply Tendsto.congr' _ (show Tendsto (fun R => (u/2)*sinc (u/(2*R))) atTop (𝓝 (u/2))
      from by simpa using c.const_mul (u/2))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R h
    by_cases hu : u = 0
    · simp [hu]
    rw [sinc_of_ne_zero (by positivity)]
    field_simp
  have p := s.pow 2
  rw [show (u/2)^2 = u^2/4 by ring] at p
  have f := p.div (rho_tendsto u) (by norm_num)
  rw [div_one] at f
  have a := (rho_tendsto u).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' p f
    (a.mono fun _ h => (cost_estimate h).1) (a.mono fun _ h => (cost_estimate h).2)

end PureHeat.Lattice
