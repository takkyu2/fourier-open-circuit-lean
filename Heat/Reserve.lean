module

public import Heat.Outside

/-! Continuity of pairing against a perturbation of one pair in the translate sum. -/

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

theorem sqV_uniform (ht : 0 < T) (h : Square T F)
    (r : ∀ z, ms (law T l) (fiber F z) ≤ volumeOf l * B) : sqV T F ≤ B := by
  rw [sqV_fiber ht h,div_le_iff₀ (vol_pos l),mul_comm B]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => ms_pos _ _)
    (integrable_const (volumeOf l * B)) ?_).trans_eq (by simp)
  exact ae_of_all _ r

theorem Spare.uses_lp (h : Spare E M n W) (ht : 0 < T) (g : Probe B f₀)
    (z : Env l) (i : SitesOf l) :
    MemLp (fiber (uses E W f₀ i) z) 2 (law T l) := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  refine bounded_lp (C:=M*B) ((h.uses_meas g.meas i).comp
    (measurable_const.prodMk measurable_id)) ?_
  exact (gas_safe ht l).mono fun x hx => h.uses_size g i (x:=(z,x)) hx

theorem Spare.single (h : Spare E M n W) (ht : 0 < T) (g : Probe B f₀)
    (z : Env l) (i : SitesOf l) :
    ms (law T l) (fiber (uses E W f₀ i) z) ≤ M^2 * ms (pairLaw T) f₀ := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have k := pair_port_mp ht (E i)
  rw [← ms_push k g.meas,ms,ms,← integral_const_mul]
  refine integral_mono_ae (h.uses_lp ht g z i).integrable_sq
    (((g.lp ht).comp_measurePreserving k).integrable_sq.const_mul _) ?_
  filter_upwards [gas_safe ht l] with x hx
  simp only [fiber,uses,marked,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h.size i (z,x) hx).trans (le_abs_self _)))
    (sq_nonneg _)

theorem Spare.estimate (h : Spare E M n W) (a : Aligned E)
    (ht : 0 < T) (g : Probe B f₀) (y : (∫ p, f₀ p ∂pairLaw T) = 0) :
    sqV T (attach E W f₀) ≤ ((n+1:ℕ):ℝ) * (M^2 * ms (pairLaw T) f₀) := by
  refine sqV_uniform ht ((h.shield false).square g ht) (fun z => ?_)
  exact row_est (mul_nonneg (sq_nonneg _) (ms_pos _ _)) (h.uses_lp ht g z)
    (h.single ht g z) (h.isolate a ht g z y)

end PureHeat.Charges
