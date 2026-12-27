module

public import Heat.FixedField
public import Heat.PowerTrial

/-! Stationary tests and the effect of translating an arbitrary invariant field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Process
variable {d : ℕ} {l : Size d} {s t T B C L : ℝ}
  {J : ℝ → Family d} {X Y : Family d}

theorem Fixed.stationary (hd : dimensions d) (ht : 0 < T)
    (h : Fixed T X) (w : InL2 T X) (k : Bounded T Y) (s : ℝ) :
    Same T X (shift s Y) Y := by
  obtain ⟨C,p,q⟩ := k.bound
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [q,w,k.sq,(h s).eventually
    (gt_mem_nhds (by positivity : 0 < ε^2/C))] with l b r t y
  have m := advance_mp hd ht l s
  have z : sqV T (shift s Y l) ≤ C := (sqV_pull t m).le.trans b
  have a := (innerV_dist r (r.pull m) (t.pull m)).trans
    (mul_le_mul_of_nonneg_left z (sqV_pos _ _))
  rw [innerV_pull r t m] at a
  rw [Real.dist_eq,sub_zero]
  exact (sq_lt_sq.mp (a.trans_lt ((lt_div_iff₀ p).mp y))).trans_eq (abs_of_pos e)

structure Current (T : ℝ) (J : ℝ → Family d) : Prop where
  bound : Bounded T (J 0)
  power : ∀ l, ∃ B, Power (equilibrium T l) (fun t => J t l) B
  flow : ∀ s t, J (s+t) = shift s (J t)

theorem Current.at_zero (p : Current T J) (s : ℝ) : J s = shift s (J 0) := by
  simpa only [add_zero] using p.flow s 0

theorem Current.square (p : Current T J) (t : ℝ) (l : Size d) : Square T (J t l) := by
  obtain ⟨_,u⟩ := p.power l
  exact ⟨slice_meas u.meas t,u.lp t⟩

theorem Current.stationary (p : Current T J) (hd : dimensions d) (ht : 0 < T) (l : Size d) :
    Steady (equilibrium T l) (fun t => J t l) := by
  intro t u
  have q := cov_push (advance_mp hd ht l t) (p.square 0 l).meas (p.square (u-t) l).meas
  change cov (equilibrium T l) (shift t (J 0) l) (shift t (J (u-t)) l) = _ at q
  rw [← p.flow,← p.flow,add_zero,add_sub_cancel] at q
  exact q

theorem Current.uniform (p : Current T J) (hd : dimensions d) (ht : 0 < T)
    (h : sqV T (J 0 l) ≤ B) (t : ℝ) : sqV T (J t l) ≤ B := by
  rw [p.at_zero t]
  exact (sqV_pull (p.square 0 l) (advance_mp hd ht l t)).le.trans h

end PureHeat.Charges
