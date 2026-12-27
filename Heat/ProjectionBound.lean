module

public import Heat.PairLimit
public import Heat.WeakEqual

/-! No invariant overlap follows from a vanishing Abel weight. No locality of the field enters. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Process
variable {d : ℕ} {l : Size d} {s t T B C L : ℝ}
  {J : ℝ → Family d} {X Y : Family d}

def NoWeight (T : ℝ) (J : ℝ → Family d) :=
  ∀ δ > 0, ∃ s > 0, ∀ᶠ l in volumes d, weight T J l s ≤ δ

theorem Current.invisible (p : Current T J) (hd : dimensions d) (ht : 0 < T)
    (q : Bounded T X) (h : Fixed T X) (u : NoWeight T J) (t : ℝ) :
    Invisible T X (J t) := by
  suffices v : Invisible T X (J 0) by
    rw [p.at_zero t]
    exact (h.stationary hd ht q.sq p.bound t).out v
  obtain ⟨A,b,w⟩ := q.bound
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨s,r,k⟩ := u ((ε/2)^2/(2*A)) (by positivity)
  have a := Metric.tendsto_nhds.mp (p.pair_limit hd ht q h r) (ε/2) (half_pos e)
  filter_upwards [k,a,w,q.sq] with l c g m y
  rw [Real.dist_eq,sub_zero] at g ⊢
  change |pairing T X J l 0| < ε
  have j := (p.pair_sq hd ht r y).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2)) m (sqV_pos _ _) (by positivity))
  rw [show 2 * ((ε/2)^2/(2*A)) * A = (ε/2)^2 by field_simp] at j
  have z := sq_le_sq.mp j
  rw [abs_of_pos (half_pos e)] at z
  rw [abs_lt] at g ⊢
  constructor <;> linarith [abs_le.mp z]

end PureHeat.Charges
