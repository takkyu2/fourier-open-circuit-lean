module

public import Heat.Fluctuate
public import Heat.LocalVariance

/-! Centering contracts the error and removes all disjoint conditional covariances. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}

theorem fluct_contract (ht : 0 < T) (p : Square T X) (q : Square T Y) :
    ms (equilibrium T l) (fun x => fluctAt T X x-fluctAt T Y x) ≤
    ms (equilibrium T l) (fun x => X x-Y x) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have e := (p.fluctuation ht).minus (q.fluctuation ht)
  have b := p.minus q
  unfold ms equilibrium
  rw [integral_prod _ e.lp.integrable_sq,integral_prod _ b.lp.integrable_sq]
  apply integral_mono_ae e.lp.integrable_sq.integral_prod_left b.lp.integrable_sq.integral_prod_left
  filter_upwards [square_fiber ht p,square_fiber ht q,square_fiber ht b] with z s t h
  have eq (x : Gas l) : fluctAt T X (z,x)-fluctAt T Y (z,x) =
      center (law T l) (fun y => X (z,y)-Y (z,y)) x := by
    simp only [fluctAt,Stats.center,avg]
    rw [integral_sub (s.integrable (by norm_num)) (t.integrable (by norm_num))]
    ring
  simp only [eq]
  exact (var_eq h).trans_le (sub_le_self _ (sq_nonneg _))

theorem reads_disjoint (ht : 0 < T) (p : Square T X) (q : Square T Y)
    {R S : Set (SitesOf l)} (a : Disjoint R S)
    (x : ∀ z, Reads R (fiber X z)) (y : ∀ z, Reads S (fiber Y z))
    (f : ∀ᵐ z ∂base l, (∫ w, X (z,w) ∂law T l) = 0) :
    cov (equilibrium T l) X Y = 0 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  unfold cov equilibrium
  rw [integral_prod _ (show Integrable (fun z => X z*Y z) ((base l).prod (law T l)) from
    p.lp.integrable_mul q.lp)]
  apply integral_eq_zero_of_ae
  filter_upwards [f] with z b
  refine (Reads.factor ht (x z) (y z)
    (p.meas.comp (measurable_const.prodMk measurable_id))
    (q.meas.comp (measurable_const.prodMk measurable_id)) a).trans ?_
  simp only [fiber,b,zero_mul,Pi.zero_apply]

end PureHeat.Charges
