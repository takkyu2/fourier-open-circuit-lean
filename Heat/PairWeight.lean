module

public import Heat.FixedPair

/-! A bound for the squared Abel average of the mixed current pairing per cell. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Process
variable {d : ℕ} {l : Size d} {s t T B C L : ℝ}
  {J : ℝ → Family d} {X Y : Family d}

def pairing (T : ℝ) (X : Family d) (J : ℝ → Family d) (l : Size d) (t : ℝ) :=
  innerV T (X l) (J t l)

theorem pairing_eq (T : ℝ) (X : Family d) (J : ℝ → Family d) (l : Size d) (t : ℝ) :
    pairing T X J l t = cov (equilibrium T l) (J t l) (X l) / volumeOf l := by
  rw [pairing,innerV,cov_symm]

theorem Current.pair_meas (p : Current T J) (ht : 0 < T) (h : Square T (X l)) :
    Measurable (pairing T X J l) := by
  have := eq_prob ht l
  obtain ⟨_,v⟩ := p.power l
  simp_rw [funext (pairing_eq T X J l)]
  exact (v.pair_meas h.meas).div_const _

theorem Current.pair_bound (p : Current T J) (hd : dimensions d) (ht : 0 < T)
    (h : Square T (X l)) (a : sqV T (X l) ≤ B) (b : sqV T (J 0 l) ≤ C) (t : ℝ) :
    |pairing T X J l t| ≤ B+C := by
  have y := (sqV_pos _ _).trans a
  have z := (sqV_pos _ _).trans b
  have q := (schwarz h (p.square t l)).trans (mul_le_mul a (p.uniform hd ht b t) (sqV_pos _ _) y)
  apply le_of_sq_le_sq _ (add_nonneg y z)
  rw [sq_abs,pairing]
  nlinarith [sq_nonneg (B-C)]

def weight (T : ℝ) (J : ℝ → Family d) (l : Size d) (s : ℝ) :=
  s * lap s (K (equilibrium T l) (fun t => J t l)) / volumeOf l

theorem Current.weight_nn (p : Current T J) (hd : dimensions d) (ht : 0 < T)
    (hs : 0 < s) (l : Size d) : 0 ≤ weight T J l s := by
  have := eq_prob ht l
  obtain ⟨_,v⟩ := p.power l
  exact div_nonneg (mul_nonneg hs.le (v.passivity (p.stationary hd ht l) hs)) (vol_pos _).le

theorem Current.pair_sq (p : Current T J) (hd : dimensions d) (ht : 0 < T)
    (hs : 0 < s) (h : Square T (X l)) :
    (s * lap s (pairing T X J l))^2 ≤ 2*weight T J l s*sqV T (X l) := by
  have := eq_prob ht l
  obtain ⟨_,v⟩ := p.power l
  have k := v.pair_sq hs (p.stationary hd ht l) h.meas h.lp
  unfold weight sqV
  simp only [lap,pairing_eq,← mul_div_assoc,integral_div]
  have a := vol_pos l
  unfold lap at k
  have b := mul_le_mul_of_nonneg_left k hs.le
  field_simp
  linarith

end PureHeat.Charges
