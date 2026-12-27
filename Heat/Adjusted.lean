module

public import Heat.JointEntry
public import Heat.BulkDC

/-! Normalized covariance of the physical process after arbitrary stretch compensation. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

open Process

theorem lag_zero (hd : dimensions d) (ht : 0 < T) (l : Size d) (h : Fin d → ℝ) :
    lag T h l 0 = Lattice.C l T h := by
  have z : adjusted l h 0 = current l h := by ext t x; simp [adjusted,drift]
  funext t
  rw [lag,z,K]
  exact joint_entry hd ht l h h t

theorem lag_decomp (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (c : SitesOf l → ℝ)
    (t : ℝ) :
    lag T h l c t = Lattice.C l T h t +
      innerV T (drift c 0) (drift c t) / T^2 := by
  obtain ⟨_,p⟩ := current_power hd ht l h
  obtain ⟨_,q⟩ := drift_power hd ht c
  have e : cov (equilibrium T l) (current l h 0) (current l h t) / density (SitesOf l) T =
      Lattice.C l T h t := joint_entry hd ht l h h t
  have g := current_separate hd ht h c
  have k : MemLp (fun x => current l h t x - drift c t x) 2 (equilibrium T l) :=
    (p.lp t).sub (q.lp t)
  unfold lag adjusted K
  rw [cov_sub_left (p.lp _) (q.lp _) k,cov_sub_right (p.lp _) (p.lp _) (q.lp _),
    cov_sub_right (q.lp _) (p.lp _) (q.lp _),cov_symm _ (drift c 0),g _ _,g _ _,
    ← e,innerV,← div_mul_eq_div_div,density]
  unfold volumeOf
  ring

theorem lag_even (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (c : SitesOf l → ℝ)
    (t : ℝ) : lag T h l c t = lag T h l c (-t) := by
  have e := drift_steady hd ht c t 0
  rw [zero_sub,← cov_symm] at e
  rw [lag_decomp hd ht,lag_decomp hd ht,C_even hd ht l h,innerV,innerV,e]
  rfl

theorem lag_vs (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s)
    (c : SitesOf l → ℝ) : response l T h s ≤ Process.lap s (lag T h l c) := by
  have := prob_angles l
  have := eq_prob ht l
  obtain ⟨_,p⟩ := current_power hd ht l h
  obtain ⟨_,q⟩ := drift_power hd ht c
  have e : response l T h s = Process.lap s (lag T h l 0) := by
    rw [lag_zero hd ht]
    exact (av_lap (angles l) hd ht h hs).2.symm
  rw [e]
  have z : adjusted l h 0 = current l h := by ext t x; simp [adjusted,drift]
  have r (v : SitesOf l → ℝ) : Process.lap s (lag T h l v) =
      Process.lap s (K (equilibrium T l) (adjusted l h v)) / density (SitesOf l) T := by
    simp only [Process.lap,lag,← mul_div_assoc,integral_div]
  rw [r,r,z]
  unfold adjusted
  rw [(current_separate hd ht h c).response p q hs]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (q.passivity (drift_steady hd ht c) hs)) (density_pos ht).le

theorem boxInf_eq (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s)
    (l : Size d) : boxInf T h l s = response l T h s := by
  have := prob_angles l
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨0,?_⟩
    dsimp only
    rw [lag_zero hd ht]
    exact (av_lap (angles l) hd ht h hs).2
  · rintro _ ⟨c,rfl⟩
    exact lag_vs hd ht h hs c

end PureHeat.Charges
