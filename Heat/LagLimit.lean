module

public import Heat.Adjusted

/-! An integrable envelope independent of volume for compensated lags. -/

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

theorem lag_meas (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (c : SitesOf l → ℝ) :
    Measurable (lag T h l c) := by
  have := eq_prob ht l
  have := prob_angles l
  obtain ⟨_,p⟩ := drift_power hd ht c
  simp_rw [funext (lag_decomp hd ht h c)]
  exact (av_meas (angles l) hd ht h).add ((p.K_meas.div_const _).div_const _)

theorem lag_dominated (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    {c : Compensation d} (hc : FiniteStretch c) :
    ∃ M, ∀ᶠ l in volumes d, ∀ t, |lag T h l (c l) t| ≤ M := by
  obtain ⟨B,r⟩ := hc
  obtain ⟨D,_,k⟩ := g_bound
  obtain ⟨L,u,p⟩ := smoothBound
  let V := B * (speedConst L * (2*T))
  refine ⟨D^2*normSq h + V/T^2,?_⟩
  filter_upwards [r] with l q t
  have := prob_angles l
  have a (t : ℝ) : sqV T (drift (c l) t) ≤ V := drift_bound hd ht u p (c l) q t
  have b : 0 ≤ V := (sqV_pos _ _).trans (a 0)
  rw [lag_decomp hd ht]
  refine (abs_add_le _ _).trans (add_le_add (av_bound (angles l) hd ht h k t) ?_)
  rw [abs_div,abs_of_nonneg (sq_nonneg T)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply le_of_sq_le_sq _ b
  rw [sq_abs,sq V]
  exact (schwarz (drift_square hd ht (c l) 0) (drift_square hd ht (c l) t)).trans
    (mul_le_mul (a 0) (a t) (sqV_pos _ _) b)


variable {I : Type*} {box : I → Size d} {p : Filter I} [p.IsCountablyGenerated]
  {f : ℝ → ℝ} {c : Compensation d}

theorem lag_transform (hd : dimensions d) (ht : 0 < T) (hs : 0 < s)
    (u : Tendsto box p (volumes d)) (hc : FiniteStretch c)
    (k : ∀ t, Tendsto (fun i => lag T h (box i) (c (box i)) t) p (𝓝 (f t))) :
    Tendsto (fun i => Process.lap s (lag T h (box i) (c (box i)))) p (𝓝 (Process.lap s f)) := by
  obtain ⟨M,b⟩ := lag_dominated hd ht h hc
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Process.damp s t * M)
    (Eventually.of_forall fun i => ?_) ?_
    ((damp_int hs).mul_const _) (ae_of_all _ fun t => tendsto_const_nhds.mul (k t))
  · have r := lag_meas hd ht h (c (box i))
    unfold Process.damp;fun_prop
  filter_upwards [u.eventually b] with i m
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _)]
  exact mul_le_mul_of_nonneg_left (m t) (damp_pos _ _).le

theorem limit_passive [p.NeBot] (hd : dimensions d) (ht : 0 < T) (hs : 0 < s)
    (u : Tendsto box p (volumes d)) (hc : FiniteStretch c)
    (k : ∀ t, Tendsto (fun i => lag T h (box i) (c (box i)) t) p (𝓝 (f t))) :
    Process.lap s (bulkC T h) ≤ Process.lap s f := by
  exact le_of_tendsto_of_tendsto ((volume_open hd ht h hs).comp u)
    (lag_transform hd ht hs u hc k) (Eventually.of_forall fun i => lag_vs hd ht h hs (c (box i)))

end PureHeat.Charges
