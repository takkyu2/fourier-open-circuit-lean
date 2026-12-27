module

public import Heat.MixedBound

/-! The negative-lag response and existence of all ordered thermodynamic correlations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

open Process
variable {X : Type*} [Fintype X] {b : Moves X d}

omit [NeZero d] in
theorem transpose (hd : dimensions d) (ht : 0 < T) {a : X → ℝ}
    (ha : short b a) (x h : Fin d → ℝ) (t : ℝ) :
    mixed T b a x h (-t) = mixed T b a h x t := by
  have m (x t) : Measurable (path b a x t) :=
    (path_joint hd ha x).comp (f := fun z => (t,z)) (measurable_const.prodMk measurable_id)
  let F (r) := cov (eqLaw X (Links X d) T) (path b a h r) (path b a x (r+t))
  have p : Function.Periodic F 1 := by
    intro r
    unfold F
    rw [show r+1+t=r+t+1 by ring,funext (path_unit hd ha h r),
      funext (path_unit hd ha x (r+t)),cov_push ((ha.spacing hd).mp ht 0 1) (m _ _) (m _ _)]
  rw [mixed,mixed,phase_cov hd ha ht,phase_cov hd ha ht]
  congr 1
  rw [angle,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  change _ = ∫ r in (0:ℝ)..1, F r
  have e := intervalIntegral.integral_comp_add_left (a:=0) (b:=1) F (-t)
  rw [add_zero] at e
  rw [show (1:ℝ)=0+1 by norm_num,p.intervalIntegral_add_eq 0 (-t),zero_add,
    ← e]
  refine intervalIntegral.integral_congr fun r _ => ?_
  unfold F
  rw [add_comm r,show -t+r+t=r by ring,cov_symm]

theorem order_all (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (t : ℝ) :
    Tendsto (fun l : Size d => entry l T x h t) (volumes d) (𝓝 (ordered T x h t)) := by
  rcases le_total 0 t with v|v
  · exact order_limit hd ht x h v
  have k : Tendsto (fun l : Size d => entry l T x h t) (volumes d) (𝓝 (ordered T h x (-t))) := by
    refine (order_limit hd ht h x (neg_nonneg.mpr v)).congr' (Eventually.of_forall fun l => ?_)
    exact integral_congr_ae (ae_of_all _ fun a => transpose hd ht a.2 h x t)
  rwa [ordered,k.limUnder_eq]


omit [NeZero d] in
theorem entry_measurable (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ)
    (l : Size d) : Measurable (entry l T x h) :=
  ((mixed_meas hd ht (geometry l) x h).stronglyMeasurable.integral_prod_right' (ν:=angles l)).measurable

omit [NeZero d] in
theorem order_bounded (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) (l : Size d) (t : ℝ) :
    |entry l T x h t| ≤ B^2*(normSq x + normSq h) := by
  have k := norm_integral_le_of_norm_le_const (μ:=angles l)
    (f:=fun a => mixed T (geometry l) a.1 x h t) (C:=B^2*(normSq x+normSq h))
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact mixed_bound hd ht a.2 x h hb t)
  simpa [entry] using k

theorem ordered_meas (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) :
    Measurable (ordered T x h) := by
  exact measurable_of_tendsto_metrizable' (f:=fun l => entry l T x h) (volumes d)
    (entry_measurable hd ht x h) (tendsto_pi_nhds.mpr (order_all hd ht x h))

end PureHeat.Frequency
