module

public import Heat.HarmonicTail

/-! Clock averaging on a compact time interval without frequency growth. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

open PL

def value (x h : Fin d → ℝ) (n : ℕ) (l : Size d) (ω θ t : ℝ) (a : Heights (geometry l)) :=
  cos (θ+ω*t)*valueAt x h n l t a

theorem value_integrable (x h : Fin d → ℝ) (n : ℕ) (l : Size d)
    (ω θ L : ℝ) (p : 0 ≤ M) :
    Integrable (Function.uncurry (value x h n l ω θ))
      ((volume.restrict (Set.Ioc M L)).prod (angles l)) := by
  have z : Continuous (Function.uncurry (value x h n l ω θ)) :=
    Continuous.mul (by fun_prop)
      (read_cont (continuous_subtype_val.comp ((environment_cont l).comp continuous_snd))
        continuous_fst _ _ _)
  obtain ⟨B,u⟩ := lifted_bound x h n L
  apply Integrable.of_bound z.aestronglyMeasurable B
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem
    (μ:=volume) (measurableSet_Ioc (a:=M) (b:=L)))] with z hz
  rw [Function.uncurry,value,norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans
    (u l z.1 ⟨p.trans hz.1.le,hz.2⟩ z.2)

theorem mod_av (hd : dimensions d) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (q : M ≤ L)
    (θ : ℝ) (x : Fin d → ℝ) (n : ℕ) (l : Size d) :
    |∫ t in Set.Ioc M L, cos (θ+ω*t) * avAt x h (depthAt R n) l t|
      ≤ Reply.weight x * (5604*H/R) := by
  have p : 0 ≤ M := by nlinarith [sq_nonneg (R:ℝ)]
  have z := value_integrable x h (depthAt R n) l ω θ L p
  unfold avAt
  simp_rw [← integral_const_mul]
  change |∫ t in Set.Ioc M L, ∫ a, value x h (depthAt R n) l ω θ t a ∂angles l| ≤ _
  rw [integral_integral_swap z,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=Reply.weight x * (5604*H/R))
    (ae_of_all _ fun a => ?_)).trans (by simp)
  rw [Real.norm_eq_abs,← intervalIntegral.integral_of_le q]
  have m : short (axes d) (environment l a).1 := by
    intro j i
    change |a.1 (reduce l (axes d j i)) - a.1 (reduce l 0) -
      (a.1 (reduce l i) - a.1 (reduce l 0))| < _
    rw [sub_sub_sub_cancel_right]
    exact (covers l).short a.2 j i
  exact mod_read hd m hh hw hu hR hM q θ x n


theorem to_bulk (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ)
    (p : 0 ≤ M) (hk : L+2*eps ≤ n*step) (θ ω : ℝ) :
    Tendsto (fun l => ∫ t in Set.Ioc M L, cos (θ+ω*t)*avAt x h n l t) (volumes d)
      (𝓝 (∫ t in Set.Ioc M L, cos (θ+ω*t)*ordered T x h t)) := by
  obtain ⟨B,z⟩ := lifted_bound x h n L
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun l => ?_)
    (Eventually.of_forall fun l => ?_) (integrable_const _) ?_
  · have y := (value_integrable x h n l ω θ L p).integral_prod_left.aestronglyMeasurable
    simpa only [value,Function.uncurry,integral_const_mul,avAt] using y
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t u
    rw [norm_mul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans ?_
    simpa [avAt] using norm_integral_le_of_norm_le_const
      (μ:=angles l) (f:=valueAt x h n l t) (C:=B)
      (ae_of_all _ (z l t ⟨p.trans u.1.le,u.2⟩))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t u
    exact ((order_limit hd ht x h (p.trans u.1.le)).congr' (f₂:=fun l => avAt x h n l t)
      (Eventually.of_forall fun l =>
        entry_eq hd ht x h (p.trans u.1.le) (by linarith [u.2] : t+2*eps ≤ n*step) l)).const_mul _


theorem bulk_tail (hd : dimensions d) (ht : 0 < T)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (q : M ≤ L)
    (θ : ℝ) (x h : Fin d → ℝ) :
    |∫ t in M..L, cos (θ+ω*t)*ordered T x h t| ≤
      Reply.weight x * (5604*Reply.weight h/R) := by
  have w (j) : |h j| ≤ Reply.weight h :=
    single_le_sum (f:=fun j => |h j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  obtain ⟨n,y⟩ := exists_nat_gt ((L+2*eps)/step)
  have k : L+2*eps ≤ (depthAt R n:ℝ)*step := by
    have u := (div_lt_iff₀ step_pos).mp y
    exact u.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n ≤ depthAt R n by unfold depthAt;omega)) step_pos.le)
  have p : 0 ≤ M := by nlinarith [sq_nonneg (R:ℝ)]
  rw [intervalIntegral.integral_of_le q]
  exact le_of_tendsto (to_bulk hd ht x h p k θ ω).abs
    (Eventually.of_forall fun l => mod_av hd w hw hu hR hM q θ x n l)

end PureHeat.Frequency
