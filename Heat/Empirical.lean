module

public import Heat.FourierOne
public import Heat.Quadrature
public import Heat.ScaledTest

/-! Full physical heat diffusion on all rectangular volumes for every continuous compact test. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

variable {ψ : Space d → ℝ}

theorem Wide.grid (h : Wide l B) (hB : 0 ≤ B) :
    Set.InjOn (reduce l) ↑(windowSites d B) :=
  fun _ hi _ hj e => h.inj ((window_iff hB).mp hi) ((window_iff hB).mp hj) e

theorem torus_sum (hd : 0 ≤ D) (hr : 0 < R) (h : Wide l (D*R))
    (hψ : SupportedIn ψ D) (f : SitesOf l → ℝ) :
    ∑ i, ψ (position R (reprSite l i)) * f i =
      ∑ x ∈ windowSites d (D*R), ψ (position R x) * f (reduce l x) := by
  have hB := mul_nonneg hd hr.le
  rw [← sum_subset (subset_univ ((windowSites d (D*R)).image (reduce l))) ?_,sum_image (h.grid hB)]
  · refine sum_congr rfl fun i hi => ?_
    rw [h.exact ((window_iff hB).mp hi)]
  · intro i _ hi
    suffices a : ψ (position R (reprSite l i)) = 0 by rw [a,zero_mul]
    by_contra k
    apply hi
    exact mem_image.mpr ⟨reprSite l i,(window_iff hB).mpr
      (Boxed.of_norm hr ((hψ _ k).trans (sub_le_self _ zero_le_one))),reduce_repr l i⟩

theorem integral_limit (T : Temperature d) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hD : 0 ≤ D) (hs : SupportedIn ψ D) (τ : ℝ) :
    Tendsto (fun R => (1/R)^d * ∑ i ∈ windowSites d (D*R),
      ψ (position R i) * (2 * theta T (position R i) τ)) atTop (𝓝 (heatIntegral T ψ τ)) := by
  let f := fun x => ψ x * (2 * theta T x τ)
  have t : Continuous (fun x => theta T x τ) :=
    (continuous_theta T).comp (continuous_id.prodMk continuous_const)
  have r : Continuous f := hψ.mul (continuous_const.mul t)
  have s : HasCompactSupport f := hc.mul_right (f':=fun x => 2 * theta T x τ)
  have g : SupportedIn f D :=
    fun x hx => hs x (fun h => hx (by simp [f,h]))
  have p : heatIntegral T ψ τ = ∫ x, f x := by
    rw [heatIntegral,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by unfold f;dsimp;ring)
  rw [p];exact space_sum r s hD g

theorem test_meas (hd : dimensions d) (ψ : Space d → ℝ) (τ R : ℝ) (l : Size d) :
    Measurable (heatTest ψ τ R l) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul (energy_meas hd _ _ _))

theorem read_test (hd : dimensions d) (hD : 0 ≤ D) (hr : 0 < R) (hl : Wide l (D*R))
    (hψ : SupportedIn ψ D) (τ : ℝ) (a : Heights (geometry l)) :
    Gibbs.slice (heatTest ψ τ R l ∘ enter (geometry l)) a =
      fun z => (1/R)^d * ∑ i ∈ windowSites d (D*R),
        ψ (position R i) * heatAt (geometry l) a.1 (R^2*τ) (reduce l i) z := by
  ext z
  simp only [Gibbs.slice,Function.comp_apply,heatTest,energy_enter hd]
  rw [torus_sum hD hr hl hψ (fun i => heatAt (geometry l) a.1 (R^2*τ) i z)]

variable [NeZero d]

theorem diffusion_local (hd : dimensions d) (g : Range T m U)
    {A : ℝ → Temperature d} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ScaledMS U A (heatTest ψ τ) (heatIntegral T ψ τ) := by
  intro ε he
  obtain ⟨D,M,hD,hM,hS,hB⟩ := test_bounds hψ hc
  have cp := countBound_pos d hD.le
  obtain ⟨η,e,hy⟩ := accuracy_margin cp.le hM.le he
  let C := 4*Gibbs.budget m U
  have p : Tendsto (fun R : ℝ => (1/R)^d*(C*countBound d D*M^2)) atTop (𝓝 0) := by
    have a : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_pow (NeZero.ne d),zero_mul] using (a.pow d).mul_const (C*countBound d D*M^2)
  have e₁ := (integral_limit T hψ hc hD.le hS τ)
  filter_upwards [total_mean hd g qA hT hk ht D e,eventual_read ht,
    p.eventually (gt_mem_nhds (half_pos he)),Metric.tendsto_nhds.mp e₁ η e,
    eventually_ge_atTop 1] with R h ht' v r hr
  filter_upwards [h,eventually_wide d (D*R)] with l h₁ hl
  have hr' : 0 < R := by linarith
  have b := mul_nonneg hD.le hr'.le
  have G := profile_range (qA.bounds R) l R
  refine localGibbs_accuracy hd (qA.bounds R) (test_meas hd _ _ _ _) ?_
  intro a
  have := conditional_prob hd a.2 G
  rw [read_test hd hD.le hr' hl hS]
  rw [Real.dist_eq] at r
  have c₀ : 0 ≤ C := mul_nonneg (by norm_num) (budget_nonneg g)
  refine (scaled_accuracy (by positivity : 0 ≤ (1/R)^d) c₀ hM.le e.le
    (scaled_count d hD.le hr) (c:=fun i => ψ (position R i)) (fun _ _ => hB _)
    (F:=fun i => heatAt (geometry l) a.1 (R^2*τ) (reduce l i))
    (fun _ _ => heat_L2 hd a.2 G ht' _) (g:=fun i => 2 * theta T (position R i) τ)
    (fun _ hi => h₁ a.2 ((window_iff b).mp hi))
    (group_heat hd a.2 G ht' (hl.grid b) _) r.le).mono ?_
  linarith

theorem diffusion (hd : dimensions d) (g : Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    MeanSquare U T (heatTest ψ τ) (heatIntegral T ψ τ) :=
  diffusion_local hd g (.const g) hT hk ht hψ hc

end PureHeat.Lattice
