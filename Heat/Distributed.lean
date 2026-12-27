module

public import Heat.FlowScale

/-! Spatial test functions of the vector heat current in both dimensions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

variable {ψ : Space d → ℝ} {j : Fin d}

theorem current_test_meas (hd : dimensions d) (ψ : Space d → ℝ) (j : Fin d)
    (τ R : ℝ) (l : Size d) : Measurable (currentTest ψ j τ R l) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul (measurable_const.mul (amount_meas hd _ _ _)))

theorem current_test_read (hd : dimensions d) (hD : 0 ≤ D) (hr : 0 < R) (hl : Wide l (D*R))
    (hψ : SupportedIn ψ D) (τ : ℝ) (a : Heights (geometry l)) :
    Gibbs.slice (currentTest ψ j τ R l ∘ enter (geometry l)) a =
      fun z => (1/R)^d * ∑ i ∈ windowSites d (D*R),
        ψ (position R i) * shortFlow (geometry l) a.1 τ R (reduce l i,j,true) z := by
  ext z
  simp only [Gibbs.slice,Function.comp_apply,currentTest,amount_enter hd]
  rw [torus_sum hD hr hl hψ (fun i => (1/R)*through (geometry l) a.1 (R^2*τ) (i,j,true) z)]
  rfl

variable [NeZero d]

theorem distributed_local (hd : dimensions d) (g : Range T m U)
    {A : ℝ → Temperature d} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (j : Fin d) : ScaledMS U A (currentTest ψ j τ) (currentIntegral T ψ j τ) := by
  intro ε he
  obtain ⟨D,M,hD,hM,hS,hB⟩ := test_bounds hψ hc
  have cp := countBound_pos d hD.le
  obtain ⟨η,e,hy⟩ := accuracy_margin cp.le hM.le he
  let C := flowCost m U τ
  have p : Tendsto (fun R : ℝ => (1/R)^d*(C*countBound d D*M^2)) atTop (𝓝 0) := by
    have a : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_pow (NeZero.ne d),zero_mul] using (a.pow d).mul_const (C*countBound d D*M^2)
  have g₀ : SupportedIn (fun x => ψ x * continuum T τ j x) D :=
    fun x hx => hS x (fun u => hx (by simp [u]))
  have e₁ := space_sum (hψ.mul (continuum_cont hT ht j)) hc.mul_right hD.le g₀
  filter_upwards [short_avg hd g qA hT hk ht D e,eventual_read ht,
    p.eventually (gt_mem_nhds (half_pos he)),Metric.tendsto_nhds.mp e₁ η e,
    eventually_ge_atTop 1] with R hr₀ ht' v r hr
  filter_upwards [hr₀,eventually_wide d (D*R)] with l h₁ hl
  have hr' : 0 < R := by linarith
  have b := mul_nonneg hD.le hr'.le
  have G := profile_range (qA.bounds R) l R
  have q : Set.InjOn (fun x => (reduce l x,j,true)) ↑(windowSites d (D*R)) :=
    fun _ hi _ hj e => hl.grid b hi hj (congrArg Prod.fst e)
  refine localGibbs_accuracy hd (qA.bounds R) (current_test_meas hd _ _ _ _ _) ?_
  intro a
  have := conditional_prob hd a.2 G
  rw [current_test_read hd hD.le hr' hl hS]
  rw [Real.dist_eq] at r
  refine (scaled_accuracy (by positivity : 0 ≤ (1/R)^d) (flowCost_nn g ht) hM.le e.le
    (scaled_count d hD.le hr) (c:=fun i => ψ (position R i)) (fun _ _ => hB _)
    (F:=fun i => shortFlow (geometry l) a.1 τ R (reduce l i,j,true))
    (fun _ _ => short_lp hd a.2 G ht' _) (g:=fun i => continuum T τ j (position R i))
    (fun _ hi => h₁ a.2 ((window_iff b).mp hi) j)
    (short_var hd a.2 G ht' hr q _) r.le).mono ?_
  unfold C at v;linarith

theorem distributed (hd : dimensions d) (g : Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (j : Fin d) : MeanSquare U T (currentTest ψ j τ) (currentIntegral T ψ j τ) :=
  distributed_local hd g (.const g) hT hk ht hψ hc j

end PureHeat.Lattice
