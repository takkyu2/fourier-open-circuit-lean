module

public import Heat.Accuracy
public import Heat.Line

/-! Single physical bond Fourier law uniformly in clocks and observation sites. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {b : Moves X 1} {a : X → ℝ} {t R m U τ K D ε : ℝ}
  {l : Size 1} {x : Sites 1} {N : ℕ}

variable {T : Temperature 1}

def oneFlow (l : Size 1) (R τ : ℝ) (x : Sites 1) (c : SitesOf l → ℝ)
    (z : PhaseSpace (SitesOf l) 1) :=
  (1/R)*through (geometry l) c (R^2*τ) (link (reduce l x)) z

theorem single_bond (g : Range T m U)
    {A : ℝ → Temperature 1} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes 1, ∀ {a}, short (geometry l) a →
      ∀ {x}, Boxed (D*R) x →
      Accuracy (preparation l R U (A R) a) (oneFlow l R τ x a)
        (-(Vgrad T τ 0 (position R x)/2)) ε := by
  have z : Tendsto (fun R : ℝ => (16*Gibbs.budget m U*(τ+21))/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have e := half_pos he
  filter_upwards [current_mean one_dim g qA hT hk ht D (Real.sqrt_pos.mpr e),eventual_read ht,
    z.eventually (gt_mem_nhds e),eventually_ge_atTop 1] with R hq ht' hv hr
  filter_upwards [hq,eventually_wide 1 (D*R + (⌈R⌉₊:ℝ))] with l hf hl a ha x hx
  have r := profile_range (qA.bounds R) l R
  have := conditional_prob one_dim ha r
  have a₁ := line_variance ha r ht' hl hx
  have a₂ := line_scaling (budget_nonneg g) hr (length_control hr).1 (length_control hr).2 ht a₁
  have f := hf ha hx 0
  unfold preparation oneFlow link at *
  refine Accuracy.mono (accuracy_of ((through_L2 one_dim ha r ht' _).const_mul _)
    (ε:=ε/2) (δ:=Real.sqrt (ε/2)) ?_ ?_) (by rw [Real.sq_sqrt e.le];linarith)
  · rw [var_scale];exact a₂.trans hv.le
  · rw [avg_scale,sub_neg_eq_add,one_div,inv_mul_eq_div];exact f

theorem moving_bond (g : Range T m U)
    {A : ℝ → Temperature 1} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    {p : ℝ → Sites 1} {v : Space 1}
    (hp : Tendsto (fun R => position R (p R)) atTop (𝓝 v)) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes 1, ∀ {a}, short (geometry l) a →
      Accuracy (preparation l R U (A R) a) (oneFlow l R τ (p R) a)
        (-(Vgrad T τ 0 v/2)) ε := by
  have t := (((continuous_Vgrad hT ht 0).continuousAt.tendsto (x:=v)).comp hp).div_const 2
  have y := (hp.norm.eventually (gt_mem_nhds (show ‖v‖ < ‖v‖+1 by linarith)))
  have e : 0 < ε/4 := by positivity
  have r := Metric.tendsto_nhds.mp t.neg _ (Real.sqrt_pos.mpr e)
  filter_upwards [y,r,eventually_gt_atTop 0,single_bond g qA hT hk ht (‖v‖+1) e]
    with R k a hr f
  filter_upwards [f] with l fl b hb
  have : IsProbabilityMeasure (preparation l R U (A R) b) := conditional_prob one_dim hb (profile_range (qA.bounds R) l R)
  rw [Real.dist_eq] at a
  exact ((fl hb (Boxed.of_norm hr k.le)).shift a.le).mono (by rw [Real.sq_sqrt e.le];linarith)

end PureHeat.Lattice
