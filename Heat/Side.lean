module

public import Heat.FlowScale
public import Heat.CutSum

/-! L² transport through one axial family of crossing gates under the physical Gibbs law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Cut

open PureHeat.Lattice Classical
open scoped InnerProductSpace
variable {R s ε : ℝ} {v : Space 2} {j : Fin 2} {i : Sites 2} {n : ℕ}

variable {l : Segment}

open Stats Gibbs
variable {T : Temperature 2} {τ m U K : ℝ} {B : Size 2}

theorem two_dim : dimensions 2 := .inr rfl

def sideIntegral (l : Segment) (T : Temperature 2) (τ : ℝ) (j : Fin 2) :=
  l.normal j * ∫ s in (0:ℝ)..l.length, continuum T τ j (arc l s)

theorem gate_inj (h : l.normal j ≠ 0) (hr : 1 ≤ R) (hb : Wide B (radius l * R)) :
    Set.InjOn (gate l R B j) ↑(range (number l R j)) := by
  intro n hn k hk e
  exact edge_inj l R j (hb.inj (edge_box hr h hn) (edge_box hr h hk) (congrArg Prod.fst e))

theorem side_meas (l : Segment) (τ : ℝ) (j : Fin 2) (R : ℝ) (B : Size 2) :
    Measurable (sideTotal l τ j R B) := by
  unfold sideTotal
  split
  · exact measurable_const
  · exact measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
      measurable_const.mul (measurable_const.mul (amount_meas two_dim _ _ _)))

theorem side_law (l : Segment) (g : Range T m U)
    {A : ℝ → Temperature 2} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (j : Fin 2) :
    ScaledMS U A (sideTotal l τ j) (sideIntegral l T τ j) := by
  intro ε he
  by_cases hj : l.normal j = 0
  · refine Eventually.of_forall fun R => Eventually.of_forall fun B => ?_
    have := localGibbs_prob two_dim (qA.bounds R) B R
    constructor
    · unfold sideTotal
      simpa only [hj,ite_true] using
        (memLp_const (μ:=localGibbs B U (A R) R) (p:=2) (0:ℝ))
    · simp [sideTotal,sideIntegral,hj,ms,he.le]
  obtain ⟨η,e,hy⟩ := accuracy_margin (ceiling_pos l j).le zero_le_one he
  have r := cut_limit hj (continuum_cont hT ht j) (continuum_bound hT ht j)
  have k : Tendsto (fun R : ℝ => (1/R)*(flowCost m U τ * ceiling l j * (1:ℝ)^2))
      atTop (𝓝 0) := by
    have s : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_mul] using s.mul_const (flowCost m U τ * ceiling l j * (1:ℝ)^2)
  filter_upwards [short_avg two_dim g qA hT hk ht (radius l) e,eventual_read ht,
    k.eventually (gt_mem_nhds (half_pos he)),Metric.tendsto_nhds.mp r η e,
    eventually_ge_atTop 1] with R hR ht' hv hr rR
  filter_upwards [hR,eventually_wide 2 (radius l*R)] with B hB hl
  have s : 0 < R := by linarith
  have G := profile_range (qA.bounds R) B R
  have p := gate_inj hj rR hl
  refine localGibbs_accuracy two_dim (qA.bounds R) (side_meas ..) ?_
  intro a
  have := conditional_prob two_dim a.2 G
  unfold Gibbs.slice
  simp only [Function.comp_apply,sideTotal,ite_eq_right hj,amount_enter two_dim]
  rw [Real.dist_eq] at hr
  refine (scaled_accuracy (by positivity : 0 ≤ 1/R) (flowCost_nn g ht) zero_le_one e.le
    (count_scaled rR hj) (c:=fun _ => (hand (l.normal j):ℝ)) (fun _ _ => (hand_abs _).le)
    (F:=fun n => shortFlow (geometry B) a.1 τ R (gate l R B j n))
    (fun _ _ => short_lp two_dim a.2 G ht' _) (g:=edgeTest l (continuum T τ j) R j)
    (fun _ hn => hB a.2 (edge_box rR hj hn) j)
    (short_var two_dim a.2 G ht' rR p _) hr.le).mono ?_
  linarith

end PureHeat.Cut
