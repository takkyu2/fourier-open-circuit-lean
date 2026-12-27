module

public import Heat.Crossings

/-! Signed open-segment quadrature for all offsets and both signs of each projection. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Cut


open PureHeat.Lattice Classical
open scoped InnerProductSpace
variable {R s ε : ℝ} {v : Space 2} {j : Fin 2} {i : Sites 2} {n : ℕ}

variable {l : Segment}

variable {M : ℝ} {f : Space 2 → ℝ}

def edgeTest (l : Segment) (f : Space 2 → ℝ) (R : ℝ) (j : Fin 2) (n : ℕ) :=
  f (position R (edgeStart l R j n))

theorem sample_error (h : l.normal j ≠ 0) (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ n ∈ range (blocks (R*|l.normal j|) l.length),
      ∀ s ∈ Set.Icc 0 l.length, (n:ℝ) ≤ R*|l.normal j| * s → R*|l.normal j| * s ≤ n+1 →
        |edgeTest l f R j n - f (arc l s)| ≤ ε := by
  have a : Tendsto (fun R : ℝ => 1/R + 1/(R*|l.normal j|)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_id.atTop_mul_const (abs_pos.mpr h)))
  have q := (isCompact_closedBall (0 : Space 2) (radius l)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,g⟩ := Metric.uniformContinuousOn_iff.mp q ε he
  filter_upwards [a.eventually (gt_mem_nhds hδ),eventually_ge_atTop 1] with R hR hr n hn s hs h₁ h₂
  have r : 0 < R := by linarith
  have p := in_range hr h (mem_range.mpr ((mem_range.mp hn).trans_le (number_floor r h).1))
  have k := arc_norm l hs
  rw [edgeTest,← Real.dist_eq]
  exact (g _ (by rw [Metric.mem_closedBall,dist_zero_right];exact p)
    _ (by rw [Metric.mem_closedBall,dist_zero_right,radius];linarith)
    ((arc_near r h h₁ h₂).trans_lt hR)).le

theorem tail_diff (hr : 0 < R) (h : l.normal j ≠ 0) (hb : ∀ x, |f x| ≤ M) :
    |(∑ n ∈ range (number l R j), edgeTest l f R j n) -
     ∑ n ∈ range (blocks (R*|l.normal j|) l.length), edgeTest l f R j n| ≤ M := by
  rcases (number_floor hr h).1.eq_or_lt with e|e
  · rw [e,sub_self,abs_zero];exact (abs_nonneg _).trans (hb 0)
  · rw [le_antisymm (number_floor hr h).2 e, sum_range_succ,add_sub_cancel_left]
    exact hb _

theorem unsigned_limit (h : l.normal j ≠ 0) (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) :
    Tendsto (fun R => (∑ n ∈ range (number l R j), edgeTest l f R j n)/(R*|l.normal j|))
      atTop (𝓝 (∫ s in (0:ℝ)..l.length, f (arc l s))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have p : 0 < l.length+1 := by linarith [l.nonneg]
  have e : 0 < ε/2/(l.length+1) := by positivity
  have t : Tendsto (fun R : ℝ => M/(R*|l.normal j|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (abs_pos.mpr h))
  have m := (abs_nonneg _).trans (hb 0)
  filter_upwards [sample_error h hf e,t.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    eventually_gt_atTop 0] with R g z r
  have rr : 0 < R*|l.normal j| := by positivity
  have w := quadrature rr l.nonneg e.le m (edgeTest l f R j) (fun s => f (arc l s))
    (hf.comp (arc_cont l)) (fun _ => hb _) g
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (abs_sub_le _ ((∑ n ∈ range (blocks (R*|l.normal j|) l.length),
    edgeTest l f R j n)/(R*|l.normal j|)) _)
  rw [← sub_div,abs_div,abs_of_pos rr]
  have k := div_le_div_of_nonneg_right (tail_diff r h hb) rr.le
  linarith [div_mul_cancel₀ (ε/2) p.ne']

theorem cut_limit (h : l.normal j ≠ 0) (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) :
    Tendsto (fun R => (1/R)*∑ n ∈ range (number l R j),
        (hand (l.normal j):ℝ)*edgeTest l f R j n)
      atTop (𝓝 (l.normal j * ∫ s in (0:ℝ)..l.length, f (arc l s))) := by
  refine ((unsigned_limit h hf hb).const_mul (l.normal j)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R r
  rw [← mul_sum]
  have v := hand_speed (l.normal j)
  field_simp
  linear_combination (∑ n ∈ range (number l R j), edgeTest l f R j n) * (-v)

end PureHeat.Cut
