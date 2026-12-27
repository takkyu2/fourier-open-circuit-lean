module

public import Heat.Weak
public import Heat.Cone

/-! Bounded temperature data, the Gaussian solution and lattice sampling. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Real ProbabilityTheory

variable {d : ℕ} {T : Temperature d} {R K D U : ℝ} {x : Sites d}

theorem theta_le (T : Temperature d) (x : Space d) (τ : ℝ) : |theta T x τ| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  simpa [theta] using norm_integral_le_of_norm_le_const (μ:=gaussian x τ) (f:=T)
    (Filter.Eventually.of_forall T.norm_coe_le_norm)

theorem continuous_theta (T : Temperature d) :
    Continuous (fun y : Space d × ℝ => theta T y.1 y.2) := by
  simp only [gaussian_formula T.continuous]
  apply continuous_of_dominated (bound:=fun _ => ‖T‖)
  · intro y;exact (T.continuous.comp (by fun_prop)).aestronglyMeasurable
  · intro y;filter_upwards with z;exact T.norm_coe_le_norm _
  · exact integrable_const _
  · filter_upwards with z;exact T.continuous.comp (by fun_prop)

theorem position_shift (R : ℝ) (x : Sites d) (j : Fin d) :
    position R (axes d j x) - position R x = EuclideanSpace.single j (1/R) := by
  ext i
  by_cases h : i = j <;> simp [h];ring

theorem position_dist (h : 0 < R) (x : Sites d) (j : Fin d) :
    ‖position R (axes d j x) - position R x‖ = 1/R := by
  rw [position_shift]
  simp [EuclideanSpace.single,abs_of_pos h]

theorem position_near {y : Sites d} (h : 0 < R) (g : Adj (axes d) x y) :
    dist (position R x) (position R y) ≤ 1/R := by
  rcases g with rfl|⟨j,rfl|rfl⟩
  · rw [dist_self]; positivity
  · rw [dist_comm,dist_eq_norm,position_dist h]
  · rw [dist_eq_norm]; exact (by simpa using (position_dist h ((axes d j).symm x) j).le)

theorem SlopeBound.grad (h : SlopeBound T K) (hr : 0 < R) :
    Grad (axes d) (fun i => T (position R i)) (K/R) := by
  intro j i
  exact (h _ _).trans (by rw [position_dist hr];ring_nf;exact le_rfl)

theorem Boxed.ball (hx : Boxed (D*R) x) (hr : 0 < R) :
    position R x ∈ Metric.closedBall 0 (sqrt (d * D^2)) := by
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  apply sqrt_le_sqrt
  have f : (d:ℝ)*D^2 = ∑ _ : Fin d, D^2 := by simp
  rw [f]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [position_apply,Real.norm_eq_abs,abs_div,abs_of_pos hr]
  exact (div_le_iff₀ hr).mpr (hx i)

theorem Boxed.of_norm (hr : 0 < R) (hx : ‖position R x‖ ≤ D) : Boxed (D*R) x := by
  intro j
  have h := (PiLp.norm_apply_le (position R x) j).trans hx
  rwa [position_apply,Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr] at h

theorem uniform_limit {Y : Type*} [MetricSpace Y] {S : Set Y} (hs : IsCompact S)
    {f : Y → ℝ} (hf : Continuous f) (P : ℝ → Y → ℝ → Prop)
    (h : ∀ {R : ℕ → ℝ} {y : ℕ → Y} {v : ℕ → ℝ} {z : Y}, Tendsto R atTop atTop →
      Tendsto y atTop (𝓝 z) → z ∈ S → (∀ n, 1 ≤ R n) → (∀ n, P (R n) (y n) (v n)) →
      Tendsto v atTop (𝓝 (f z))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ y ∈ S, ∀ v, P R y v → |v-f y| ≤ ε := by
  by_contra hn
  have g := frequently_atTop.mp (not_eventually.mp hn)
  push Not at g
  choose R hr y hy v p bad using fun n : ℕ => g (n+1)
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ n+1 by linarith).trans (hr n))
      tendsto_natCast_atTop_atTop
  obtain ⟨z,hz,l,hl,hy'⟩ := hs.tendsto_subseq hy
  have k := h (ht.comp hl.tendsto_atTop) hy' hz
    (fun n => by simp only [Function.comp_apply];linarith [hr (l n),Nat.cast_nonneg (α:=ℝ) (l n)])
    (v:=v ∘ l) (fun n => p (l n))
  have d := (k.sub ((hf.tendsto z).comp hy')).abs
  rw [sub_self,abs_zero] at d
  obtain ⟨n,hn'⟩ := (d.eventually (gt_mem_nhds he)).exists
  exact (bad (l n)).not_ge hn'.le

end PureHeat.Lattice
