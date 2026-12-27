module

public import Heat.Oscillator

/-! Two projections: orthogonality to all time-invariant fields and the constrained Laplace norm. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Process

open Circuit

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω}
  {ν : Measure Ξ} {j k : ℝ → Ω → ℝ} {B C : ℝ}

theorem Power.scale (h : Power μ j B) (a : ℝ) :
    Power μ (fun t z => a * j t z) (a^2*B) :=
  ⟨measurable_const.mul h.meas,fun z => continuous_const.mul (h.cont z),
   fun t => (h.lp t).const_mul a,fun t => by
    rw [ms_const_mul]; exact mul_le_mul_of_nonneg_left (h.bound t) (sq_nonneg a)⟩

theorem Power.plus (h : Power μ j B) (p : Power μ k C) :
    Power μ (fun t z => j t z + k t z) (2*(B+C)) :=
  ⟨h.meas.add p.meas,fun z => (h.cont z).add (p.cont z),fun t => (h.lp t).add (p.lp t),
    fun t => (ms_add_bound (h.lp t) (p.lp t)).trans (by linarith [h.bound t,p.bound t])⟩

theorem Power.minus (h : Power μ j B) (p : Power μ k C) :
    Power μ (fun t z => j t z - k t z) (2*(B+C)) :=
  ⟨h.meas.sub p.meas,fun z => (h.cont z).sub (p.cont z),fun t => (h.lp t).sub (p.lp t),
    fun t => (ms_sub_bound (h.lp t) (p.lp t)).trans (by linarith [h.bound t,p.bound t])⟩

theorem Power.pull (h : Power μ j B) {f : Ξ → Ω} (hf : MeasurePreserving f ν μ) :
    Power ν (fun t z => j t (f z)) B :=
  ⟨h.meas.comp (f := fun p : ℝ × Ξ => (p.1,f p.2)) (measurable_fst.prodMk (hf.measurable.comp measurable_snd)),
    fun z => h.cont (f z),fun t => (h.lp t).comp_measurePreserving hf,fun t => by
      rw [ms_push hf (slice_meas h.meas t)]; exact h.bound _⟩

theorem power_sum {I : Type*} (s : Finset I) {f : I → ℝ → Ω → ℝ}
    (h : ∀ i ∈ s, ∃ B, Power μ (f i) B) :
    ∃ B, Power μ (fun t z => ∑ i ∈ s, f i t z) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨0,measurable_const,fun _ => continuous_const,fun _ => MemLp.zero,
      fun _ => (ms_zero μ).le⟩
  | @insert i s hi ih =>
    obtain ⟨B,p⟩ := h i (mem_insert_self _ _)
    obtain ⟨C,q⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact ⟨_,p.plus q⟩

/- `Process.NoFixed` is defined in Heat.Specification.
Every invariant vector has constant correlations with the time translates of j.
The test here quantifies over the larger set of *all* vectors with that property. -/

variable [SFinite μ]

theorem Power.noFixed (h : Power μ j B) (A : ℝ)
    (ha : ∀ t : ℝ, 1 ≤ t → ms μ (area j t) ≤ t*A) : NoFixed μ j := by
  intro f mf lf e
  let x := cov μ (j 0) f
  have u (t : ℝ) (ht : 1 ≤ t) : t * x^2 ≤ A * ms μ f := by
    have p : 0 < t := by linarith
    have q := (cov_sq (h.area_lp p.le).1 lf).trans
      (mul_le_mul_of_nonneg_right (ha t ht) (ms_pos _ _))
    rw [h.area_cov p.le mf lf] at q
    simp only [e, intervalIntegral.integral_const,sub_zero,smul_eq_mul] at q
    apply le_of_mul_le_mul_left _ p
    unfold x
    linarith
  by_contra hne
  have hx : 0 < x^2 := sq_pos_of_ne_zero hne
  obtain ⟨t,ht⟩ := exists_gt (max 1 (A * ms μ f / x^2))
  exact (div_lt_iff₀ hx).mp ((le_max_right _ _).trans_lt ht) |>.not_ge
    (u t ((le_max_left _ _).trans ht.le))

/- `Process.Separate` is defined in Heat.Specification.
Decoupling at *all* lags, before the Laplace transform. -/

theorem Separate.response (h : Separate μ j k) (p : Power μ j B) (q : Power μ k C)
    {s : ℝ} (hs : 0 < s) :
    lap s (K μ (fun t z => j t z - k t z)) = lap s (K μ j) + lap s (K μ k) := by
  have e (t) : K μ (fun r z => j r z - k r z) t = K μ j t + K μ k t := by
    unfold K
    have d : MemLp (fun z => j t z - k t z) 2 μ := (p.lp t).sub (q.lp t)
    rw [cov_sub_left (p.lp _) (q.lp _) d,cov_sub_right (p.lp _) (p.lp _) (q.lp _),
      cov_sub_right (q.lp _) (p.lp _) (q.lp _),cov_symm μ (k 0) (j t),h _ _,h _ _]
    ring
  simp only [lap,e,mul_add]
  exact integral_add (regular_bounded hs p.K_meas p.K_bound) (regular_bounded hs q.K_meas q.K_bound)

theorem constrained {I : Type*} [Zero I] {W : I → ℝ → Ω → ℝ}
    (p : Power μ j B) (q : ∀ x, ∃ C, Power μ (W x) C) (hw : ∀ x, Steady μ (W x))
    (hz : ∀ t z, W 0 t z = 0) (ho : ∀ x, Separate μ j (W x)) {s : ℝ} (hs : 0 < s) :
    sInf (Set.range fun x => lap s (K μ (fun t z => j t z - W x t z))) = lap s (K μ j) := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0,by simp only [hz,sub_zero]⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨C,k⟩ := q x
    dsimp only
    rw [(ho x).response p k hs]
    exact le_add_of_nonneg_right (k.passivity (hw x) hs)

end PureHeat.Process
