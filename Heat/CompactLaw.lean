module

public import Heat.SymmetricPeak

/-! An actual probability limit on the compact space underlying the gradient tests. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open TopologicalSpace
variable {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → ProbabilityMeasure E}
  {μ : ProbabilityMeasure E}

theorem limit_of_tests
    (h : ∀ f : E → ℝ, Continuous f →
      ∃ a, Tendsto (fun i => ∫ x, f x ∂(m i : Measure E)) l (𝓝 a)) :
    ∃ ν, Tendsto m l (𝓝 ν) := by
  obtain ⟨ν,_,p⟩ := isCompact_univ.exists_clusterPt
    (f:=l.map m) (by simp)
  let s := 𝓝 ν ⊓ l.map m
  have hs : s.NeBot := p
  have b : Tendsto id s (𝓝 ν) := tendsto_id.mono_left inf_le_left
  refine ⟨ν,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro f
  obtain ⟨a,k⟩ := h f f.continuous
  have e : Tendsto (fun u : ProbabilityMeasure E => ∫ x, f x ∂(u : Measure E)) s (𝓝 a) :=
    Tendsto.mono_left (tendsto_map' (f:=fun u : ProbabilityMeasure E => ∫ x, f x ∂(u : Measure E)) (g:=m) k) inf_le_right
  have q := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp b f
  rw [← tendsto_nhds_unique e q]
  exact k

omit [T2Space E] [l.NeBot] in
theorem bounded_test (p : Tendsto m l (𝓝 μ)) (f : E → ℝ) (h : Continuous f) :
    Tendsto (fun i => ∫ x, f x ∂(m i : Measure E)) l (𝓝 (∫ x, f x ∂(μ : Measure E))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp p
    (BoundedContinuousFunction.mkOfCompact ⟨f,h⟩)


omit [T2Space E] in
theorem closed_bound (p : Tendsto m l (𝓝 μ)) {f : E → ℝ} (h : Continuous f)
    {a : ℝ} (q : ∀ i, ∀ᵐ x ∂(m i : Measure E), f x ≤ a) :
    ∀ᵐ x ∂(μ : Measure E), f x ≤ a := by
  let u : C(E,ℝ) := ⟨fun x => max 0 (f x-a),by fun_prop⟩
  have b : Integrable u (μ : Measure E) :=
    Integrable.of_bound u.continuous.aestronglyMeasurable ‖u‖ (ae_of_all _ u.norm_coe_le_norm)
  have e : (∫ x, u x ∂(μ : Measure E)) = 0 := by
    refine tendsto_nhds_unique (bounded_test p u u.continuous)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_))
    exact (integral_eq_zero_of_ae ((q i).mono fun _ hx => max_eq_left (sub_nonpos.mpr hx))).symm
  have w := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_left ..) b).mp e
  filter_upwards [w] with x hx
  exact sub_nonpos.mp ((le_max_right _ _).trans_eq hx)

omit [T2Space E] in
theorem strict_bound (p : Tendsto m l (𝓝 μ)) {D : E → ℝ} (h : Continuous D)
    {a : ℝ} (ha : 0 < a) (q : ∀ i, ∀ᵐ x ∂(m i : Measure E), |D x| ≤ a)
    (r : ∀ n : ℕ, ∀ i, SymmetricPeak (fun s => ∫ x, tent n (D x-s) ∂(m i : Measure E))) :
    ∀ᵐ x ∂(μ : Measure E), |D x| < a := by
  have u (n : ℕ) : SymmetricPeak (fun s => ∫ x, tent n (D x-s) ∂(μ : Measure E)) :=
    .of_tendsto (r n) fun s => bounded_test p _ (by unfold tent;fun_prop)
  filter_upwards [closed_bound p h.abs q,SymmetricPeak.avoid h.measurable u ha.ne',
    SymmetricPeak.avoid h.measurable u (neg_ne_zero.mpr ha.ne')] with x hx h₁ h₂
  obtain ⟨k,g⟩ := abs_le.mp hx
  exact abs_lt.mpr ⟨k.lt_of_ne (Ne.symm h₂),g.lt_of_ne h₁⟩

end PureHeat.PL
