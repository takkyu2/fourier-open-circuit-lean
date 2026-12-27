module

public import Heat.UniformTails

/-! Uniform improper integrals for all ordered entries and phases near zero frequency. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

theorem converges (hd : dimensions d) (ht : 0 < T)
    (hw : ω ∈ Set.Icc (0:ℝ) (1/2)) (x h : Fin d → ℝ) (θ : ℝ) :
    Tendsto (partialSum T x h θ ω) atTop (𝓝 (harmonic T x h θ ω)) := by
  have y : Cauchy (Filter.map (partialSum T x h θ ω) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
    obtain ⟨R,hR,p⟩ := small_remainder x h he
    let S := Set.Ici (4*(R:ℝ)^2+2)
    refine ⟨partialSum T x h θ ω '' S,image_mem_map (eventually_ge_atTop _),?_⟩
    rintro _ ⟨L,hL,rfl⟩ _ ⟨M,hM,rfl⟩
    exact (uniform_tail hd ht hw hR hM hL θ x h).trans_lt p
  obtain ⟨v,k⟩ := cauchy_map_iff_exists_tendsto.mp y
  rwa [harmonic,k.limUnder_eq]

theorem uniform_spectrum (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (θ : ℝ) :
    TendstoUniformlyOn (fun M ω => partialSum T x h θ ω M)
      (harmonic T x h θ) atTop (Set.Icc (0:ℝ) (1/2)) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨R,hR,p⟩ := small_remainder x h he
  filter_upwards [eventually_ge_atTop (4*(R:ℝ)^2+2)] with M hM
  intro ω hw
  refine lt_of_le_of_lt (le_of_tendsto
    ((converges hd ht hw x h θ).dist tendsto_const_nhds) ?_) p
  filter_upwards [eventually_ge_atTop (4*(R:ℝ)^2+2)] with L hL
  exact uniform_tail hd ht hw hR hM hL θ x h

theorem harmonic_cont (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (θ : ℝ) :
    ContinuousOn (harmonic T x h θ) (Set.Icc (0:ℝ) (1/2)) := by
  apply (uniform_spectrum hd ht x h θ).continuousOn
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (0:ℝ)] with M p
  exact (osc_cont hd ht x h θ p).continuousOn

theorem harmonic_dc (hd : dimensions d) (ht : 0 < T) (x h : Fin d → ℝ) (θ : ℝ) :
    Tendsto (harmonic T x h θ) (𝓝[>] 0) (𝓝 (cos θ * coefficient x h)) := by
  have p : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  have v : harmonic T x h θ 0 = cos θ * coefficient x h := by
    apply tendsto_nhds_unique (converges hd ht p x h θ)
    change Tendsto (fun M => ∫ t in (0:ℝ)..M, cos (θ+0*t)*ordered T x h t) _ _
    simpa only [zero_mul,add_zero,intervalIntegral.integral_const_mul] using
      (ordinary hd ht x h).const_mul (cos θ)
  rw [← v]
  have c : Tendsto (harmonic T x h θ) (𝓝[Set.Icc (0:ℝ) (1/2)] 0) _ :=
    harmonic_cont hd ht x h θ 0 p
  rw [nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ) < 1/2)] at c
  exact c.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

end PureHeat.Frequency
