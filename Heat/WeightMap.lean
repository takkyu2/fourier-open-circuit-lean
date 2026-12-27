module

public import Heat.Accuracy
public import Heat.Tilt

/-! Tilting commutes with measure-preserving changes of section. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {ν : Measure A} {w f : Ω → ℝ}
  {m ε : ℝ} [IsProbabilityMeasure μ]

theorem Weight.iff_int (h : Weight μ w) :
    Integrable f (tilt μ w) ↔ Integrable (fun z => w z * f z) μ := by
  rw [tilt,integrable_withDensity_iff_integrable_smul'
    (h.meas.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e (z) : (ENNReal.ofReal (w z / avg μ w)).toReal • f z = w z * f z / avg μ w := by
    rw [ENNReal.toReal_ofReal (div_nonneg (h.pos z).le h.mass.le),smul_eq_mul]
    ring
  simp only [e]
  constructor
  · intro p
    simpa only [div_mul_cancel₀ _ h.mass.ne'] using p.mul_const (avg μ w)
  · exact fun p => p.div_const _

variable [IsProbabilityMeasure ν] {u g : A × Ω → ℝ}

def slice (u : A × Ω → ℝ) (a : A) (z : Ω) := u (a,z)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem tilt_mp {π : Ω → A} {v : A → ℝ} (hp : MeasurePreserving π μ ν)
    (hv : Measurable v) :
    MeasurePreserving π (tilt μ (v ∘ π)) (tilt ν v) := by
  refine ⟨hp.measurable,?_⟩
  have m : avg μ (v ∘ π) = avg ν v := expect_push hp hv
  ext s hs
  rw [Measure.map_apply hp.measurable hs,tilt,tilt,withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs,m]
  have q := setLIntegral_map (μ:=μ) hs (hv.div_const (avg ν v)).ennreal_ofReal hp.measurable
  rw [hp.map_eq] at q
  exact q.symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem mp_accuracy {π : Ω → A} {v : A → ℝ} (hp : MeasurePreserving π μ ν)
    (hv : Measurable v) (h : Accuracy μ (v ∘ π) m ε) : Accuracy ν v m ε := by
  constructor
  · rw [← hp.map_eq,memLp_map_measure_iff hv.aestronglyMeasurable hp.measurable.aemeasurable]
    exact h.lp
  · have e := expect_push hp (g:=fun z => (v z-m)^2) (by fun_prop)
    exact e.symm.trans_le h.bound

omit [IsProbabilityMeasure ν] in
theorem product_weight (h : Measurable u) (k : ∀ a, Weight μ (slice u a)) :
    Weight (ν.prod μ) u := by
  refine ⟨h,fun x => (k x.1).pos x.2,?_⟩
  rw [ae_iff]
  change (ν.prod μ) {z | u z ≤ 1}ᶜ = 0
  rw [Measure.prod_apply (measurableSet_le h measurable_const).compl]
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) (ae_of_all _ ?_)) (by simp)
  intro a
  exact ae_iff.mp (k a).bound


/-- The mass of each angular fibre may vary. The bound survives normalization. -/
theorem mixed_accuracy (h : Measurable u) (k : ∀ a, Weight μ (slice u a))
    (mG : Measurable g) (hy : ∀ a, Accuracy (tilt μ (slice u a)) (slice g a) m ε) :
    Accuracy (tilt (ν.prod μ) u) g m ε := by
  have w := product_weight (ν:=ν) h k
  have := w.prob
  let F (x : A × Ω) := u x*(g x-m)^2
  have hf : Measurable F := by unfold F; fun_prop
  have f (a) : Integrable (slice F a) μ := by
    have := (k a).prob
    exact (k a).iff_int.mp (((hy a).lp.sub (memLp_const m)).integrable_sq)
  have fp (z) : 0 ≤ F z := mul_nonneg (w.pos _).le (sq_nonneg _)
  have b (a : A) : (∫ z, F (a,z) ∂μ) ≤ ε*(∫ z, u (a,z) ∂μ) := by
    have y := (hy a).bound
    change avg (tilt μ (slice u a)) (fun z => (slice g a z-m)^2) ≤ ε at y
    rw [(k a).expect,div_le_iff₀ (k a).mass] at y
    exact y
  have p := w.int.integral_prod_left.const_mul ε
  have l : Integrable F (ν.prod μ) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨ae_of_all _ f,?_⟩
    simp only [Real.norm_eq_abs,fun z => abs_of_nonneg (fp z)]
    refine p.mono hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with a
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun z => fp _),Real.norm_eq_abs]
    exact (b a).trans (le_abs_self _)
  have j : MemLp (fun z => g z - m) 2 (tilt (ν.prod μ) u) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop),w.iff_int]
    exact l
  refine ⟨by simpa [Pi.add_def] using j.add (memLp_const m),?_⟩
  change avg (tilt (ν.prod μ) u) (fun z => (g z-m)^2) ≤ ε
  rw [w.expect,div_le_iff₀ w.mass]
  change (∫ z, F z ∂ν.prod μ) ≤ ε*(∫ z, u z ∂ν.prod μ)
  rw [integral_prod _ l,integral_prod _ w.int,← integral_const_mul]
  exact integral_mono l.integral_prod_left p b

end PureHeat.Gibbs
