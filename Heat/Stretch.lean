module

public import Heat.Envelope
public import Heat.Weighted

/-! Integrated stretch currents for arbitrary measurable phases. No independence assumptions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical Real
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
    {t u R m U τ σ ε : ℝ} {l : Size d} {T : Temperature d}

variable [Fintype X] {Q : X → ℝ} {ν : Measure (Heights b)}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Sample b} {θ : Ω → X → ℝ} [IsProbabilityMeasure ν]

def coord (b : Moves X d) (Z : Ω → Sample b) (θ : Ω → X → ℝ) (i : X) (t : ℝ) (w : Ω) :=
  displ b (Z w).1.1 i t ((Z w).2,θ w)

omit [Fintype X] [MeasurableSpace Ω] in
theorem coord_eq (b : Moves X d) (Z : Ω → Sample b) (θ : Ω → X → ℝ) (i : X) (t : ℝ) (w : Ω) :
    coord b Z θ i t w = envelope b i t (Z w) * Real.cos (2*π*(θ w i + t)) := rfl

theorem coord_bound (hd : dimensions d) (g : Range Q m U) (hz : MeasurePreserving Z μ (gibbs U Q b ν))
    (hθ : Measurable θ) (ht : ReadTime t) (i : X) :
    Accuracy μ (coord b Z θ i t) 0 (cap m U/π) := by
  have w := env_gibbs (ν:=ν) hd g ht i
  have k := w.lp.comp_measurePreserving hz
  have h : Measurable (coord b Z θ i t) := by
    rw [funext (coord_eq b Z θ i t)]
    exact ((env_meas hd b i t).comp hz.measurable).mul (by fun_prop)
  have f (x) : |coord b Z θ i t x| ≤ |envelope b i t (Z x)| := by
    rw [coord_eq,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have l : MemLp (coord b Z θ i t) 2 μ :=
    k.mono h.aestronglyMeasurable (ae_of_all _ fun x => by simpa using f x)
  refine ⟨l,?_⟩
  simp only [sub_zero]
  refine le_trans (b:=ms μ (fun x => envelope b i t (Z x)))
    (integral_mono l.integrable_sq k.integrable_sq (fun x => sq_le_sq.mpr (f x))) ?_
  rw [ms_push hz (env_meas hd b _ _)]
  simpa using w.bound

theorem shift_bound (hd : dimensions d) (g : Range Q m U) (hz : MeasurePreserving Z μ (gibbs U Q b ν))
    (hθ : Measurable θ) (ht : ReadTime t) (hu : ReadTime u) (i : X) :
    Accuracy μ (shiftFlow b Z θ i t u) 0 (4*(cap m U/π)) := by
  have h : shiftFlow b Z θ i t u =ᵐ[μ] (fun x => coord b Z θ i u x - coord b Z θ i t x) := by
    filter_upwards [hz.quasiMeasurePreserving.ae (safe_gibbs g ν)] with x hx
    simp only [shiftFlow,vel,ite_eq_left hx,coord,displ]
    exact accumulated_speed hd (Z x).1.2 hx i (θ x i) 0 t u
  have l := coord_bound hd g hz hθ ht i
  have r := coord_bound hd g hz hθ hu i
  refine ⟨(r.lp.sub l.lp).ae_eq h.symm,?_⟩
  simp only [sub_zero]
  have c : ms μ (shiftFlow b Z θ i t u) =
      ms μ (fun x => coord b Z θ i u x - coord b Z θ i t x) :=
    integral_congr_ae (h.mono (fun x e => congrArg (fun y : ℝ => y^2) e))
  rw [c]
  refine (ms_sub_bound r.lp l.lp).trans ?_
  have e := l.bound
  have f := r.bound
  simp only [sub_zero] at e f
  linarith

theorem weighted_stretch {I : Type*} (hd : dimensions d) (g : Range Q m U)
    (hz : MeasurePreserving Z μ (gibbs U Q b ν)) (hθ : Measurable θ) (ht : ReadTime t)
    (hu : ReadTime u) (S : Finset I) (c : I → ℝ) (p : I → X) :
    Accuracy μ (fun x => ∑ i ∈ S, c i*shiftFlow b Z θ (p i) t u x)
      0 ((∑ i ∈ S, |c i|)^2*(4*(cap m U/π))) :=
  weighted_zero S c (by unfold cap;positivity)
    (fun i _ => shift_bound hd g hz hθ ht hu (p i))

/-- All bounded macroscopic times considered in pairs. Arbitrary finite signed probes
with ℓ¹ norm at most C/R include a single bond, an open cut and compact spatial tests. -/
theorem stretch_vanish {I : Type*} (hd : dimensions d) (m U : ℝ)
    (ht : 0 ≤ τ) (hu : 0 ≤ σ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ T : Temperature d, Range T m U → ∀ l : Size d, ∀ {A : Type*} [MeasurableSpace A] (μ : Measure A) (Z : A → Sample (geometry l)),
    MeasurePreserving Z μ (localGibbs l U T R) →
    ∀ (θ : A → SitesOf l → ℝ), Measurable θ →
    ∀ (S : Finset I) (c : I → ℝ) (p : I → SitesOf l), ∑ i ∈ S, |c i| ≤ C/R →
    Accuracy μ (fun x => ∑ i ∈ S, c i*shiftFlow (geometry l) Z θ (p i) (R^2*τ) (R^2*σ) x) 0 ε := by
  have h : Tendsto (fun R : ℝ => C/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have k : Tendsto (fun R : ℝ => (C/R)^2*(4*(cap m U/π))) atTop (𝓝 0) := by
    simpa using (h.pow 2).mul_const (4*(cap m U/π))
  filter_upwards [eventual_read ht,eventual_read hu,k.eventually (gt_mem_nhds he)]
    with R r s v T g l A inst μ Z hz θ hθ S c p hS
  refine (weighted_stretch hd (profile_range g l R) (ν:=angles l) hz hθ r s S c p).mono ?_
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS 2)
    (by unfold cap;positivity)).trans v.le

end PureHeat.Lattice
