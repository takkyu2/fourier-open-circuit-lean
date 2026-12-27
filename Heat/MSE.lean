module

public import Heat.Ensemble

/-! Real second moments. Elementary bounds used for end effects. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f g h : Ω → ℝ}

theorem ms_pos (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ ms μ f :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem ms_zero (μ : Measure Ω) : ms μ (fun _ => 0) = 0 := by simp [ms]

theorem ms_const_mul (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) :
    ms μ (fun z => a * f z) = a^2 * ms μ f := by
  simp only [ms, mul_pow,integral_const_mul]

theorem ms_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ms μ (fun z => f z + g z) = ms μ f + ms μ g + 2 * cov μ f g := by
  have h₁ : Integrable (fun z => f z^2 + g z^2) μ := hf.integrable_sq.add hg.integrable_sq
  have h₂ : Integrable (fun z => f z * g z) μ := hf.integrable_mul hg
  have e (z) : (f z + g z)^2 = (f z^2 + g z^2) + 2 * (f z*g z) := by ring
  unfold ms cov
  simp_rw [e]
  rw [integral_add h₁ (h₂.const_mul 2),integral_add hf.integrable_sq hg.integrable_sq,
    integral_const_mul]

theorem ms_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ms μ (fun z => f z - g z) = ms μ f + ms μ g - 2 * cov μ f g := by
  have h₁ : Integrable (fun z => f z^2 + g z^2) μ := hf.integrable_sq.add hg.integrable_sq
  have h₂ : Integrable (fun z => f z * g z) μ := hf.integrable_mul hg
  have e (z) : (f z - g z)^2 = (f z^2 + g z^2) - 2 * (f z*g z) := by ring
  unfold ms cov
  simp_rw [e]
  rw [integral_sub h₁ (h₂.const_mul 2),integral_add hf.integrable_sq hg.integrable_sq,
    integral_const_mul]

theorem ms_add_bound (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ms μ (fun z => f z + g z) ≤ 2 * (ms μ f + ms μ g) := by
  linarith [ms_add hf hg,ms_sub hf hg,ms_pos μ (fun z => f z - g z)]

theorem ms_sub_bound (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ms μ (fun z => f z - g z) ≤ 2 * (ms μ f + ms μ g) := by
  linarith [ms_add hf hg,ms_sub hf hg,ms_pos μ (fun z => f z + g z)]

theorem cov_symm (μ : Measure Ω) (f g : Ω → ℝ) : cov μ f g = cov μ g f := by
  unfold cov
  simp_rw [mul_comm (f _) (g _)]

theorem cov_self (μ : Measure Ω) (f : Ω → ℝ) : cov μ f f = ms μ f := by simp only [ms,cov,sq]

theorem cov_mul_left (μ : Measure Ω) (f g : Ω → ℝ) (a : ℝ) :
    cov μ (fun z => a * f z) g = a * cov μ f g := by
  simp only [cov,mul_assoc,integral_const_mul]

theorem cov_mul_right (μ : Measure Ω) (f g : Ω → ℝ) (a : ℝ) :
    cov μ f (fun z => a * g z) = a * cov μ f g := by
  rw [cov_symm,cov_mul_left,cov_symm μ g]

theorem cov_add_left (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    cov μ (fun z => f z + g z) h = cov μ f h + cov μ g h := by
  simp only [cov,add_mul]
  exact integral_add (f := fun z => f z*h z) (g := fun z => g z*h z)
    (hf.integrable_mul hh) (hg.integrable_mul hh)

theorem cov_sub_left (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    cov μ (fun z => f z - g z) h = cov μ f h - cov μ g h := by
  simp only [cov,sub_mul]
  exact integral_sub (f := fun z => f z*h z) (g := fun z => g z*h z)
    (hf.integrable_mul hh) (hg.integrable_mul hh)

theorem cov_add_right (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    cov μ f (fun z => g z + h z) = cov μ f g + cov μ f h := by
  rw [cov_symm,cov_add_left hg hh hf,cov_symm μ g,cov_symm μ h]

theorem cov_sub_right (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    cov μ f (fun z => g z - h z) = cov μ f g - cov μ f h := by
  rw [cov_symm,cov_sub_left hg hh hf,cov_symm μ g,cov_symm μ h]

theorem cov_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cov μ f g ^ 2 ≤ ms μ f * ms μ g := by
  have a (t : ℝ) : 0 ≤ t^2 * ms μ f + ms μ g + 2*(t*cov μ f g) := by
    have b := ms_pos μ (fun z => t*f z + g z)
    rwa [ms_add (hf.const_mul t) hg,ms_const_mul,cov_mul_left] at b
  rcases (ms_pos μ f).eq_or_lt with h|h
  · rw [← h, zero_mul]
    by_cases e : cov μ f g = 0
    · simp [e]
    have c := a ((-ms μ g - 1) / cov μ f g)
    rw [← h, mul_zero,zero_add,div_mul_cancel₀ _ e] at c
    linarith [ms_pos μ g]
  · have c := a (-cov μ f g / ms μ f)
    field_simp at c
    nlinarith

theorem ms_diff (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |ms μ f - ms μ g| ≤ ms μ (fun z => f z - g z) +
      2 * Real.sqrt (ms μ g * ms μ (fun z => f z - g z)) := by
  let h := fun z => f z - g z
  have hh : MemLp h 2 μ := hf.sub hg
  have e : ms μ f = ms μ g + ms μ h + 2 * cov μ g h := by
    rw [← ms_add hg hh,show (fun z => g z + h z) = f by ext;dsimp [h];ring]
  have b := Real.le_sqrt_of_sq_le (cov_sq hg hh)
  have b' := Real.le_sqrt_of_sq_le (show (-cov μ g h)^2 ≤ ms μ g * ms μ h by rw [neg_sq];exact cov_sq hg hh)
  change |ms μ f - ms μ g| ≤ ms μ h + 2 * Real.sqrt (ms μ g * ms μ h)
  rw [abs_le]
  constructor <;> linarith [ms_pos μ h]

variable {I J : Type*}

theorem cov_sum_left (s : Finset I) {u : I → Ω → ℝ}
    (hu : ∀ i ∈ s, MemLp (u i) 2 μ) (hg : MemLp g 2 μ) :
    cov μ (fun z => ∑ i ∈ s, u i z) g = ∑ i ∈ s, cov μ (u i) g := by
  simp only [cov, sum_mul]
  exact integral_finsetSum s (f := fun i z => u i z * g z) (fun i hi => (hu i hi).integrable_mul hg)

theorem cov_sum_right (s : Finset I) {u : I → Ω → ℝ}
    (hf : MemLp f 2 μ) (hu : ∀ i ∈ s, MemLp (u i) 2 μ) :
    cov μ f (fun z => ∑ i ∈ s, u i z) = ∑ i ∈ s, cov μ f (u i) := by
  simp only [cov, mul_sum]
  exact integral_finsetSum s (f := fun i z => f z * u i z) (fun i hi => hf.integrable_mul (hu i hi))

theorem ms_orthogonal (s : Finset I) {u : I → Ω → ℝ}
    (hu : ∀ i ∈ s, MemLp (u i) 2 μ) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov μ (u i) (u j) = 0) :
    ms μ (fun z => ∑ i ∈ s, u i z) = ∑ i ∈ s, ms μ (u i) := by
  rw [← cov_self,cov_sum_left s hu (memLp_finsetSum s hu)]
  refine sum_congr rfl fun i hi => ?_
  rw [cov_sum_right s (hu i hi) hu,sum_eq_single_of_mem i hi,cov_self]
  exact fun j hj ne => ho i hi j hj ne.symm

theorem ms_sum_le (s : Finset I) {u : I → Ω → ℝ} (hu : ∀ i ∈ s, MemLp (u i) 2 μ) :
    ms μ (fun z => ∑ i ∈ s, u i z) ≤ s.card * ∑ i ∈ s, ms μ (u i) := by
  have b := memLp_finsetSum s hu
  have h : Integrable (fun z => (s.card:ℝ) * ∑ i ∈ s, u i z ^ 2) μ :=
    (integrable_finsetSum s (f := fun i z => u i z^2)
      (fun i hi => (hu i hi).integrable_sq)).const_mul _
  unfold ms
  rw [← integral_finsetSum s (f := fun i z => u i z ^ 2) (fun i hi => (hu i hi).integrable_sq),
    ← integral_const_mul]
  apply integral_mono b.integrable_sq h
  intro z
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => u i z)

theorem ms_push {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {F : Ω → Ξ}
    (h : MeasurePreserving F μ ν) {g : Ξ → ℝ} (hg : Measurable g) :
    ms μ (fun z => g (F z)) = ms ν g := by
  unfold ms
  rw [← integral_map (f := fun z => g z^2) h.measurable.aemeasurable (by fun_prop),h.map_eq]

end PureHeat
