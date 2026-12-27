module

public import Heat.Mixture

/-! Centering conventions and estimates for non-equilibrium real observables. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

theorem avg_scale (μ : Measure Ω) (c : ℝ) (f : Ω → ℝ) :
    avg μ (fun z => c*f z) = c*avg μ f := integral_const_mul _ _

theorem center_scale (μ : Measure Ω) (c : ℝ) (f : Ω → ℝ) :
    center μ (fun z => c*f z) = fun z => c*center μ f z := by
  ext z; unfold center; rw [avg_scale,mul_sub]

theorem var_scale (μ : Measure Ω) (c : ℝ) (f : Ω → ℝ) :
    var μ (fun z => c*f z) = c^2 * var μ f := by
  rw [var,center_scale,ms_const_mul,var]

theorem var_zero (μ : Measure Ω) : var μ (fun _ => 0) = 0 := by simp [var,center,avg,ms]

variable [IsProbabilityMeasure μ]

theorem int_of_lp (hf : MemLp f 2 μ) : Integrable f μ := hf.integrable (by norm_num)

theorem centered_lp (hf : MemLp f 2 μ) : MemLp (center μ f) 2 μ :=
  hf.sub (memLp_const _)

theorem centered_avg (hf : MemLp f 2 μ) : avg μ (center μ f) = 0 := by
  unfold center avg
  rw [integral_sub (int_of_lp hf) (integrable_const _)]
  simp

theorem var_eq (hf : MemLp f 2 μ) : var μ f = ms μ f - avg μ f ^ 2 := by
  unfold var center
  rw [ms_sub hf (memLp_const _)]
  simp [ms,cov,integral_mul_const,avg]
  ring

theorem var_le (hf : MemLp f 2 μ) : var μ f ≤ ms μ f := by
  rw [var_eq hf]; exact sub_le_self _ (sq_nonneg _)

theorem cc_eq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cc μ f g = cov μ f g - avg μ f * avg μ g := by
  have q : MemLp (fun z => g z - avg μ g) 2 μ := centered_lp hg
  unfold cc center
  rw [cov_sub_left hf (memLp_const _) q,cov_sub_right hf hg (memLp_const _),
    cov_sub_right (memLp_const _) hg (memLp_const _)]
  simp [cov,avg,integral_mul_const,integral_const_mul]

theorem cc_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cc μ f g ^ 2 ≤ var μ f * var μ g := cov_sq (centered_lp hf) (centered_lp hg)

theorem avg_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    avg μ (fun z => f z + g z) = avg μ f + avg μ g := integral_add (int_of_lp hf) (int_of_lp hg)

theorem avg_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    avg μ (fun z => f z - g z) = avg μ f - avg μ g := integral_sub (int_of_lp hf) (int_of_lp hg)

theorem center_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    center μ (fun z => f z + g z) = fun z => center μ f z + center μ g z := by
  ext z; unfold center; rw [avg_add hf hg]; ring

theorem var_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    var μ (fun z => f z + g z) = var μ f + var μ g + 2 * cc μ f g := by
  unfold var cc
  rw [center_add hf hg,ms_add (centered_lp hf) (centered_lp hg)]

theorem var_add_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    var μ (fun z => f z + g z) ≤ 2*(var μ f + var μ g) := by
  rw [var,center_add hf hg]
  exact ms_add_bound (centered_lp hf) (centered_lp hg)

omit [IsProbabilityMeasure μ] in
theorem var_congr (e : f =ᵐ[μ] g) : var μ f = var μ g := by
  have h : avg μ f = avg μ g := integral_congr_ae e
  unfold var ms center
  rw [h]
  exact integral_congr_ae (e.mono fun z hz => by simp only [hz])

theorem avg_sum {I : Type*} {F : I → Ω → ℝ} (S : Finset I) (h : ∀ i ∈ S, MemLp (F i) 2 μ) :
    avg μ (fun z => ∑ i ∈ S, F i z) = ∑ i ∈ S, avg μ (F i) :=
  integral_finsetSum _ fun i hi => int_of_lp (h i hi)

theorem center_sum {I : Type*} {F : I → Ω → ℝ} (S : Finset I) (h : ∀ i ∈ S, MemLp (F i) 2 μ) :
    center μ (fun z => ∑ i ∈ S, F i z) = fun z => ∑ i ∈ S, center μ (F i) z := by
  ext z; unfold center; rw [avg_sum S h,sum_sub_distrib]

theorem avg_square_gap (hf : MemLp f 2 μ) (t : ℝ) :
    ms μ (fun z => f z - t) = var μ f + (avg μ f - t)^2 := by
  rw [var_eq hf,ms_sub hf (memLp_const _)]
  simp [ms,cov,avg,integral_mul_const]
  ring

end PureHeat.Stats
