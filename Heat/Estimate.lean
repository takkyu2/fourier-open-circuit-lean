module

public import Heat.Stage

/-! Joint propagation of means and the covariance bound for a current record and all terminal weights. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats

open Circuit Classical
variable {X E Ω : Type*} [MeasurableSpace Ω] [Fintype X] {μ : Measure Ω} {s : Ω → Config X E}
  {r : Ω → ℝ} {M C D : ℝ}

def observe (s : Ω → Config X E) (r : Ω → ℝ) (a : ℝ) (c : Coeff X) (z : Ω) :=
  a * r z + point c (s z)

structure Estimate (μ : Measure Ω) (s : Ω → Config X E) (r : Ω → ℝ) (M C D : ℝ)
    : Prop extends Stage μ s r where
  positive : 0 ≤ M
  slack : 4*M^2 ≤ C
  bounded : ∀ i, |mean μ s i| ≤ M
  variance : ∀ (a : ℝ) (c : Coeff X), var μ (observe s r a c) ≤ C*size c + a^2*D

theorem Stage.point_lp (h : Stage μ s r) (c : Coeff X) :
    MemLp (fun z => point c (s z)) 2 μ :=
  memLp_finsetSum univ (fun i _ => (h.lp i).const_mul (c i))

theorem Stage.observe_lp (h : Stage μ s r) (a : ℝ) (c : Coeff X) :
    MemLp (observe s r a c) 2 μ := (h.lpRec.const_mul a).add (h.point_lp c)

theorem Estimate.coeff (h : Estimate μ s r M C D) (c : Coeff X) :
    var μ (fun z => point c (s z)) ≤ C*size c := by
  have q := h.variance 0 c
  unfold observe at q
  simpa using q

theorem Estimate.record (h : Estimate μ s r M C D) :
    var μ r ≤ D := by
  have q := h.variance 1 (fun _ => 0)
  unfold observe point dot at q
  simpa [size] using q

variable (w : Wiring X E) (e : E) [IsProbabilityMeasure μ]

theorem Stage.cancel (h : Stage μ s r) (a : ℝ) (c : Coeff X) :
    cov μ (observe s r a c) (fun z => noise w e (s z)) = 0 :=
  h.past.orth w e (fun x => a*x.2 + dot c x.1) (by fun_prop)
    ((h.observe_lp a c).integrable_mul (h.lp_noise w e))

theorem Stage.orth_var (h : Stage μ s r) (a : ℝ) (c : Coeff X) (l : ℝ) :
    var μ (fun z => observe s r a c z + l*noise w e (s z)) =
      var μ (observe s r a c) + l^2*ms μ (fun z => noise w e (s z)) := by
  have p := h.observe_lp a c
  have q := h.lp_noise w e
  have e₀ : avg μ (fun z => noise w e (s z)) = 0 := h.past.noise_zero w e (int_of_lp q)
  have r' : MemLp (fun z => observe s r a c z + l*noise w e (s z)) 2 μ := p.add (q.const_mul _)
  rw [var_eq r',avg_add p (q.const_mul _),avg_scale,e₀,mul_zero,add_zero,
    ms_add p (q.const_mul _),cov_mul_right,h.cancel w e,ms_const_mul,var_eq p]
  ring

theorem Estimate.noise_bound (h : Estimate μ s r M C D) :
    ms μ (fun z => noise w e (s z)) ≤ C/4 := by
  let f := fun z => value (A w e) (s z) + value (B w e) (s z)
  have l : MemLp f 2 μ := (h.lp _).add (h.lp _)
  have p := h.coeff (twin w e)
  rw [twin_size] at p
  simp only [twin_point] at p
  change var μ f ≤ _ at p
  have m : |avg μ f| ≤ M+M := by
    unfold f
    rw [avg_add (h.lp _) (h.lp _)]
    exact (abs_add_le ..).trans (add_le_add (h.bounded _) (h.bounded _))
  have z := sq_le_sq.mpr (m.trans (le_abs_self _))
  rw [var_eq l] at p
  have q := h.past.noise_square w e (h.lp_noise w e).integrable_sq
  rw [integral_div] at q
  change ms μ (fun z => noise w e (s z)) = ms μ f / 12 at q
  linarith [h.slack]

theorem Estimate.mean_bound (h : Estimate μ s r M C D) (i : Port X) :
    |mean μ (fun z => pulse w e (s z)) i| ≤ M := by
  have p := ((h.toStage.reset 1).average w e)
  simp only [← mean_eq] at p
  have k : |(1/2:ℝ)*(mean μ s (A w e) + mean μ s (B w e))| ≤ M := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp (h.bounded (A w e)),abs_le.mp (h.bounded (B w e))]
  by_cases hi : i = A w e ∨ i = B w e
  · rcases hi with rfl|rfl
    · rwa [p.1]
    · rwa [p.2]
  · obtain ⟨hi,hj⟩ := not_or.mp hi
    simp only [mean,pulse_off w e _ hi hj]
    exact h.bounded i

theorem Estimate.pass (h : Estimate μ s r M C D) (l : ℝ) :
    Estimate μ (fun z => pulse w e (s z)) (fun z => r z + l * transfer w e (s z))
      M C (D + C*l^2) := by
  refine ⟨h.toStage.tally w e l,h.positive,h.slack,h.mean_bound w e,?_⟩
  intro a c
  let k := c (A w e)-c (B w e)-a*l
  have eq : observe (fun z => pulse w e (s z)) (fun z => r z + l * transfer w e (s z)) a c =
      (fun z => observe s r a (pull w e c (a*l)) z + k*noise w e (s z)) := by
    ext z
    unfold observe k
    linarith [backward w e c (a*l) (s z)]
  rw [eq,h.toStage.orth_var]
  have p := mul_le_mul_of_nonneg_left (h.noise_bound w e) (sq_nonneg k)
  have q := mul_le_mul_of_nonneg_left (pull_energy w e c (a*l))
    (show 0 ≤ C by linarith [h.slack,sq_nonneg M])
  unfold k at p ⊢
  linarith [h.variance a (pull w e c (a*l))]

end PureHeat.Stats
