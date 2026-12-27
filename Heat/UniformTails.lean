module

public import Heat.Truncated

/-! A Cauchy estimate uniform all the way down to zero frequency. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

def remainder (x h : Fin d → ℝ) (R : ℕ) :=
  Reply.weight x * (5604*Reply.weight h/R)

theorem harmonic_difference (hd : dimensions d) (ht : 0 < T)
    (hw : ω ∈ Set.Ioc (0:ℝ) (1/2)) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (q : M ≤ L) (θ : ℝ) (x h : Fin d → ℝ) :
    dist (partialSum T x h θ ω L) (partialSum T x h θ ω M) ≤ remainder x h R := by
  rw [Real.dist_eq,partialSum,Process.primitive,Process.primitive,
    intervalIntegral.integral_interval_sub_left (osc_int hd ht _ _ _ _ L) (osc_int hd ht _ _ _ _ M)]
  exact bulk_tail hd ht hw.1 hw.2 hR hM q θ x h

theorem uniform_tail (hd : dimensions d) (ht : 0 < T)
    (hw : ω ∈ Set.Icc (0:ℝ) (1/2)) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (hL : 4*(R:ℝ)^2+2 ≤ L) (θ : ℝ) (x h : Fin d → ℝ) :
    dist (partialSum T x h θ ω L) (partialSum T x h θ ω M) ≤ remainder x h R := by
  have p : 0 ≤ M := by nlinarith [sq_nonneg (R:ℝ)]
  have r : 0 ≤ L := by nlinarith [sq_nonneg (R:ℝ)]
  let v := fun ω => dist (partialSum T x h θ ω L) (partialSum T x h θ ω M)
  have z : Continuous v := (osc_cont hd ht x h θ r).dist (osc_cont hd ht x h θ p)
  change v ω ≤ _
  apply closure_minimal (s:=Set.Ioc (0:ℝ) (1/2)) (t:={u | v u ≤ remainder x h R}) _
    (isClosed_le z continuous_const) (by rwa [closure_Ioc (by norm_num : (0:ℝ) ≠ 1/2)])
  intro u hu
  change dist _ _ ≤ _
  rcases le_total M L with q|q
  · exact harmonic_difference hd ht hu hR hM q θ x h
  · rw [dist_comm]
    exact harmonic_difference hd ht hu hR hL q θ x h

omit [NeZero d] in
theorem small_remainder (x h : Fin d → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, 0 < R ∧ remainder x h R < ε := by
  obtain ⟨R,u⟩ := exists_nat_gt (max (Reply.weight x*(5604*Reply.weight h)/ε) 0)
  have r := lt_of_le_of_lt (le_max_right _ _) u
  refine ⟨R,by exact_mod_cast r,?_⟩
  rw [remainder,← mul_div_assoc,div_lt_iff₀ r,mul_comm ε]
  exact (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) u)

end PureHeat.Frequency
