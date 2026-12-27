module

public import Heat.KernelJet

/-! Passing heat kernel derivatives through the compact perturbation. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Real
open scoped InnerProductSpace
variable {d : ℕ} {τ : ℝ}


variable {T : Temperature d} {c : ℝ}

def compactPart (T : Temperature d) (c : ℝ) (G : Space d → ℝ) (x : Space d) :=
  ∫ y in tsupport (fun z => T z - c), G (y-x) * (T y-c)

theorem convolve (T : Temperature d) (c : ℝ) (ht : 0 < τ) (x : Space d) :
    theta T x τ = c + compactPart T c (kernel τ) x := by
  rw [heat_compact T c x ht,compactPart]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have g : T y - c = 0 := by
    by_contra h
    exact hy (subset_tsupport (fun z => T z - c) h)
  simp [g]

@[fun_prop] theorem bump_cont (j : Fin d) (x : Space d) :
    Continuous (bumpAt j x) := by
  have h : Isometry (bumpAt j x) := Isometry.of_dist_eq fun s u => by
    rw [dist_eq_norm,bump_dist,Real.dist_eq]
  exact h.continuous

@[fun_prop] theorem kx_cont (j : Fin d) (τ : ℝ) : Continuous (kx j τ) := by unfold kx;fun_prop
@[fun_prop] theorem kxx_cont (j : Fin d) (τ : ℝ) : Continuous (kxx j τ) := by unfold kxx;fun_prop
@[fun_prop] theorem kt_cont (τ : ℝ) : Continuous (kt (d:=d) τ) := by unfold kt;fun_prop

theorem part_deriv (hc : HasCompactSupport (fun z => T z - c))
    {G D : Space d → ℝ} (hG : Continuous G) (hD : Continuous D)
    (x : Space d) (j : Fin d) (h : ∀ s y, HasDerivAt (fun u => G (y-bumpAt j x u))
      (D (y-bumpAt j x s)) s) (s : ℝ) :
    HasDerivAt (fun r => compactPart T c G (bumpAt j x r)) (compactPart T c D (bumpAt j x s)) s := by
  refine compact_derivative hc isCompact_Icc
    (Icc_mem_nhds (show s-1 < s by linarith) (show s < s+1 by linarith))
    (f:=fun u y => G (y-bumpAt j x u)*(T y-c))
    (g:=fun u y => D (y-bumpAt j x u)*(T y-c)) ?_ ?_ ?_ ?_
  · intro u _;fun_prop
  · intro u _;fun_prop
  · unfold Function.uncurry;fun_prop
  · exact fun u _ y => (h u y).mul_const _

theorem time_deriv (hc : HasCompactSupport (fun z => T z - c)) (ht : 0 < τ) (x : Space d) :
    HasDerivAt (theta T x) (compactPart T c (kt τ) x) τ := by
  let a := Set.Icc (τ/2) (τ+1)
  have h : a ∈ 𝓝 τ := Icc_mem_nhds (by linarith) (by linarith)
  have p (r : ℝ) (hr : r ∈ a) : 0 < r := by linarith [hr.1]
  have h' : HasDerivAt (fun u => compactPart T c (kernel u) x) (compactPart T c (kt τ) x) τ := by
    refine compact_derivative hc isCompact_Icc h
      (f:=fun u y => kernel u (y-x)*(T y-c)) (g:=fun u y => kt u (y-x)*(T y-c)) ?_ ?_ ?_ ?_
    · intro u _;fun_prop
    · intro u _;fun_prop
    · intro z hz
      have l : 0 < z.1 := p _ hz.1
      apply ContinuousAt.continuousWithinAt
      unfold Function.uncurry kt kernel factor
      fun_prop (disch:=positivity)
    · exact fun u hu y => (kernel_t (p _ hu) (y-x)).mul_const _
  exact (h'.const_add c).congr_of_eventuallyEq
    (eventually_of_mem h fun r hr => convolve T c (p r hr) x)

end PureHeat.Lattice
