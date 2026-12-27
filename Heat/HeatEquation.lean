module

public import Heat.Smooth

/-! The classical continuum heat equation at every positive time. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Real
open scoped InnerProductSpace
variable {d : ℕ} {τ : ℝ}

variable {T : Temperature d} {c : ℝ}

theorem first_deriv (hc : HasCompactSupport (fun z => T z - c)) (ht : 0 < τ)
    (x : Space d) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun u => theta T (bumpAt j x u) τ)
      (compactPart T c (kx j τ) (bumpAt j x s)) s := by
  simp only [convolve T c ht]
  exact (part_deriv hc (kernel_cont τ) (kx_cont j τ) x j
    (fun r y => kernel_x j τ x y r) s).const_add c

theorem gradient (hc : HasCompactSupport (fun z => T z - c)) (ht : 0 < τ)
    (x : Space d) (j : Fin d) :
    gradT T x τ j = compactPart T c (kx j τ) x := by
  simpa [gradT,partialAt] using (first_deriv hc ht x j 0).deriv

theorem gradient_slope (h : FlatOutside T) (ht : 0 < τ) (x : Space d) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun u => theta T (bumpAt j x u) τ) (gradT T (bumpAt j x s) τ j) s := by
  obtain ⟨c,hc⟩ := h
  rw [gradient hc ht]
  exact first_deriv hc ht x j s

theorem second_deriv (hc : HasCompactSupport (fun z => T z - c)) (ht : 0 < τ)
    (x : Space d) (j : Fin d) :
    HasDerivAt (deriv (fun u => theta T (bumpAt j x u) τ))
      (compactPart T c (kxx j τ) x) 0 := by
  rw [show deriv (fun u => theta T (bumpAt j x u) τ) =
      (fun u => compactPart T c (kx j τ) (bumpAt j x u)) from
    funext fun u => (first_deriv hc ht x j u).deriv]
  simpa using part_deriv hc (kx_cont j τ) (kxx_cont j τ) x j
    (fun r y => kernel_xx j τ x y r) 0

theorem heat_equation (h : FlatOutside T) (x : Space d) (ht : 0 < τ) :
    HasDerivAt (theta T x)
      ((1/4:ℝ)*∑ j, deriv (deriv (fun s => theta T (bumpAt j x s) τ)) 0) τ := by
  obtain ⟨c,hc⟩ := h
  have eq (j) := (second_deriv hc ht x j).deriv
  simp_rw [eq]
  have a : compactPart T c (kt τ) x = (1/4:ℝ)*∑ j, compactPart T c (kxx j τ) x := by
    let K := tsupport (fun z => T z - c)
    have h (j : Fin d) (_ : j ∈ univ) :
        Integrable (fun y => kxx j τ (y-x) * (T y-c)) (volume.restrict K) :=
      ContinuousOn.integrableOn_compact hc (by fun_prop)
    unfold compactPart
    simp_rw [kernel_heat,mul_assoc,sum_mul]
    rw [integral_const_mul,integral_finsetSum _ h]
  rw [← a]
  exact time_deriv hc ht x

end PureHeat.Lattice
