module

public import Heat.WholeSpace

/-! The classical heat equation for arbitrary bounded continuous initial temperatures. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


variable {d : ℕ} {τ : ℝ}

theorem global_first (T : Temperature d) (ht : 0 < τ) (x : Space d) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun u => theta T (bumpAt j x u) τ) (blur (kx j) T τ (bumpAt j x s)) s := by
  simp only [convolution T.continuous _ ht]
  exact blur_deriv (kernel_mod d) (kx_mod j) T ht (kernel_cont _) (kx_cont j _) x j
    (fun r y => kernel_x j τ x y r) s

theorem global_grad (T : Temperature d) (ht : 0 < τ) (x : Space d) (j : Fin d) :
    gradT T x τ j = blur (kx j) T τ x := by
  simpa [gradT,partialAt] using (global_first T ht x j 0).deriv

theorem global_slope (T : Temperature d) (ht : 0 < τ) (x : Space d) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun u => theta T (bumpAt j x u) τ) (gradT T (bumpAt j x s) τ j) s := by
  rw [global_grad T ht]
  exact global_first T ht x j s

theorem global_second (T : Temperature d) (ht : 0 < τ) (x : Space d) (j : Fin d) :
    HasDerivAt (deriv (fun u => theta T (bumpAt j x u) τ)) (blur (kxx j) T τ x) 0 := by
  rw [show deriv (fun u => theta T (bumpAt j x u) τ) =
      fun u => blur (kx j) T τ (bumpAt j x u) from
    funext fun u => (global_first T ht x j u).deriv]
  simpa using blur_deriv (kx_mod j) (kxx_mod j) T ht (kx_cont j _) (kxx_cont j _) x j
    (fun r y => kernel_xx j τ x y r) 0

theorem global_heat_equation (T : Temperature d) (x : Space d) (ht : 0 < τ) :
    HasDerivAt (theta T x)
      ((1/4:ℝ)*∑ j, deriv (deriv (fun s => theta T (bumpAt j x s) τ)) 0) τ := by
  have eq (j) := (global_second T ht x j).deriv
  simp_rw [eq]
  have a : blur kt T τ x = (1/4:ℝ)*∑ j, blur (kxx j) T τ x := by
    have h (j : Fin d) (_ : j ∈ univ) := (kxx_mod j).int T ht (kxx_cont j _) x
    unfold blur
    simp_rw [kernel_heat,mul_assoc,sum_mul]
    rw [integral_const_mul,integral_finsetSum _ h]
  rw [← a]
  exact theta_deriv T ht x

end PureHeat.Lattice
