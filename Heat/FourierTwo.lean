module

public import Heat.Side

/-! The physical Fourier law for arbitrary two-dimensional open segments. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Cut

open PureHeat.Lattice Classical
open scoped InnerProductSpace
variable {R s ε : ℝ} {v : Space 2} {j : Fin 2} {i : Sites 2} {n : ℕ}

variable {l : Segment}

open Stats Gibbs
variable {T : Temperature 2} {τ m U K : ℝ} {B : Size 2}

theorem surface_split (l : Segment) (hT : SlopeBound T K) (ht : 0 ≤ τ) :
    surfaceFlux l T τ = sideIntegral l T τ 0 + sideIntegral l T τ 1 := by
  have a (j : Fin 2) : Continuous (fun s => l.normal j*Vgrad T τ j (arc l s)) :=
    continuous_const.mul ((continuous_Vgrad hT ht j).comp (arc_cont l))
  unfold surfaceFlux sideIntegral continuum
  simp only [Fin.sum_univ_two]
  rw [intervalIntegral.integral_add ((a 0).intervalIntegrable ..) ((a 1).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_neg,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  ring

theorem fourier_two_local (l : Segment) (g : Range T m U)
    {A : ℝ → Temperature 2} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) :
    ScaledMS U A (crossingHeat l τ) (surfaceFlux l T τ) := by
  rw [surface_split l hT ht]
  unfold crossingHeat
  simp only [Fin.sum_univ_two]
  exact (side_law l g qA hT hk ht 0).add two_dim qA.bounds (side_law l g qA hT hk ht 1)

theorem fourier_two (l : Segment) (g : Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) :
    MeanSquare U T (crossingHeat l τ) (surfaceFlux l T τ) :=
  fourier_two_local l g (.const g) hT hk ht

end PureHeat.Cut
