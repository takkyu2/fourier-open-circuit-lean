module

public import Heat.SingleBond
public import Heat.InitialGibbs

/-! The one-dimensional measured Fourier law, with the physical Gibbs probability. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

/- `Lattice.MeanSquare` is defined in Heat.Specification.
Thermodynamic volume first, then diffusive scaling. No relation between the side lengths. -/

/-- The open line has only one crossing in dimension one, at any prescribed macroscopic site. -/
theorem fourier_one_local {T : Temperature 1} (g : Range T m U)
    {A : ℝ → Temperature 1} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    {p : ℝ → Sites 1} {v : Space 1}
    (hp : Tendsto (fun R => position R (p R)) atTop (𝓝 v)) :
    ScaledMS U A (physicalBond τ p) (-(Vgrad T τ 0 v/2)) := by
  intro ε he
  filter_upwards [moving_bond g qA hT hk ht hp he] with R hR
  filter_upwards [hR] with l hl
  refine localGibbs_accuracy one_dim (qA.bounds R) (measurable_const.mul (amount_meas one_dim _ _ _)) ?_
  intro a
  unfold Gibbs.slice
  simp only [Function.comp_apply,physicalBond,amount_enter one_dim]
  exact hl a.2

theorem fourier_one {T : Temperature 1} (g : Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    {p : ℝ → Sites 1} {v : Space 1}
    (hp : Tendsto (fun R => position R (p R)) atTop (𝓝 v)) :
    MeanSquare U T (physicalBond τ p) (-(Vgrad T τ 0 v/2)) :=
  fourier_one_local g (.const g) hT hk ht hp

end PureHeat.Lattice
