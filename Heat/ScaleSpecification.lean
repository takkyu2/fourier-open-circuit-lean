module

public import Heat.Specification

/-! Scale-dependent smooth cutoffs and ordered limits of actual mean square errors. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

namespace Spatial
open PureHeat.Lattice Stats
variable {d : ℕ}
def Regularization (T : Temperature d) (A : ℝ → Temperature d) (m U b : ℝ) :=
  (∀ R, Gibbs.Range (A R) m U ∧ HasCompactSupport (fun x => A R x - b)) ∧
  ∀ R ≥ 1, ∃ f : Space d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x,
    f x ∈ Set.Icc (0:ℝ) 1 ∧ (‖x‖ ≤ R^2 → f x = 1) ∧ (R^2+1 ≤ ‖x‖ → f x = 0) ∧
    A R x = b + f x * (T x-b)
def Ordered (U : ℝ) (A : ℝ → Temperature d)
    (F : ℝ → (l : Size d) → Sample (geometry l) → ℝ) (a : ℝ) :=
  ∃ w : ℝ → ℝ, (∀ R > 0, Tendsto (fun l =>
    ms (localGibbs l U (A R) R) (fun z => F R l z - a)) (volumes d) (𝓝 (w R))) ∧
    Tendsto w atTop (𝓝 0)
end Spatial

end PureHeat
