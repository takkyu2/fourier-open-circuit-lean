module

public import Heat.WeightedRates
public import Heat.Blocks

/-! Laplace tests of the full momentum field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

/-- Exponential cylinder monomials, with repetitions allowed. -/
inductive Ray {X : Type} : (Coeff X → ℝ) → Prop where
  | unit : Ray (fun _ => 1)
  | place (i : Port X) {s : ℝ} (h : 0 ≤ s) {H : Coeff X → ℝ} (r : Ray H) :
      Ray (fun z => H z * wave s (z i))

theorem Ray.multiply (a : Ray H) (b : Ray K) : Ray (fun z => H z * K z) := by
  induction b with
  | unit => simpa
  | place i h _ ih => simpa only [← mul_assoc] using ih.place i h

theorem Ray.atPort (i : Port X) (h : 0 ≤ s) : Ray (fun z => wave s (z i)) := by
  simpa using (Ray.unit.place i h)

theorem Ray.cont (h : Ray H) : Continuous H := by
  induction h with
  | unit => exact continuous_const
  | place i h _ ih => exact ih.mul ((wave_cont _).comp (continuous_apply _))

theorem Ray.rename (h : Ray H) (σ : Port X → Port X) :
    Ray (fun z => H (z ∘ σ)) := by
  induction h with
  | unit => exact Ray.unit
  | place i h _ ih => exact ih.place (σ i) h

theorem Ray.bound (h : Ray H) {z : Coeff X} (p : ∀ i, 0 ≤ z i) :
    |H z| ≤ 1 := by
  induction h with
  | unit => simp
  | place i h _ ih =>
    have q := wave_range h (p i)
    rw [abs_mul,abs_of_nonneg q.1]
    exact (mul_le_mul ih q.2 q.1 zero_le_one).trans (by norm_num)

def Avoid (i j : Port X) (H : Coeff X → ℝ) :=
  ∀ x y : Coeff X, (∀ k, k ≠ i → k ≠ j → x k = y k) → H x = H y

def flat (x : Config X E) : Coeff X := fun i => value i x

@[fun_prop] theorem flat_meas : Measurable (flat (X:=X) (E:=E)) :=
  Measurable.of_eval fun i => value_meas i

theorem Ray.size (h : Ray H) {x : Config X E} (p : safe x) : |H (flat x)| ≤ 1 :=
  h.bound (fun i => (value_positive p i).le)

def read (T : ℝ) (F : Config X E → ℝ) (H : Coeff X → ℝ) : ℝ :=
  ∫ x, F x * H (flat x) ∂eqLaw X E T

end PureHeat.Ergodic
