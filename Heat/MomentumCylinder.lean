module

public import Heat.GraphSwap

/-! Finite Laplace monomials and their equal-parameter diagonal. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

/-- Finite Laplace monomial in momentum space. -/
def cyl (J : Finset (Port X)) (r z : Coeff X) := ∏ i ∈ J, wave (r i) (z i)

theorem cyl_insert (g : i ∉ J) (r z : Coeff X) :
    cyl (insert i J) r z = cyl J r z * wave (r i) (z i) :=
  (prod_insert g).trans (mul_comm ..)

theorem cyl_ray (h : ∀ i ∈ J, 0 ≤ r i) : Ray (cyl J r) := by
  induction J using Finset.induction_on with
  | empty => simpa [show cyl (∅ : Finset (Port X)) r = fun _ => 1 from by ext;simp [cyl]]
      using (Ray.unit (X:=X))
  | @insert i J a ih =>
    rw [show cyl (insert i J) r = _ from funext (cyl_insert a r)]
    exact (ih fun j b => h _ (mem_insert_of_mem b)).place i (h _ (mem_insert_self ..))

theorem cyl_avoid (p : i ∉ J) (q : j ∉ J) (r : Coeff X) : Avoid i j (cyl J r) := by
  intro x y h
  exact prod_congr rfl fun k hk => congrArg (wave (r k))
    (h _ (fun e => p (e ▸ hk)) (fun e => q (e ▸ hk)))

theorem cyl_match {q : Coeff X} (h : ∀ i ∈ J, r i = q i) : cyl J r = cyl J q := by
  ext z
  exact prod_congr rfl fun i hi => by rw [h i hi]

theorem cyl_const (J : Finset (Port X)) (s : ℝ) (z : Coeff X) :
    cyl J (fun _ => s) z = wave s (∑ i ∈ J, z i) := by
  induction J using Finset.induction_on with
  | empty => simp [cyl,wave]
  | @insert i J h ih => rw [cyl_insert h,sum_insert h,ih,wave_add,mul_comm]

end PureHeat.Ergodic
