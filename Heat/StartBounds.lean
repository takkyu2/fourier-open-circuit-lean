module

public import Heat.Rows
public import Heat.Perturb

/-! Uniform bounds for Gibbs starting sections after the initial matching. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

variable {m : ℝ} {T : X → ℝ} [Fintype X] [Fintype E]

theorem row_bound (h : Blend w S F) (g : Range T m U) (i : Port X) :
    ∑ j, |cc (localLaw U T F) (exitPort w S i) (exitPort w S j)| ≤ 2*second m U := by
  have := local_prob h g
  obtain ⟨L,b,hi⟩ := blocks w S i
  have a := local_L2 h g
  have v := local_second h g
  have r : 0 ≤ second m U := (ms_pos _ _).trans (v i)
  rw [← sum_subset (subset_univ L) (fun j _ hj => by
    rw [cc_eq (a i) (a j)]
    have f := local_cross h g b hi hj
    unfold mean at f
    unfold exitPort
    rw [f,sub_self,abs_zero])]
  refine (sum_le_sum (fun j _ => cc_abs (a i) (a j) (v i) (v j))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.small) r

def cap (m U : ℝ) := Real.sqrt (second m U)
def budget (m U : ℝ) := 4*(cap m U)^2 + 2*second m U

theorem cap_mean (h : Blend w S F) (g : Range T m U) (i : Port X) :
    |mean (localLaw U T F) (post w S) i| ≤ cap m U := by
  have := local_prob h g
  have l := local_L2 h g i
  have z : 0 ≤ var (localLaw U T F) (exitPort w S i) := ms_pos ..
  rw [var_eq l] at z
  exact Real.le_sqrt_of_sq_le (by
    change |avg (localLaw U T F) (exitPort w S i)|^2 ≤ second m U
    rw [sq_abs];linarith [local_second h g i])

end PureHeat.Gibbs
