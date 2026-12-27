module

public import Heat.Hamiltonian

/-! Inverting the complete symplectic form, including internal and static pairs. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

def dual (D : Frame l →L[ℝ] ℝ) : Frame l :=
  ((fun i => -D (dA i),fun i => D (dB i)),
   ((fun i => D (da i),fun i => -D (dφ i)),fun e => D (dv e),fun e => -D (du e)),
   fun b => D (dR b),fun b => -D (dL b))

def vector (F : Frame l → ℝ) (x : Frame l) := dual (fderiv ℝ F x)
def poisson (F G : Frame l → ℝ) (x : Frame l) := fderiv ℝ F x (vector G x)

theorem expand (v : Frame l) :
    v = (∑ i, ((v.1.1 i) • da i + (v.2.1.1.1 i) • dA i +
               (v.1.2 i) • dφ i + (v.2.1.1.2 i) • dB i)) +
        (∑ e, ((v.2.1.2.1 e) • du e + (v.2.1.2.2 e) • dv e)) +
         ∑ b, ((v.2.2.1 b) • dL b + (v.2.2.2 b) • dR b) := by
  ext i <;> simp [da,dA,dφ,dB,du,dv,dL,dR,Pi.single_apply,Prod.fst_sum,Prod.snd_sum]

theorem form_dual (D : Frame l →L[ℝ] ℝ) (v : Frame l) : form (dual D) v = D v := by
  conv => rhs; rw [expand v]
  simp only [form,dual,skew,map_sum,map_add,map_smul,smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    apply sum_congr rfl <;> intros <;> ring

theorem field_iff (F : Frame l → ℝ) (x v : Frame l) :
    (∀ w, form v w = fderiv ℝ F x w) ↔ v = vector F x :=
  ⟨fun p => nondegenerate v _ (fun w => (p w).trans (form_dual _ w).symm),
    fun p => p.symm ▸ form_dual _⟩

theorem swap_form (x y : Frame l) : form x y = -form y x := by
  simp only [form,skew,neg_add,← sum_neg_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    apply sum_congr rfl <;> intros <;> ring

theorem poisson_swap (F G : Frame l → ℝ) (x : Frame l) :
    poisson F G x = -poisson G F x := by
  rw [poisson,poisson,← form_dual,← form_dual]
  exact swap_form _ _

end PureHeat.Mechanics
