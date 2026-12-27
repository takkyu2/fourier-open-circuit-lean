module

public import Heat.SpinDerivative
public import Heat.Poisson

/-! All canonical oscillator brackets, from the derivatives on the glued manifold. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {α β : Index l} {p q : State l}

def shape (w : ℝ) (i : SitesOf l) (x : Frame l) (r a : ℝ) (D : Frame l →L[ℝ] ℝ) :=
  ∀ v, D v = r * changeOf w true i x v + a * v.1.2 i

variable {D F : Frame l →L[ℝ] ℝ} {c b : ℝ}

theorem shape.zero (p : shape w i x r s D) (j) : (dual D).1.1 j = 0 := by
  simp [dual,p _,changeOf,sumAt,dA,port]

theorem shape.angle (p : shape w i x r s D) (j) :
    (dual D).1.2 j = r * (if i = j then 1 else 0) := by
  simp [dual,p _,changeOf,sumAt,dB,port,Pi.single_apply]

theorem shape.momentum (p : shape w i x r s D) (j) :
    (dual D).2.1.1.2 j = -(s * (if i = j then 1 else 0)) := by
  simp [dual,p _,changeOf,sumAt,dφ,port,Pi.single_apply]

theorem shape.cross (p : shape w i x r s D) (q : shape w j x c b F) :
    D (dual F) = if i = j then s*c - r*b else 0 := by
  rw [p]
  simp only [changeOf,port,q.momentum,q.angle,sumAt,q.zero,ite_true,neg_zero,mul_zero,sum_const_zero]
  by_cases h : i = j
  · simp [h];ring
  simp [h,Ne.symm h]

theorem probe_shape (hd : dimensions d) (p : x ∈ model α) (b : Bool) (i : SitesOf l) :
    shape (radius α) i x (posCoeff b (partE true i (build α x)) (x.1.2 i))
      (rotCoeff b (partE true i (build α x)) (x.1.2 i))
      (fderiv ℝ (probe b i ∘ build α) x) := probe_gradient hd p b i

theorem probe_equal (hd : dimensions d) (p : x ∈ model α) (b : Bool) (i j : SitesOf l) :
    poisson (probe b i ∘ build α) (probe b j ∘ build α) x = 0 := by
  rw [poisson,vector,(probe_shape hd p b i).cross (probe_shape hd p b j)]
  split
  · subst j;ring
  rfl

theorem probe_cross (hd : dimensions d) (p : x ∈ model α) (i j : SitesOf l) :
    poisson (posX i ∘ build α) (momP j ∘ build α) x = if i = j then 1 else 0 := by
  change poisson (probe false i ∘ build α) (probe true j ∘ build α) x = _
  rw [poisson,vector,(probe_shape hd p false i).cross (probe_shape hd p true j)]
  split
  · subst j;exact det_spin (part_positive hd _ _ _) _
  rfl

end PureHeat.Mechanics
