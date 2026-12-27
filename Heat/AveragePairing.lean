module

public import Heat.Connected

/-! Averaging weak equalities and retaining a volume-uniform norm estimate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {I : Type*} {u v : I → Family d}

theorem InL2.sum (s : Finset I) (h : ∀ i, InL2 T (u i)) :
    InL2 T (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact Eventually.of_forall fun _ => ⟨measurable_const,MemLp.zero⟩
  | @insert i s hi ih => rw [sum_insert hi];exact (h i).plus ih

theorem Same.sum (s : Finset I) (x : InL2 T X) (h : ∀ i, InL2 T (u i))
    (k : ∀ i, InL2 T (v i)) (e : ∀ i, Same T X (u i) (v i)) :
    Same T X (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Same.refl _ _ _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (e i).plus ih x (h i) (k i) (InL2.sum s h) (InL2.sum s k)

def ave (f : Fin N → Family d) : Family d :=
  (N:ℝ)⁻¹ • ∑ i, f i

theorem InL2.ave {f : Fin N → Family d} (h : ∀ i, InL2 T (f i)) :
    InL2 T (Charges.ave f) := (InL2.sum _ h).mul _

theorem Same.ave {f : Fin N → Family d} (p : 0 < N) (x : InL2 T X) (y : InL2 T Y)
    (h : ∀ i, InL2 T (f i)) (e : ∀ i, Same T X (f i) Y) :
    Same T X (Charges.ave f) Y := by
  have r := (Same.sum univ x h (v:=fun _ => Y) (fun _ => y) e).mul (N:ℝ)⁻¹
  have b : (N:ℝ)⁻¹ • (∑ _i : Fin N, Y) = Y := by
    funext l z
    simp only [sum_const,card_univ,Fintype.card_fin,Pi.smul_apply,nsmul_eq_mul,smul_eq_mul]
    exact inv_mul_cancel_left₀ (by positivity) _
  rw [b] at r
  exact r

theorem sq_ave {f : Fin N → Family d} (T : ℝ) (p : 0 < N) (l : Size d)
    (h : sqV T ((∑ i, f i) l) ≤ N*B) :
    sqV T (ave f l) ≤ B/N := by
  change sqV T (fun x => (N:ℝ)⁻¹ * (∑ i, f i) l x) ≤ _
  rw [sqV,ms_const_mul,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  have : (0:ℝ) < N := by positivity
  field_simp

end PureHeat.Charges
