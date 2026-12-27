module

public import Heat.Displacement

/-! Mean discrepancy between physical time and the number of averages per axis. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Classical
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {t u : ℝ}
  {x y : Sites d} {k : ℤ}

def countAt (i : Fin d) (k : ℤ) : ℝ := (((k + (d:ℤ) - 1 - i.val) / d : ℤ) : ℝ)

theorem count_step [NeZero d] (hd : dimensions d) (i : Fin d) (k : ℤ) :
    countAt i (k+1) = countAt i k + if i = axis d k then 1 else 0 := by
  have f := label_axis (d:=d) k
  unfold label at f
  unfold countAt
  split <;> rcases hd with rfl|rfl <;> norm_cast at f ⊢ <;> omega

theorem count_close (hd : dimensions d) (i : Fin d) (k : ℤ) :
    |countAt i k - (k:ℝ)/d| ≤ 1 := by
  unfold countAt
  rw [abs_le]
  rcases hd with rfl|rfl
  · norm_num
  · have h : (2:ℤ) * ((k+2-1-i.val)/2) ≤ k+2 ∧
        k-2 ≤ 2*((k+2-1-i.val)/2) := by omega
    have e : (2:ℝ)*(((k+2-1-i.val)/2:ℤ):ℝ) ≤ (k:ℝ)+2 ∧
        (k:ℝ)-2 ≤ 2*(((k+2-1-i.val)/2:ℤ):ℝ) := by exact_mod_cast h
    norm_num at e ⊢;constructor <;> linarith

def age (a : Sites d → ℝ) (t : ℝ) (x : Sites d) (k : ℤ) := stamp d a x k - t

variable [NeZero d] {w : Ancestry d}

theorem Walk.age_nonneg (hw : Walk a t x k w) : 0 ≤ age a t x k := by
  cases hw with
  | stop h => exact sub_nonneg.mpr h.1
  | next h => unfold age;linarith

theorem Walk.count_info (hw : Walk a t x k w) (hd : dimensions d) (ha : short (axes d) a) :
    w.all (fun z => ∀ i : Fin d,
      |countAt i k - countAt i z.2 - age a t x k| ≤ |a z.1 - a x| + 5 ∧
      |countAt i k - countAt i z.2| ≤ 3*age a t x k + 2) := by
  refine Tree.all_imp (hw.info hd ha) fun z h i => ?_
  have g := abs_le.mp (count_close hd i k)
  have f := abs_le.mp (count_close hd i z.2)
  have b : 0 ≤ (k:ℝ)/d - (z.2:ℝ)/d ∧
      (k:ℝ)/d - (z.2:ℝ)/d ≤ 3*(stamp d a x k-t) := by
    rcases hd with rfl|rfl <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] <;> constructor <;> linarith [h.2]
  obtain ⟨l,r⟩ := h.1
  unfold stamp at l r b
  unfold age stamp
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a z.1-a x),neg_le_abs (a z.1-a x)]

theorem Walk.mean_height (hw : Walk a t x k w) (hd : dimensions d) (ha : short (axes d) a) :
    w.val (fun z => |a z.1-a x|) ≤ 2*Real.sqrt (age a t x k) := by
  have s := w.square (fun z => |a z.1 - a x|)
  have g := Tree.mono (f:=fun z => |a z.1 - a x|^2) (g:=fun z => 2*energySq x z.1)
    (w.allOf fun z => ha.squared hd x z.1)
  rw [Tree.mul] at g
  have v : w.val (fun z => energySq x z.1) ≤ 2*age a t x k := hw.moment hd ha
  nlinarith [Real.sq_sqrt hw.age_nonneg,Real.sqrt_nonneg (age a t x k)]

end PureHeat.Lattice
