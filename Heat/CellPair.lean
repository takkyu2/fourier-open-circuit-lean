module

public import Heat.LagPrimitive

/-! Pairing a cell collision with the two subsequent bond collisions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

def fullCell (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (W : ℝ → ℝ)
    (t : ℝ) (n : ℕ) (k : ℤ) (i : X) :=
  forecast b a h 0 W t (2*n) (2*k) (false,i)

theorem even_visit (b : Moves X d) (k : ℤ) (i : X) (p : Bool) :
    visit b (2*k) (p,i) = (i,axis d k,false) := by
  simp [visit,wire,which]

theorem odd_visit (b : Moves X d) (k : ℤ) (i : X) (p : Bool) :
    visit b (2*k+1) (p,i) = (if p then (b (axis d k)).symm i else i,axis d k,true) := by
  simp [visit,wire,which,show (2*k+1)/2 = k by omega]

theorem even_tick (hd : dimensions d) (b : Moves X d) (a : X → ℝ) (k : ℤ) (i : X) (p : Bool) :
    tick b a (2*k) (p,i) = stamp d a i k := by
  rw [tick,even_visit,c_time hd]
  simp [year]

theorem odd_tick (hd : dimensions d) (b : Moves X d) (a : X → ℝ) (k : ℤ) (i : X) (p : Bool) :
    tick b a (2*k+1) (p,i) =
      crossAt d a (if p then (b (axis d k)).symm i else i) k := by
  rw [tick,odd_visit,z_time hd]
  simp [year,show (2*k+1)/2 = k by omega]

theorem cell_pair (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ)
    (W : ℝ → ℝ) (t : ℝ) (n : ℕ) (k : ℤ) (i : X) (p : Bool) :
    forecast b a h 0 W t (2*n) (2*k) (p,i) = fullCell b a h W t n k i := by
  unfold fullCell
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n + 1 + 1 by omega,grow_zero,grow_zero b a h W t _ _ (false,i)]
    simp [even_visit,drive]

theorem cell_rec (hd : dimensions d) (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ)
    (W : ℝ → ℝ) (t : ℝ) (n : ℕ) (k : ℤ) (i : X) :
    fullCell b a h W t (n+1) k i =
      lazyStep b (axis d k) (fullCell b a h W t n (k+1)) i +
      (h (axis d k)/4) * (W (t - crossAt d a i k) -
        W (t - crossAt d a ((b (axis d k)).symm i) k)) := by
  rw [fullCell,show 2*(n+1) = 2*n + 1 + 1 by omega,grow_zero,even_visit]
  simp only [A,B,wiring,Bool.false_eq_true,↓reduceIte,grow_zero,
    odd_visit,odd_tick hd,drive,dir,show 2*k+1+1 = 2*(k+1) by ring,Equiv.apply_symm_apply,
    cell_pair,lazyStep]
  ring

end PureHeat.Reply
