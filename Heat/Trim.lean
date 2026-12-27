module

public import Heat.Fick

/-! Removing the bounded endpoint discrepancy on a single crossing wire. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Clock Stats
variable {d : ℕ} {E : Type*} {a : E → ℝ} {e : E} {t u v c M : ℝ}

def along (a : E → ℝ) (e : E) (f : ℤ → ℝ) (t u : ℝ) :=
  ∑ m ∈ returns a e t u, f m

theorem along_add (a : E → ℝ) (e : E) (f : ℤ → ℝ) (h : t ≤ u) (k : u ≤ v) :
    along a e f t v = along a e f t u + along a e f u v := by
  obtain ⟨p,q⟩ := returns_split a e h k
  rw [along,p,sum_union q]; rfl

theorem along_tally (a : E → ℝ) (e : E) (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    along a e f (a e+m-1) (a e+m-1+N) = tally f m N := by
  unfold along tally
  symm
  refine sum_bij' (fun n _ => m+n) (fun k _ => (k-m).toNat) ?_ ?_ ?_ ?_ ?_
  · intro n h
    rw [mem_returns,Set.mem_Ioc]
    have g : (n:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp h)
    push_cast; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  · intro k h
    rw [mem_returns,Set.mem_Ioc] at h
    have g : (k:ℝ) > m-1 ∧ (k:ℝ) ≤ m-1+N := by constructor <;> linarith
    norm_cast at g
    rw [mem_range];omega
  · intros; omega
  · intro k h
    rw [mem_returns,Set.mem_Ioc] at h
    have g : (k:ℝ) > m-1 := by linarith
    norm_cast at g; omega
  · intros; rfl

theorem along_small {f : ℤ → ℝ} (hm : 0 ≤ M)
    (hb : ∀ m : ℤ, t < a e+m → |f m| ≤ M)
    (h : t ≤ u) (k : u ≤ v) (g : v ≤ u+6) : |along a e f u v| ≤ 7*M := by
  have b (m) (hm : m ∈ returns a e u v) := hb m (h.trans_lt ((mem_returns m).mp hm).1)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_le.mp (returns_error a e k)]) hm

theorem along_error {f : ℤ → ℝ} (hm : 0 ≤ M)
    (hb : ∀ m : ℤ, t < a e+m → |f m| ≤ M)
    (h : 0 ≤ u) (m : ℤ) (g : a e+m-1 ∈ Set.Icc (t+2) (t+6)) :
    |along a e f t (t+u) - tally f m ⌊u⌋₊| ≤ 14*M := by
  let s := a e+m-1
  let v := s+⌊u⌋₊
  have sc : t ≤ s := by unfold s;linarith [g.1]
  have vc : t+u ≤ v := by unfold v s;linarith [Nat.lt_floor_add_one u,g.1]
  have b := along_small hm hb le_rfl sc g.2
  have d := along_small hm hb (by linarith : t ≤ t+u) vc
    (by unfold v s;linarith [Nat.floor_le h,g.2])
  have p := along_add a e f sc (show s ≤ v by unfold v; simp)
  have q := along_add a e f (by linarith : t ≤ t+u) vc
  rw [← along_tally a e]
  change |along a e f t (t+u) - along a e f s v| ≤ _
  rw [abs_le]
  constructor <;> linarith [abs_le.mp b,abs_le.mp d]

end PureHeat.Lattice
