module

public import Heat.Rectangles
public import Heat.Rewire

/-! Packing arbitrary rectangular periodic boxes by mixed radix, without coprimality. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {m n : ℕ} [NeZero m] [NeZero n]

def residue (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val,x.val_lt⟩
  invFun x := (x.val : ZMod n)
  left_inv := ZMod.natCast_zmod_val
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

def join (m n : ℕ) [NeZero m] [NeZero n] : (ZMod m × ZMod n) ≃ ZMod (m*n) :=
  ((Equiv.prodCongr (residue m) (residue n)).trans finProdFinEquiv).trans (residue (m*n)).symm

theorem join_eq (a : ZMod m) (b : ZMod n) :
    join m n (a,b) = (b.val:ZMod (m*n)) + n*(a.val:ZMod (m*n)) := by
  change ((finProdFinEquiv (residue m a,residue n b)).val : ZMod (m*n)) = _
  rw [finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul]
  rfl

theorem increment (x : ZMod n) :
    ((x+1).val = x.val+1) ∨ ((x+1).val = 0 ∧ x.val+1 = n) := by
  have e : (((x.val+1:ℕ):ZMod n)) = x+1 := by simp
  by_cases h : x.val+1 < n
  · left;rw [← e,ZMod.val_natCast_of_lt h]
  · have k : x.val+1 = n := by have := x.val_lt;omega
    right;rw [k,ZMod.natCast_self] at e
    simp [← e,k]

theorem join_next (a : ZMod m) (b : ZMod n) :
    join m n (if b+1 = 0 then a+1 else a,b+1) = join m n (a,b) + 1 := by
  have z : (m:ZMod (m*n)) * n = 0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
  rw [join_eq,join_eq]
  rcases increment b with h|⟨h,e⟩
  · have p : b+1 ≠ 0 := fun q => by rw [q,ZMod.val_zero] at h;omega
    rw [ite_eq_right p,h,Nat.cast_add,Nat.cast_one];ring
  have p := (ZMod.val_eq_zero _).mp h
  rw [ite_eq_left p,h,Nat.cast_zero]
  have u : (b.val:ZMod (m*n)) + 1 = n := by rw [← Nat.cast_succ,Nat.succ_eq_add_one,e]
  rcases increment a with q|⟨q,k⟩
  · rw [q,Nat.cast_add,Nat.cast_one];linear_combination -u
  · have v : (a.val:ZMod (m*n)) + 1 = m := by rw [← Nat.cast_succ,Nat.succ_eq_add_one,k]
    rw [q,Nat.cast_zero]
    linear_combination -u - (n:ZMod (m*n))*v - z

end PureHeat.PL
