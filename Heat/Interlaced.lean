module

public import Heat.Tally

/-! Each separate axis solves an approximate elliptic equation with a bounded source. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {x y : Sites d}
  {M t u : ℝ} {j l : Fin d} {N : ℕ}


def follows (j l : Fin d) (p : ℤ) := 0 ≤ p ∧ p ≤ 1 ∧ ∀ m, label l (m+p) = label j m + 1

theorem next_axis (hd : dimensions d) (j : Fin d) :
    ∃ (l : Fin d) (p r : ℤ), follows j l p ∧ follows l j r := by
  rcases hd with rfl|rfl
  · exact ⟨j,1,1,by simp [follows,label]⟩
  · fin_cases j
    · exact ⟨1,0,1,by norm_num [follows,label]; ring_nf; simp⟩
    · exact ⟨0,1,0,by norm_num [follows,label]; ring_nf; simp⟩

theorem transition (hd : dimensions d) (ha : short (axes d) a)
    (hq : Solves (axes d) a t q) {p : ℤ} (hj : follows j l p) (x : Sites d) (N : ℕ) :
    let m := start a t x
    tally (term a q l x) (m+p) N =
      lazyStep (axes d) j (fun y => tally (term a q j y) m N) x := by
  dsimp only
  unfold tally lazyStep
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro n _
  unfold term
  rw [add_right_comm]
  apply recursion hd ha hq x j l _ _ (hj.2.2 _)
  have f := label_time hd a x l (start a t x+n+p)
  push_cast at f
  have z : (0:ℝ) ≤ p := by exact_mod_cast hj.1
  linarith [start_time a t x,Nat.cast_nonneg (α:=ℝ) n]

theorem potential_step (hd : dimensions d) (ha : short (axes d) a)
    (hq : Solves (axes d) a t q) (hb : Bounded q t M) {p : ℤ} (hj : follows j l p)
    (N : ℕ) : ErrorAt j (potential a t q N j) (potential a t q N l) (4*M) := by
  intro x
  have e := abs_le.mp (offset_le hd hb l N (a:=a) (x:=x) (m:=start a t x+p)
    (by have := hj.1;have := hj.2.1;omega))
  rw [transition hd ha hq hj x N] at e
  have f := abs_le.mp (offset_le hd hb j N
    (neighbor_start ha (x:=x) (y:=axes d j x) (.inr ⟨j,.inl rfl⟩) t))
  have g := abs_le.mp (offset_le hd hb j N
    (neighbor_start ha (x:=x) (y:=(axes d j).symm x) (.inr ⟨j,.inr rfl⟩) t))
  unfold lazyStep at e ⊢
  rw [abs_le]
  unfold potential at *
  constructor <;> linarith

theorem potential_defect (hd : dimensions d) (ha : short (axes d) a)
    (hq : Solves (axes d) a t q) (hb : Bounded q t M) (j : Fin d) (N : ℕ) :
    Defect j (potential a t q N j) (4*M) := by
  obtain ⟨l,p,r,e,f⟩ := next_axis hd j
  exact ⟨_,potential_step hd ha hq hb e N,.inr ⟨l,potential_step hd ha hq hb f N⟩⟩

end PureHeat.Lattice
