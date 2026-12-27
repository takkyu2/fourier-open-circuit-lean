module

public import Heat.Walk

/-! A quadratic caloric polynomial and a bound on the change of height. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Classical
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {t u : ℝ}
  {x y : Sites d} {k : ℤ}

def energySq (x y : Sites d) := ∑ j, ((y j:ℝ)-x j)^2

theorem energy_zero (x : Sites d) : energySq x x = 0 := by simp [energySq]

theorem energy_pos (x y : Sites d) : 0 ≤ energySq x y :=
  sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem axes_app (x : Sites d) (i j : Fin d) :
    axes d i x j = x j + if j = i then 1 else 0 := by
  change (x + Pi.single i 1 : Sites d) j = _
  simp [Pi.single_apply]

@[simp] theorem axes_symm (x : Sites d) (i j : Fin d) :
    (axes d i).symm x j = x j - if j = i then 1 else 0 := by
  have h := axes_app ((axes d i).symm x) i j
  rw [Equiv.apply_symm_apply] at h
  exact eq_sub_of_add_eq h.symm

theorem energy_step (x y : Sites d) (i : Fin d) :
    energySq x (axes d i y) + energySq x ((axes d i).symm y) = 2*energySq x y + 2 := by
  unfold energySq
  rw [← sum_add_distrib,mul_sum]
  have e : (2:ℝ) = ∑ j : Fin d, if j = i then (2:ℝ) else 0 := by simp
  conv => rhs;rhs;rw [e]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h] <;> ring

theorem Walk.moment [NeZero d] {w : Ancestry d} (hw : Walk a t x k w) (hd : dimensions d)
    (ha : short (axes d) a) :
    w.val (fun z => energySq x z.1) ≤ 2*(stamp d a x k-t) := by
  let f (n : ℤ) (y : Sites d) := energySq x y + (n:ℝ)/2
  have g := hw.represent f (by
    intro y n _
    unfold f lazyStep
    push_cast
    linarith [energy_step x y (axis d n)])
  have e : (k:ℝ)/2 - (3/2:ℝ)*(stamp d a x k-t) ≤ w.val (fun z => (z.2:ℝ)/2) := by
    rw [← w.const ((k:ℝ)/2 - (3/2:ℝ)*(stamp d a x k-t))]
    apply Tree.mono
    exact Tree.all_imp (hw.info hd ha) fun z hz => by linarith [hz.2]
  unfold f at g
  rw [Tree.add,energy_zero] at g
  have n := Tree.mono (t:=w) (f:=fun _ => 0) (g:=fun z => energySq x z.1)
    (w.allOf fun _ => energy_pos ..)
  rw [Tree.const] at n
  linarith

theorem short.path (ha : short (axes d) a) (x y : Sites d) :
    |a (x+y) - a x| ≤ ∑ i, |(y i:ℝ)| := by
  let P (y : Sites d) (v : ℝ) := ∀ x, |a (x+y) - a x| ≤ v
  have step (u v : Sites d) (c e : ℝ) (p : P u c) (r : P v e) : P (u+v) (c+e) := by
    intro z; rw [← add_assoc]
    linarith [abs_sub_le (a (z+u+v)) (a (z+u)) (a z),p z,r (z+u)]
  have base : P 0 0 := by simp [P]
  have single (i : Fin d) (m : ℤ) : P (Pi.single i m) |(m:ℝ)| := by
    have nat (n : ℕ) : P (Pi.single i (n:ℤ)) n := by
      induction n with
      | zero => simpa using base
      | succ n ih =>
        push_cast
        rw [Pi.single_add]
        exact step _ _ _ _ ih fun z =>
          (ha i z).le.trans (by norm_num)
    cases m with
    | ofNat n => simpa using nat n
    | negSucc n =>
      intro z
      let u := Pi.single (M:=fun _ : Fin d => ℤ) i (n+1:ℤ)
      have r := nat (n+1) (z-u)
      rw [abs_sub_comm]
      rw [show Int.negSucc n = -((n+1:ℕ):ℤ) from rfl,Pi.single_neg,Int.cast_neg,abs_neg]
      rw [← sub_eq_add_neg]
      simpa [u,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) + 1)] using r
  have h (s : Finset (Fin d)) : P (∑ i ∈ s, Pi.single i (y i)) (∑ i ∈ s, |(y i:ℝ)|) := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact step _ _ _ _ (single i _) ih
  simpa only [Finset.univ_sum_single] using h univ x

theorem short.squared (hd : dimensions d) (ha : short (axes d) a) (x y : Sites d) :
    |a y - a x|^2 ≤ 2*energySq x y := by
  have g := ha.path x (y-x)
  simp only [Pi.sub_apply,Int.cast_sub,add_sub_cancel] at g
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) g 2)
  rcases hd with rfl|rfl
  · simp [energySq,sq_abs];nlinarith [sq_nonneg ((y 0:ℝ)-x 0)]
  · simp [Fin.sum_univ_two,energySq]
    nlinarith [sq_nonneg (|(y 0:ℝ)-x 0| - |(y 1:ℝ)-x 1|),
      sq_abs ((y 0:ℝ)-x 0),sq_abs ((y 1:ℝ)-x 1)]

end PureHeat.Lattice
