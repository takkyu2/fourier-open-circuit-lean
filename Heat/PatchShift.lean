module

public import Heat.TraceShift

/-! Add the expected changes over finitely many sites. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d} {ν : ProbabilityMeasure (Relative d)}
  {J : Finset (Sites d)}

theorem trace_all (hr : 0 < r)
    (q : ∀ x y : ℝ, |x-y| < δ → edge x ≤ edge y + edge x * lossAt r x)
    (u : 0 ∉ J) (a : Set.InjOn (reduce l) ↑(insert 0 J))
    (y : Patch J) (hy : ‖y‖ < δ)
    (F : Patch J → ℝ) (h : Continuous F) (k : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    let μ := (periodLaw l : Measure (Relative d))
    |(∫ x, F (trace J x) ∂μ) - ∫ x, F (trace J x - y) ∂μ| ≤
      J.card * budget r (periodLaw l) := by
  let t (i : ↥J) : Patch J := Pi.single i (y i)
  let E (z : Patch J) := ∫ x, F (trace J x-z) ∂(periodLaw l : Measure (Relative d))
  have m (s : Finset ↥J) : |E 0 - E (∑ i ∈ s, t i)| ≤ s.card * budget r (periodLaw l) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s p ih =>
      let z := ∑ j ∈ s, t j
      have w : |y i| < δ := (norm_le_pi_norm y i).trans_lt hy
      have b := trace_one hr q w u a i (fun x => F (x-z)) (by fun_prop) (fun _ => k _)
      rw [sum_insert p,card_insert_of_notMem p,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine (abs_sub_le _ (E z) _).trans (add_le_add ih ?_)
      simpa only [E,t,sub_add_eq_sub_sub] using b
  have e : ∑ i, t i = y := by
    ext j
    simp [t,Pi.single_apply]
  have g := m univ
  rw [e] at g
  simpa [E] using g

end PureHeat.PL
