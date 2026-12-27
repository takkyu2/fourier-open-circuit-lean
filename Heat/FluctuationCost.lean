module

public import Heat.BorelReads

/-! Control the squared fluctuation error by one uncentered local L² error. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}

theorem cellError_mean (p : LocalL2 T l J F) (q : LocalL2 T l J G) (ht : 0 < T)
    (i : SitesOf l) : ∀ᵐ z ∂base l,
      (∫ w, cellError T J F G l i (z,w) ∂law T l) = 0 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  filter_upwards [fluct_mean ht (p i),fluct_mean ht (q i),
    square_fiber ht (p.fluctuate ht i),square_fiber ht (q.fluctuate ht i)] with z a b c e
  unfold cellError
  rw [integral_sub (int_of_lp c) (int_of_lp e)]
  exact (congrArg₂ (· - ·) a b).trans (sub_zero _)

theorem cellError_bound (p : LocalL2 T l J F) (q : LocalL2 T l J G) (ht : 0 < T)
    (n : 0 ≤ B) (b : ∀ i : SitesOf l,
      ms (equilibrium T l) (fun x => F (view J i x) - G (view J i x)) ≤ B) :
    sqV T (fun x => localSum T J F l x-localSum T J G l x) ≤ (↑(J.card*J.card:ℕ) : ℝ)*B := by
  have h (i : SitesOf l) : Square T (cellError T J F G l i) :=
    (p.fluctuate ht i).minus (q.fluctuate ht i)
  have k : (fun x => localSum T J F l x-localSum T J G l x) =
      totalOf (cellError T J F G l) := by
    funext x
    simp only [localSum,total,totalOf,cellError,sum_sub_distrib]
  rw [k,sqV,div_le_iff₀ (vol_pos l),mul_comm _ (volumeOf l)]
  apply row_est n (fun i => (h i).lp)
    (fun i => (fluct_contract ht (p i) (q i)).trans (b i))
  intro i
  obtain ⟨s,a,w⟩ := few_front J i
  exact ⟨s,a,fun j hj => reads_disjoint ht (h i) (h j) (w j hj)
    (cellError_reads F G i) (cellError_reads F G j) (cellError_mean p q ht i)⟩

end PureHeat.Charges
