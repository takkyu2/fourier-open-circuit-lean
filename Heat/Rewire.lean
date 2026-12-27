module

public import Heat.Shared

/-! Uniform comparison after changing a set of nearest-neighbor identifications. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real PureHeat.Lattice Classical
variable {X : Type*} {d : ℕ} {b c : Moves X d} {S T : Finset X} {x : X → ℝ}
    {F : Fin d → Finset X} {n : Fin d → ℕ}

def band (F : Fin d → Finset X) (x : X → ℝ) := ∏ j, fence (F j) x
def count (F : Fin d → Finset X) := ∑ j, ((F j).card:ℝ)
def price (F : Fin d → Finset X) (n : Fin d → ℕ) := ∑ j, ((F j).card:ℝ)*logCost (n j)

theorem count_pos (F : Fin d → Finset X) : 0 ≤ count F :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem count_dom (F : Fin d → Finset X) (j : Fin d) : ((F j).card:ℝ) ≤ count F :=
  single_le_sum (f:=fun j => ((F j).card:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ j)

theorem band_factor (F : Fin d → Finset X) : Factor (band F) :=
  Factor.product univ (u:=fun j => fence (F j)) (fun _ _ => factor_fence _)

theorem band_bound (h : 0 < band F x) (j : Fin d) {i : X} (hi : i ∈ F j) : |x i| < 1/512 :=
  fence_small (((factor_fence _).nn x).lt_of_ne (fun e => h.ne' (prod_eq_zero
    (mem_univ j) e.symm))) hi

theorem pin_bound (h : 0 < band F x) (q : ∃ j, T ⊆ F j) :
    exp (-count F) ≤ pin T x := by
  obtain ⟨j,hj⟩ := q
  have e : ((T.card:ℝ)) ≤ count F :=
    le_trans (Nat.cast_le.mpr (card_le_card hj)) (count_dom _ _)
  refine le_trans (exp_le_exp.mpr (neg_le_neg e)) ?_
  rw [show -(T.card:ℝ) = (T.card:ℝ)*(-1) by ring,exp_nat_mul,← prod_const]
  refine prod_le_prod₀ (fun i _ => (exp_pos _).le) ?_
  intro i hi
  have k := band_bound h j (hj hi)
  have l : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  exact l.trans ((show 1/2 ≤ 1-1*|x i| by linarith).trans (le_max_right ..))

def Rewire (b c : Moves X d) (F : Fin d → Finset X) :=
  ∀ j i, b j i ≠ c j i → i ∈ F j ∧ b j i ∈ F j ∧ c j i ∈ F j

theorem Rewire.swap (h : Rewire b c F) : Rewire c b F := by
  intro j i e
  obtain ⟨x,y,z⟩ := h j i (Ne.symm e)
  exact ⟨x,z,y⟩

variable [Fintype X]

theorem Rewire.cost (p : Rewire b c F) (h : 0 < band F x) :
    gradientWeight b x * exp (-count F) ≤ gradientWeight c x := by
  have e : -count F = ∑ i, ∑ j, if i ∈ F j then (-1:ℝ) else 0 := by
    rw [sum_comm]
    simp [count]
  rw [e]
  simp only [gradientWeight,exp_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ =>
    mul_nonneg (edge_nn _) (exp_pos _).le) fun i _ => ?_
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (edge_nn _) (exp_pos _).le) fun j _ => ?_
  by_cases q : b j i = c j i
  · rw [q]
    exact mul_le_of_le_one_right (edge_nn _) (exp_le_one_iff.mpr (by split <;> norm_num))
  obtain ⟨l,_,r⟩ := p j i q
  rw [ite_eq_left l]
  refine (mul_le_of_le_one_left (exp_pos _).le (edge_le _)).trans (edge_big ?_)
  unfold gap
  linarith [band_bound h j l,band_bound h j r,abs_sub (x (c j i)) (x i)]

theorem Rewire.ratio (p : Rewire b c F) (k : ∃ j, T ⊆ F j) (S : Finset X) (x : X → ℝ) :
    anchored b S x * band F x ≤ anchored c T x * band F x * exp (2*count F) := by
  rcases ((band_factor F).nn x).eq_or_lt with e|e
  · simp [← e]
  have r := mul_le_mul (pin_bound e k) (p.cost e)
    (mul_nonneg ((gradientWeight_factor b).nn x) (exp_pos _).le) ((pin_factor T).nn x)
  have l := mul_le_of_le_one_right ((gradientWeight_factor b).nn x) ((pin_factor S).small x)
  have z : anchored b S x * exp (-(2*count F)) ≤ anchored c T x := by
    rw [anchored,anchored]
    calc
      _ ≤ gradientWeight b x * exp (-(2*count F)) :=
        mul_le_mul_of_nonneg_right (by rwa [mul_comm] at l) (exp_pos _).le
      _ = exp (-count F) * (gradientWeight b x * exp (-count F)) := by
        rw [show -(2*count F) = -count F + -count F by ring,exp_add]
        ring
      _ ≤ _ := r
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at z
  rw [mul_right_comm (anchored c T x)]
  exact mul_le_mul_of_nonneg_right z e.le


theorem Rewire.compare {f g : (X → ℝ) → ℝ} {C A t : ℝ} (p : Rewire b c F)
    (hl : ∃ j, S ⊆ F j) (hr : ∃ j, T ⊆ F j)
    (l : Law (anchored b S)) (r : Law (anchored c T))
    (lc : ∀ j, Chain (F j) (anchored b S) (n j))
    (rc : ∀ j, Chain (F j) (anchored c T) (n j))
    (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x y s, s*(f x-f y) ≤ PL.cost b x y + C*s^2)
    (hg : ∀ x y s, s*(g x-g y) ≤ PL.cost c x y + C*s^2)
    (ha : ∀ x, |f x-g x| ≤ A) (ht : 0 ≤ t) :
    t*|mean (anchored b S) f-mean (anchored c T) g| ≤
      2*(price F n+2*count F+C*t^2)+t*A :=
  compare_means l ((anchored_factor b S).attach (band_factor F) l)
    r ((anchored_factor c T).attach (band_factor F) r)
    (many (anchored_factor _ _) l lc univ) (many (anchored_factor _ _) r rc univ)
    (mul_nonneg (by norm_num) (count_pos F)) (p.ratio hr S) (p.swap.ratio hl T)
    cf cg (anchored_curvature _ hf) (anchored_curvature _ hg) ha ht

end PureHeat.PL
