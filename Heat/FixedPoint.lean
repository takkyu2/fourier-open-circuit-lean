module

public import Heat.Reanchor

/-! Removing the auxiliary weight by translation of the common height. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {d : ℕ} {X : Type} [Fintype X]

theorem reg_eq (b : Moves X d) (i : X) (x : X → ℝ) :
    regularized b i x = tent 1 (x i) * gradientWeight b x := by
  simp [regularized,anchored,pin]

theorem tent_mass : 0 < ∫ z : ℝ, tent 1 z := by
  have c : Continuous (tent 1) := by unfold tent; fun_prop
  have k : HasCompactSupport (tent 1) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) ?_
    intro z hz
    have p := (tent_pos 1 z).mp (lt_of_le_of_ne (tent_nn ..) (Ne.symm hz))
    exact abs_le.mp (show |z| ≤ (1:ℝ) from by linarith)
  exact c.integral_pos_of_hasCompactSupport_nonneg_ne_zero k (tent_nn _) (show tent 1 0 ≠ 0 by
    norm_num [tent])

theorem reg_int (b : Moves X d) (i j : X) (f : (X → ℝ) → ℝ)
    (h : ∀ x t, f (move i t x) = f x) :
    (∫ x, regularized b i x*f x) = ∫ x, regularized b j x*f x := by
  simp only [reg_eq]
  exact mul_right_cancel₀ tent_mass.ne' (reanchor_integral i j b (tent 1) (tent 1) f h)

theorem reg_mean (b : Moves X d) (i j : X) (f : (X → ℝ) → ℝ)
    (h : ∀ x t, f (move i t x) = f x) :
    mean (regularized b i) f = mean (regularized b j) f := by
  have e : Z (regularized b i) = Z (regularized b j) := by
    simpa [Z] using reg_int b i j (fun _ => 1) (by simp)
  rw [mean,mean,e,reg_int b i j f h]

namespace Probe

variable (f : Probe d)

theorem read_move (b : Moves X d) (i j : X) (x : X → ℝ) (t : ℝ) :
    f.read b j (move i t x) = f.read b j x := by
  have e := f.variation b (move i t x) x
  simp only [lengthOne,gap_move,sub_self,abs_zero,sum_const_zero,mul_zero] at e
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((single_le_sum (f:=fun k => |f.read b k (move i t x)-f.read b k x|)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans e))

theorem pinned (l : Size d) (i : SitesOf l) :
    mean (regularized (geometry l) 0) (f.read (geometry l) i) =
      mean (regularized (geometry l) 0) (f.read (geometry l) 0) := by
  let e := Equiv.addRight i
  have he (j k) : e (geometry l j k) = geometry l j (e k) :=
    add_right_comm k _ _
  have p := relabel_mean e (relabel_anchor he 0) (f.covariant e he 0)
  have z : e 0 = i := zero_add i
  rw [z,reg_mean (geometry l) i 0 _ (f.read_move (geometry l) i i)] at p
  exact p.symm


theorem mean_total (l : Size d) :
    f.spatial l = mean (regularized (geometry l) 0) (f.read (geometry l) 0) := by
  have v : ∀ i ∈ (univ : Finset (SitesOf l)),
      Integrable (fun x => regularized (geometry l) 0 x * f.read (geometry l) i x) :=
    fun i _ => den_mul (regularized_law _ _).toDensity (f.cont _ _)
  unfold spatial total
  rw [mean]
  simp_rw [mul_sum]
  rw [integral_finsetSum _ v,Finset.sum_div]
  change (∑ i, mean (regularized (geometry l) 0) (f.read (geometry l) i)) / _ = _
  simp_rw [f.pinned l]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

end Probe

end PureHeat.PL
