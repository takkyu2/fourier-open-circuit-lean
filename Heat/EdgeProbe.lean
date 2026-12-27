module

public import Heat.ProbeAlgebra

/-! Bounded edge probes and locality of seam errors. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL.Probe

open PureHeat.Lattice Classical
variable {X : Type} [Fintype X] {d : ℕ} {b c : Moves X d} {F : Fin d → Finset X}

theorem localized {u v : X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ i, |u i| ≤ B) (hv : ∀ i, |v i| ≤ B) (j : Fin d)
    (h : ∀ i, i ∉ F j → u i = v i) : ∑ i, |u i-v i| ≤ (2*B)*count F := by
  have e : ∑ i ∈ F j, |u i-v i| = ∑ i, |u i-v i| :=
    sum_subset (subset_univ _) fun i _ hi => by rw [h i hi,sub_self,abs_zero]
  rw [← e]
  refine (sum_le_sum (s:=F j) (g:=fun _ => 2*B) (fun i _ => ?_)).trans ?_
  · linarith [abs_sub (u i) (v i),hu i,hv i]
  · rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (count_dom _ _) (by positivity)

theorem clip_near (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ((abs_min_sub_min_le_max ..).trans
    (max_le ?_ le_rfl))) <;> simp

def coord (j : Fin d) : Probe d where
  read b i x := clip (gap i (b j i) x)
  cont b i := by unfold clip gap;fun_prop
  bound := 2
  pos := by norm_num
  small b i x := (clip_bd _).trans (by norm_num)
  covariant p h i y := by simp only [gap,Function.comp_apply,h]
  variation b x y := by
    refine (sum_le_sum (fun i _ => clip_near _ _)).trans ?_
    have p := sum_le_sum (s:=univ)
      (fun i _ => single_le_sum (f:=fun k => |gap i (b k i) x-gap i (b k i) y|)
        (fun _ _ => abs_nonneg _) (mem_univ j))
    exact p.trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      abs_nonneg _) (by norm_num))
  defect {X} _ {b c F} h x := by
    rw [← mul_one (2:ℝ)]
    refine localized zero_le_one (fun _ => clip_bd _) (fun _ => clip_bd _) j fun i hi => ?_
    rw [show b j i = c j i from by_contra fun he => hi (h j i he).1]

omit [Fintype X] in
theorem coord_eq (j : Fin d) (i : X) {x : X → ℝ} (h : short b x) :
    (coord j).read b i x = gap i (b j i) x := by
  obtain ⟨p,q⟩ := abs_lt.mp (h j i)
  change max (-1) (min 1 (x (b j i)-x i)) = _
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  rfl

end PureHeat.PL.Probe
