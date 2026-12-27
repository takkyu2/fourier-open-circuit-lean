module

public import Heat.Levels

/-! A unit speed segment, normal side convention, and exact crossing bijection. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Cut

open PureHeat.Lattice Classical
open scoped InnerProductSpace
variable {R s ε : ℝ} {v : Space 2} {j : Fin 2} {i : Sites 2} {n : ℕ}

@[simp] theorem other_ne (j : Fin 2) : other j ≠ j := by fin_cases j <;> decide

theorem arc_apply (l : Segment) (s : ℝ) (j : Fin 2) :
    arc l s j = l.start j + s*tangent l j := rfl

@[fun_prop] theorem arc_cont (l : Segment) : Continuous (arc l) := by unfold arc;fun_prop

theorem transverse (l : Segment) (j : Fin 2) : |tangent l (other j)| = |l.normal j| := by
  fin_cases j <;> simp [tangent,other]

theorem unit_speed (l : Segment) : ‖tangent l‖ = 1 := by
  rw [← l.unit,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two,tangent,add_comm]

theorem normal_dot (l : Segment) : ⟪l.normal,tangent l⟫_ℝ = 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,tangent,mul_comm]

theorem arc_dist (l : Segment) (s t : ℝ) : dist (arc l s) (arc l t) = |s-t| := by
  rw [dist_eq_norm,arc,arc,add_sub_add_left_eq_sub,← sub_smul,norm_smul,unit_speed,
    Real.norm_eq_abs,mul_one]

/- `Cut.base` is defined in Heat.Specification.
The normal points to the positive side for +ν, to the negative side for -ν. -/

theorem base_iff (v x : ℝ) (k : ℤ) : base v x = k ↔ touches v x k := by
  unfold base touches
  split
  · exact Int.floor_eq_iff
  · rw [sub_eq_iff_eq_add,Int.ceil_eq_iff,Int.cast_add,Int.cast_one,add_sub_cancel_right]

theorem base_dist (v x : ℝ) : |(base v x:ℝ)-x| ≤ 1 := by
  have h := (base_iff v x _).mp rfl
  unfold touches at h
  rw [abs_le];split at h <;> constructor <;> linarith

variable {l : Segment}

theorem moving (h : l.normal j ≠ 0) : tangent l (other j) ≠ 0 :=
  abs_pos.mp (by rw [transverse];exact abs_pos.mpr h)

theorem times_mem (hr : 0 < R) (h : l.normal j ≠ 0) (hn : n ∈ range (number l R j)) :
    times l R j n ∈ Set.Ico 0 l.length := (hit_mem hr (moving h)).mp hn

theorem edge_other (l : Segment) (R : ℝ) (j : Fin 2) (n : ℕ) :
    edgeStart l R j n (other j) = level R (l.start (other j)) (tangent l (other j)) n := by
  rw [edgeStart,ite_eq_right (other_ne j)]

theorem edge_level (hr : 0 < R) (h : l.normal j ≠ 0) (n : ℕ) :
    R*arc l (times l R j n) (other j) = edgeStart l R j n (other j) := by
  rw [arc_apply,edge_other];exact level_eq hr (moving h) _ _

theorem edge_inj (l : Segment) (R : ℝ) (j : Fin 2) : Function.Injective (edgeStart l R j) := by
  intro n m e
  have v := congrFun e (other j)
  rw [edge_other,edge_other] at v
  exact level_inj _ _ _ v

theorem two_ext (j : Fin 2) {i k : Sites 2} (h : i j = k j)
    (f : i (other j) = k (other j)) : i = k := by
  ext s
  fin_cases j <;> fin_cases s <;> first | exact h | exact f

theorem enumerated (hr : 0 < R) :
    crosses l R j i ↔ l.normal j ≠ 0 ∧ ∃ n ∈ range (number l R j), edgeStart l R j n = i := by
  constructor
  · rintro ⟨h,s,hs,hk,ht⟩
    rw [arc_apply] at hk
    obtain ⟨n,hn,eq⟩ := all_levels hr (moving h) hs hk
    change times l R j n = s at eq
    subst s
    refine ⟨h,n,hn,two_ext j ?_ ?_⟩
    · rw [edgeStart,ite_eq_left rfl,base_iff];exact ht
    · have a := edge_level hr h n
      rw [arc_apply,hk] at a
      exact_mod_cast a.symm
  · rintro ⟨h,n,hn,rfl⟩
    refine ⟨h,_,times_mem hr h hn,edge_level hr h n,?_⟩
    rw [edgeStart,ite_eq_left rfl,← base_iff]

end PureHeat.Cut
