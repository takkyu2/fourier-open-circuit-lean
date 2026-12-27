module

public import Heat.Segment

/-! Geometric size, signed counts and distance to the exact straight cut. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Cut


open PureHeat.Lattice Classical
open scoped InnerProductSpace
variable {R s ε : ℝ} {v : Space 2} {j : Fin 2} {i : Sites 2} {n : ℕ}

variable {l : Segment}

theorem number_floor (hr : 0 < R) (h : l.normal j ≠ 0) :
    blocks (R*|l.normal j|) l.length ≤ number l R j ∧
    number l R j ≤ blocks (R*|l.normal j|) l.length + 1 := by
  rw [← transverse l j]
  exact count_floor hr (moving h) l.nonneg

def ceiling (l : Segment) (j : Fin 2) := |l.normal j| * l.length + 1

theorem ceiling_pos (l : Segment) (j : Fin 2) : 0 < ceiling l j :=
  add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg _) l.nonneg) zero_lt_one

theorem count_scaled (hr : 1 ≤ R) (h : l.normal j ≠ 0) :
    ((range (number l R j)).card:ℝ) * (1/R) ≤ ceiling l j := by
  have r : 0 < R := by linarith
  have p : (number l R j:ℝ) ≤ (blocks (R*|l.normal j|) l.length:ℝ)+1 := by
    exact_mod_cast (number_floor r h).2
  have q := Nat.floor_le (mul_nonneg (mul_nonneg r.le (abs_nonneg (l.normal j))) l.nonneg)
  rw [card_range,ceiling,← div_eq_mul_one_div,div_le_iff₀ r]
  unfold blocks at p
  linarith

theorem edge_dist (hr : 0 < R) (h : l.normal j ≠ 0) (n : ℕ) :
    dist (position R (edgeStart l R j n)) (arc l (times l R j n)) ≤ 1/R := by
  let u := position R (edgeStart l R j n)
  let y := arc l (times l R j n)
  have e : u (other j) = y (other j) := by
    change (edgeStart l R j n (other j):ℝ)/R = _
    rw [← edge_level hr h n,mul_div_cancel_left₀ _ hr.ne']
  have q : |u j - y j| ≤ 1/R := by
    change (|(edgeStart l R j n j:ℝ)/R - y j|) ≤ _
    rw [edgeStart,ite_eq_left rfl,div_sub' hr.ne',abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (base_dist ..) hr.le
  change dist u y ≤ _
  have eq : dist u y = |u j - y j| := by
    rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
    fin_cases j <;> simp [other] at e ⊢ <;> simp [e,Real.sqrt_sq_eq_abs]
  rwa [eq]

def radius (l : Segment) := ‖l.start‖ + l.length + 1

theorem arc_norm (l : Segment) (hs : s ∈ Set.Icc 0 l.length) :
    ‖arc l s‖ ≤ ‖l.start‖ + l.length := by
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_smul,unit_speed,Real.norm_eq_abs,abs_of_nonneg hs.1,mul_one];exact hs.2

theorem in_range (hr : 1 ≤ R) (h : l.normal j ≠ 0) (hn : n ∈ range (number l R j)) :
    ‖position R (edgeStart l R j n)‖ ≤ radius l := by
  have r : 0 < R := by linarith
  have q := arc_norm l (Set.Ico_subset_Icc_self (times_mem r h hn))
  have p := (edge_dist r h n).trans ((div_le_one r).mpr hr)
  rw [dist_eq_norm] at p
  unfold radius
  linarith [(abs_le.mp ((abs_norm_sub_norm_le (position R (edgeStart l R j n)) (arc l (times l R j n))).trans p)).2]

theorem edge_box (hr : 1 ≤ R) (h : l.normal j ≠ 0) (hn : n ∈ range (number l R j)) :
    Boxed (radius l*R) (edgeStart l R j n) :=
  Boxed.of_norm (by linarith) (in_range hr h hn)


theorem arc_near (hr : 0 < R) (h : l.normal j ≠ 0)
    (h₁ : (n:ℝ) ≤ R*|l.normal j| * s) (h₂ : R*|l.normal j| * s ≤ n+1) :
    dist (position R (edgeStart l R j n)) (arc l s) ≤ 1/R + 1/(R*|l.normal j|) := by
  have g := offset_range R (l.start (other j)) (tangent l (other j))
  have k : 0 < R*|l.normal j| := by positivity
  refine (dist_triangle _ (arc l (times l R j n)) _).trans (add_le_add (edge_dist hr h n) ?_)
  rw [arc_dist,times,hitTime,transverse,div_sub' k.ne',abs_div,abs_of_pos k]
  apply div_le_div_of_nonneg_right _ k.le
  rw [abs_le]
  constructor <;> linarith [g.1,g.2]

end PureHeat.Cut
