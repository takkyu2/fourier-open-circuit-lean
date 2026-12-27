module

public import Heat.Variance

/-! Exact backward transport of arbitrary coefficients on the A and B ports. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats

open Circuit Classical

abbrev Coeff (X : Type*) := Port X → ℝ

variable {X E : Type*} {e : E} {w : Wiring X E}

theorem value_port (u : Port X) (s : Config X E) : value u s = port u.1 u.2 s := rfl

@[fun_prop] theorem pick_meas (u : Port X) : Measurable (fun p => pick p u) := by
  unfold pick; split <;> fun_prop

@[fun_prop] theorem value_meas (u : Port X) : Measurable (value (E := E) u) :=
  meas_port u.1 u.2

def A (w : Wiring X E) (e : E) : Port X := (false,w.src e)
def B (w : Wiring X E) (e : E) : Port X := (true,w.dst e)

theorem ab (w : Wiring X E) (e : E) : A w e ≠ B w e := by simp [A,B]

theorem pulse_fields (w : Wiring X E) (e : E) (s : Config X E) :
    value (A w e) (pulse w e s) = (output w e s).1 ∧
    value (B w e) (pulse w e s) = (output w e s).2 := by
  simp [value,A,B,pick,pulse_mom,Product.install]

theorem pulse_off (w : Wiring X E) (e : E) (s : Config X E) {i : Port X}
    (ha : i ≠ A w e) (hb : i ≠ B w e) : value i (pulse w e s) = value i s := by
  rcases i with ⟨b,i⟩
  cases b <;> simp [A,B] at ha hb <;> simp_all [value,pick,pulse_mom,Product.install]

theorem redistrib (w : Wiring X E) (e : E) (s : Config X E) :
    let x := value (A w e) s
    let y := value (B w e) s
    let ξ := noise w e s
    value (A w e) (pulse w e s) = (1/2 : ℝ)*(x+y) + ξ ∧
    value (B w e) (pulse w e s) = (1/2 : ℝ)*(x+y) - ξ ∧
    transfer w e s = (1/2 : ℝ)*(x-y) - ξ := by
  obtain ⟨h,k⟩ := pulse_fields w e s
  dsimp only
  rw [h,k]
  have f : (output w e s).1 + (output w e s).2 =
      value (A w e) s + value (B w e) s := Gate.total _
  change _ = _ + ((output w e s).1 - (value (A w e) s + value (B w e) s)/2) ∧
    _ = _ - ((output w e s).1 - (value (A w e) s + value (B w e) s)/2) ∧
    value (A w e) s - (output w e s).1 = _ -
      ((output w e s).1 - (value (A w e) s + value (B w e) s)/2)
  constructor
  · ring
  · constructor <;> linarith

variable [Fintype X]

def dot (c : Coeff X) (p : Field X) := ∑ i, c i * pick p i
def size (c : Coeff X) := ∑ i, c i ^2
def point (c : Coeff X) (s : Config X E) := dot c s.1

@[fun_prop] theorem dot_meas (c : Coeff X) : Measurable (dot c) := by unfold dot; fun_prop
@[fun_prop] theorem point_meas (c : Coeff X) : Measurable (point (E := E) c) :=
  (dot_meas c).comp measurable_fst

theorem pair_sum {I : Type*} [Fintype I] {i j : I} (h : i ≠ j)
    (f : I → ℝ) (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k, f k = f i + f j := by
  rw [← sum_subset (subset_univ ({i,j} : Finset I))
    (fun k _ hk => hf k (fun hi => hk (by simp [hi])) (fun hj => hk (by simp [hj])))]
  simp [h]

def twin (w : Wiring X E) (e : E) : Coeff X :=
  fun i => if i = A w e ∨ i = B w e then 1 else 0

theorem twin_size (w : Wiring X E) (e : E) : size (twin w e) = 2 := by
  unfold size
  rw [pair_sum (ab w e) _ (by intro k hk h; simp [twin,hk,h])]
  norm_num [twin]

theorem twin_point (w : Wiring X E) (e : E) (s : Config X E) :
    point (twin w e) s = value (A w e) s + value (B w e) s := by
  unfold point dot
  rw [pair_sum (ab w e) _ (by intro k hk h; simp [twin,hk,h])]
  simp [twin,value]

def pull (w : Wiring X E) (e : E) (c : Coeff X) (l : ℝ) : Coeff X :=
  let a := c (A w e)
  let b := c (B w e)
  fun i => if i = A w e then (a+b+l)/2 else if i = B w e then (a+b-l)/2 else c i

theorem pull_size (w : Wiring X E) (e : E) (c : Coeff X) (l : ℝ) :
    size (pull w e c l) = size c - (c (A w e)-c (B w e))^2/2 + l^2/2 := by
  have eq : size (pull w e c l) - size c =
      -(c (A w e)-c (B w e))^2/2 + l^2/2 := by
    unfold size
    rw [← sum_sub_distrib,pair_sum (ab w e) _ (by intro k h g; simp [pull,h,g])]
    simp only [pull,(ab w e).symm,ite_false,ite_true]
    ring
  linarith

theorem backward (w : Wiring X E) (e : E) (c : Coeff X) (l : ℝ) (s : Config X E) :
    l * transfer w e s + point c (pulse w e s) =
    point (pull w e c l) s + (c (A w e) - c (B w e) - l) * noise w e s := by
  have key : point c (pulse w e s) - point (pull w e c l) s =
      (c (A w e) - c (B w e) - l) * noise w e s - l * transfer w e s := by
    change (∑ i, c i * value i (pulse w e s)) - (∑ i, pull w e c l i * value i s) = _
    rw [← sum_sub_distrib,pair_sum (ab w e) _
      (by intro i h g; simp [pull,h,g,pulse_off w e s h g])]
    obtain ⟨p,q,r⟩ := redistrib w e s
    simp only [pull,(ab w e).symm,ite_false,ite_true,p,q,r]
    ring
  linarith

theorem pull_energy (w : Wiring X E) (e : E) (c : Coeff X) (l : ℝ) :
    size (pull w e c l) + (c (A w e)-c (B w e)-l)^2/4 ≤ size c + l^2 := by
  rw [pull_size]
  linarith [sq_nonneg (c (A w e) - c (B w e) + l)]

end PureHeat.Stats
