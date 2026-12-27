module

public import Heat.Window

/-! Finite binary averages, with a probability law on any measurable target space. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat


inductive Tree (A : Type*) where
  | leaf : A → Tree A
  | join : Tree A → Tree A → Tree A

namespace Tree

variable {A B : Type*}

def all (p : A → Prop) : Tree A → Prop
  | .leaf x => p x
  | .join l r => l.all p ∧ r.all p

def val (f : A → ℝ) : Tree A → ℝ
  | .leaf x => f x
  | .join l r => (l.val f + r.val f)/2

theorem allOf (t : Tree A) {p : A → Prop} (hp : ∀ x, p x) : t.all p := by
  induction t <;> simp_all [all]

theorem all_imp {t : Tree A} {p q : A → Prop} (h : t.all p) (g : ∀ x, p x → q x) :
    t.all q := by
  induction t with
  | leaf x => exact g x h
  | join l r a b => exact ⟨a h.1,b h.2⟩

theorem all_and {t : Tree A} {p q : A → Prop} (h : t.all p) (g : t.all q) :
    t.all (fun x => p x ∧ q x) := by
  induction t with
  | leaf => exact ⟨h,g⟩
  | join l r a b => exact ⟨a h.1 g.1,b h.2 g.2⟩

variable {f g : A → ℝ} {t : Tree A}

@[simp] theorem const (t : Tree A) (x : ℝ) : t.val (fun _ => x) = x := by
  induction t <;> simp_all [val]

theorem add (t : Tree A) (f g : A → ℝ) :
    t.val (fun x => f x + g x) = t.val f + t.val g := by
  induction t <;> simp_all [val]; ring

theorem sub (t : Tree A) (f g : A → ℝ) :
    t.val (fun x => f x - g x) = t.val f - t.val g := by
  induction t <;> simp_all [val]; ring

theorem mul (t : Tree A) (c : ℝ) (f : A → ℝ) :
    t.val (fun x => c * f x) = c * t.val f := by
  induction t <;> simp_all [val]; ring

theorem mono (h : t.all (fun x => f x ≤ g x)) : t.val f ≤ t.val g := by
  induction t with
  | leaf => exact h
  | join l r a b => exact div_le_div_of_nonneg_right (add_le_add (a h.1) (b h.2)) (by norm_num)

theorem le {c : ℝ} (h : t.all (fun x => f x ≤ c)) : t.val f ≤ c :=
  (mono (f:=f) (g:=fun _ => c) h).trans_eq (t.const c)

theorem abs_le_val (t : Tree A) (f : A → ℝ) : |t.val f| ≤ t.val (fun x => |f x|) := by
  induction t with
  | leaf => exact le_rfl
  | join l r a b =>
    simp only [val,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add a b)) (by norm_num)

theorem square (t : Tree A) (f : A → ℝ) : (t.val f)^2 ≤ t.val (fun x => (f x)^2) := by
  induction t with
  | leaf => exact le_rfl
  | join l r a b =>
    simp only [val]; nlinarith [sq_nonneg (l.val f - r.val f)]

theorem err {c : ℝ} (h : t.all (fun x => |f x - g x| ≤ c)) :
    |t.val f - t.val g| ≤ c := by
  rw [← sub]; exact (t.abs_le_val _).trans (le h)

section Law

variable [MeasurableSpace B] (x : A → B)

def law : Tree A → Measure B
  | .leaf a => Measure.dirac (x a)
  | .join l r => (2:ENNReal)⁻¹ • (law l + law r)

instance prob (t : Tree A) : IsProbabilityMeasure (t.law x) := by
  induction t with
  | leaf => simp only [law];infer_instance
  | join l r a b =>
    constructor
    rw [law,smul_apply,add_apply,measure_univ,measure_univ,smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

variable [MeasurableSingletonClass B]

theorem integrable (t : Tree A) (f : B → ℝ) : Integrable f (t.law x) := by
  induction t with
  | leaf => rw [law];exact integrable_dirac (by finiteness)
  | join l r a b => rw [law];exact (a.add_measure b).smul_measure (by finiteness)

theorem integral (t : Tree A) (f : B → ℝ) : (∫ y, f y ∂t.law x) = t.val (fun a => f (x a)) := by
  induction t with
  | leaf => simp [law,val]
  | join l r a b =>
    rw [law,integral_smul_measure,integral_add_measure (l.integrable x f) (r.integrable x f),a,b]
    simp [val]; ring

end Law
end Tree

end PureHeat
