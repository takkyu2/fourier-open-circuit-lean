module

public import Heat.Pressure

/-! Even log-concave factors and their finite products. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
variable {X : Type*} {w v : (X → ℝ) → ℝ}

structure Factor (w : (X → ℝ) → ℝ) : Prop where
  cont : Continuous w
  nn : ∀ x, 0 ≤ w x
  small : ∀ x, w x ≤ 1
  unit : w 0 = 1
  even : ∀ x, w (-x) = w x
  shape : Convex ℝ {x | 0 < w x}
  mid : ∀ x y, w x*w y ≤ w (half x y)^2

theorem Factor.mul (h : Factor w) (k : Factor v) :
    Factor (fun x => w x * v x) := by
  refine ⟨h.cont.mul k.cont,fun x => mul_nonneg (h.nn x) (k.nn x),
    fun x => (mul_le_of_le_one_right (h.nn _) (k.small _)).trans (h.small _),
    by rw [h.unit,k.unit,one_mul],fun x => by rw [h.even,k.even],?_,?_⟩
  · have e : {x | 0 < w x*v x} = {x | 0 < w x} ∩ {x | 0 < v x} := by
      ext x
      simp only [Set.mem_ofPred,Set.mem_inter_iff,mul_pos_iff,not_lt.mpr (h.nn x),false_and,or_false]
    rw [e];exact h.shape.inter k.shape
  · intro x y
    rw [mul_mul_mul_comm,mul_pow]
    exact mul_le_mul (h.mid ..) (k.mid ..) (mul_nonneg (k.nn _) (k.nn _)) (sq_nonneg _)

theorem Factor.one : Factor (fun _ : X → ℝ => (1:ℝ)) := by
  refine ⟨continuous_const,fun _ => zero_le_one,fun _ => le_rfl,rfl,fun _ => rfl,?_,
    fun _ _ => by norm_num⟩
  intro x hx y hy r s hr hs e
  exact (zero_lt_one : (0:ℝ) < 1)

theorem Factor.product {I : Type*} (S : Finset I) {u : I → (X → ℝ) → ℝ}
    (h : ∀ i ∈ S, Factor (u i)) : Factor (fun x => ∏ i ∈ S, u i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (Factor.one (X:=X))
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul
      (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem Factor.law (h : Factor w) (k : HasCompactSupport w) : Law w :=
  ⟨⟨h.cont,h.nn,k,h.shape⟩,by rw [h.unit];norm_num⟩

theorem Factor.attach (h : Factor w) (k : Factor v) (d : Law w) :
    Law (fun x => w x * v x) :=
  (h.mul k).law (d.compact.mul_right (f':=v))

theorem Factor.pull {Y : Type*} (h : Factor w) (e : (Y → ℝ) →ₗ[ℝ] (X → ℝ))
    (c : Continuous e) : Factor (w ∘ e) := by
  refine ⟨h.cont.comp c,fun _ => h.nn _,fun _ => h.small _,by simp [h.unit],
    fun x => by simp only [Function.comp_apply,map_neg,h.even],h.shape.linear_preimage e,?_⟩
  intro x y
  simpa only [Function.comp_apply,half,map_smul,map_add] using h.mid (e x) (e y)

end PureHeat.PL
