module

public import Heat.Shield

/-! Lifting the two single-gate cancellations to the full spatial sum. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

theorem Shield.reject (h : Shield b E M n W) (he : Function.Injective E) {P : State → ℝ}
    (mp : Measurable P) (hb : 0 ≤ B) (hp : ∀ y, clean y → |P y| ≤ B) (hc : cancels b P) :
    Reject b (M*B) (((n+1:ℕ):ℝ) * (2*(M*B))) (marked E W P) := by
  have m (i) : Measurable (marked E W P i) :=
    (h.meas i).mul (mp.comp ((look_meas _).comp measurable_snd))
  have size (z : Env l) (x : Gas l) (hx : safe x) (i : SitesOf l) :
      |marked E W P i (z,x)| ≤ M*B := by
    unfold marked
    rw [abs_mul]
    exact mul_le_mul (h.size i _ hx) (hp _ (hx.edge (net l) _)) (abs_nonneg _) h.nn
  refine ⟨m,fun z => ⟨?_,mul_nonneg (by positivity)
    (mul_nonneg (by norm_num) (mul_nonneg h.nn hb)),?_⟩⟩
  · intro i
    refine ⟨(m i).comp (measurable_const.prodMk measurable_id),fun x hx => size z x hx i,
      E i,fun x hx => ?_⟩
    have r := hc (look (E i) x) (hx.edge _ _)
    unfold fiber marked
    simp only [h.fixed]
    rw [integral_const_mul]
    cases b
    · simp only [look_pre]
      exact (congrArg (W i (z,x) * ·) r).trans (mul_zero _)
    · simp only [look_post]
      exact (congrArg (W i (z,x) * ·) r).trans (mul_zero _)
  · intro f x q a k
    obtain ⟨s,hs,u⟩ := h.rare z f
    obtain ⟨t,ht,v⟩ := inject_single he f
    refine scant_sum ((card_union_le s t).trans (Nat.add_le_add hs ht)) (mul_nonneg h.nn hb)
      (size z x a) (size z _ (put_safe b f a k)) ?_
    intro i hi
    have e := v i (fun p => hi (mem_union_right _ p))
    simp only [fiber,marked]
    rw [look_other e,u i (fun p => hi (mem_union_left _ p))]

end PureHeat.Charges
