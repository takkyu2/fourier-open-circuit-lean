module

public import Heat.Erasure
public import Heat.WeakEqual

/-! Centering a linked observable against either entrance or exit data. -/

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

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

def leftError (P : State → ℝ) (f : Pair → ℝ) (z : State) := P z - f z.1
def rightError (P : State → ℝ) (g : Pair → ℝ) (z : State) := P (backward z) - g z.1

theorem Link.incoming (h : Link f₀ f₁ L P) : cancels false (leftError P f₀) := by
  intro z hz
  have v : ready z.2.2 := ⟨hz.2.2.1,hz.2.2.2.2⟩
  have a : Integrable (fun u => P (z.1,u,z.2.2)) coin := by
    have m : Measurable (fun u => P (z.1,u,z.2.2)) := h.meas.comp (measurable_const (a:=z.1) |>.prodMk
      (measurable_id.prodMk (measurable_const (a:=z.2.2))))
    refine (integrable_const L).mono' m.aestronglyMeasurable ?_
    filter_upwards [ae_seed] with u hu
    rw [Real.norm_eq_abs]
    exact h.small _ ⟨hz.1,hu.1,v.1,hu.2,v.2⟩
  simp only [Bool.false_eq_true,↓reduceIte,leftError]
  rw [integral_sub a (integrable_const _),(h.sides z.1 hz.1 z.2.2 v).1]
  simp

theorem Link.outgoing (h : Link f₀ f₁ L P) : cancels true (rightError P f₁) := by
  intro z hz
  have v : ready z.2.1 := ⟨hz.2.1,hz.2.2.2.1⟩
  have a : Integrable (fun u => P (backward (z.1,z.2.1,u))) coin := by
    have m : Measurable (fun u => P (backward (z.1,z.2.1,u))) := (h.meas.comp equiv.measurable_invFun).comp
      (measurable_const (a:=z.1) |>.prodMk ((measurable_const (a:=z.2.1)).prodMk measurable_id))
    refine (integrable_const L).mono' m.aestronglyMeasurable ?_
    filter_upwards [ae_seed] with u hu
    rw [Real.norm_eq_abs]
    exact h.small _ (show clean (z.1,z.2.1,u) from ⟨hz.1,v.1,hu.1,v.2,hu.2⟩).backward_clean
  simp only [↓reduceIte,rightError]
  rw [integral_sub a (integrable_const _),(h.sides z.1 hz.1 z.2.1 v).2]
  simp


theorem Shield.incoming (h : Shield false E M n W) (e : Function.Injective E)
    (k : Link f₀ f₁ L P) (g : Probe B f₀) :
    Reject false (M*(|L|+B)) (((n+1:ℕ):ℝ)*(2*(M*(|L|+B))))
      (marked E W (leftError P f₀)) := by
  refine h.reject e (k.meas.sub (g.meas.comp measurable_fst))
    (add_nonneg (abs_nonneg _) g.nonneg) ?_ k.incoming
  intro z hz
  exact (abs_sub _ _).trans (add_le_add ((k.small z hz).trans (le_abs_self _)) (g.small _ hz.1))

theorem Shield.outgoing (h : Shield true E M n W) (e : Function.Injective E)
    (k : Link f₀ f₁ L P) (g : Probe B f₁) :
    Reject true (M*(|L|+B)) (((n+1:ℕ):ℝ)*(2*(M*(|L|+B))))
      (marked E W (rightError P f₁)) := by
  refine h.reject e ((k.meas.comp equiv.measurable_invFun).sub (g.meas.comp measurable_fst))
    (add_nonneg (abs_nonneg _) g.nonneg) ?_ k.outgoing
  intro z hz
  exact (abs_sub _ _).trans (add_le_add
    ((k.small _ hz.backward_clean).trans (le_abs_self _)) (g.small _ hz.1))

def attach (E : ColumnAt l) (W : Window l) (f : Pair → ℝ) :=
  totalOf (marked E W (fun z => f z.1))

theorem Shield.square (h : Shield b E M n W) (g : Probe B f₀) (ht : 0 < T) :
    Square T (attach E W f₀) := by
  have := eq_prob ht l
  have a (i) : Measurable (marked E W (fun z => f₀ z.1) i) :=
    (h.meas i).mul (g.meas.comp (measurable_fst.comp ((look_meas _).comp measurable_snd)))
  refine ⟨Finset.measurable_fun_sum univ (fun i _ => a i),memLp_finsetSum univ ?_⟩
  intro i _
  refine bounded_lp (a i) (C:=M*B) ?_
  filter_upwards [box_safe ht l] with x hx
  unfold marked
  rw [abs_mul]
  exact mul_le_mul (h.size i x hx) (g.small _ (hx.edge (net l) _).1) (abs_nonneg _) h.nn

end PureHeat.Charges
