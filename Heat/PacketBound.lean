module

public import Heat.PerVolume

/-! Volume-uniform control for a family of single-coordinate cancellations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {D : Window l}

def fiber (F : Box l → ℝ) (z : Env l) (x : Gas l) := F (z,x)

def Tame (K : ℝ) (F : Box l → ℝ) := ∀ z, Gentle K (fiber F z)

structure Reject (b : Bool) (B C : ℝ) (D : Window l) : Prop where
  meas : ∀ i, Measurable (D i)
  fit : ∀ z, Packet b B C (fun i => fiber (D i) z)

theorem Reject.meas_sum (h : Reject b B C D) :
    Measurable (totalOf D) := Finset.measurable_fun_sum _ fun i _ => h.meas i

theorem Reject.square (h : Reject b B C D) (ht : 0 < T) :
    Square T (totalOf D) := by
  have := eq_prob ht l
  refine ⟨h.meas_sum,bounded_lp h.meas_sum (C:=volumeOf l * B) ?_⟩
  filter_upwards [box_safe ht l] with x hx
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul,card_univ,volumeOf,fiber,Prod.mk.eta] using
    sum_le_sum (s:=univ) (fun i _ => ((h.fit x.1).terms i).size x.2 hx)

theorem Reject.ms_le (h : Reject b B C D) (ht : 0 < T) : sqV T (totalOf D) ≤ C*B := by
  rw [sqV_fiber ht (h.square ht),div_le_iff₀ (vol_pos l),mul_comm (C*B)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => ms_pos _ _) (integrable_const (volumeOf l*(C*B))) ?_).trans_eq
    (by simp)
  exact ae_of_all _ fun z => (h.fit z).ms_le ht

theorem Reject.contract (h : Reject b B C D) (hd : dimensions d) (ht : 0 < T)
    (g : Square T F) (f : Tame K F) (hk : 0 ≤ K) (t : ℝ) (n : ℕ) :
    |innerV T (fun x => F (slide t (along b t n) x)) (totalOf D)| ≤ K*(1/2)^n*B := by
  rw [innerV_fiber ht (g.pull (slide_mp hd ht _ _ _)) (h.square ht),abs_div,
    abs_of_pos (vol_pos l),div_le_iff₀ (vol_pos l),mul_comm _ (volumeOf l)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=volumeOf l * (K * (1/2)^n * B)) ?_).trans_eq
    (by simp)
  filter_upwards [square_fiber ht g] with z hz
  rw [Real.norm_eq_abs]
  have p : Measurable (fiber F z) := g.meas.comp (measurable_const.prodMk measurable_id)
  exact (h.fit z).shift_bound ht (z.1.2.spacing hd) (f z) p hz hk t n


def wind (t : ℝ) (x : Box l) : Box l := (rename t x.1,x.2)

theorem wind_mp (ht : 0 < T) (l : Size d) (t : ℝ) :
    MeasurePreserving (wind t) (equilibrium T l) (equilibrium T l) := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have m : MeasurePreserving (rename t) (base l) (base l) :=
    (rotate_mp l t).prod (MeasurePreserving.id (labelLaw l))
  exact m.prod (MeasurePreserving.id (law T l))

theorem Tame.wind (h : Tame K F) (t : ℝ) : Tame K (fun x => F (wind t x)) :=
  fun z => h (rename t z)

theorem Reject.adv (h : Reject b B C D) (hd : dimensions d) (ht : 0 < T)
    (g : Square T F) (f : Tame K F) (hk : 0 ≤ K) (t : ℝ) (n : ℕ) :
    |innerV T (fun x => F (advance (along b t n) x))
      (fun x => totalOf D (slide 0 t x))| ≤ K*(1/2)^n*B := by
  let r := along b t n
  have m := wind_mp ht l r
  have p := h.contract hd ht (g.pull m) (f.wind r) hk t n
  have k := (g.pull m).pull (slide_mp hd ht l t r)
  rw [← innerV_pull k (h.square ht) (slide_mp hd ht l 0 t)] at p
  simp only [slide_via hd] at p
  exact p

end PureHeat.Charges
