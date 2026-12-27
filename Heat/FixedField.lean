module

public import Heat.PacketBound

/-! Time invariance in the thermodynamic fluctuation seminorm. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

def read (s : ℝ) (X : Family d) : Family d := fun l x => X l (slide 0 s x)

def Approx (T : ℝ) (X : Family d) :=
  ∀ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l in volumes d, ∃ F, Square T (l:=l) F ∧ Tame K F ∧
    sqV T (fun x => X l x-F x) ≤ δ

structure Invariant (T : ℝ) (X : Family d) : Prop where
  dim : dimensions d
  temp : 0 < T
  square : ∀ᶠ l in volumes d, Square T (X l)
  bound : ∃ B > 0, ∀ᶠ l in volumes d, sqV T (X l) ≤ B
  fixed : Fixed T X
  approx : Approx T X

theorem square_triangle (f : Square T F) (g : Square T G) (h : Square T H) :
    sqV T (fun x => F x-H x) ≤
      2*(sqV T (fun x => F x-G x)+sqV T (fun x => G x-H x)) := by
  have k := ms_add_bound (f.minus g).lp (g.minus h).lp
  simp only [sub_add_sub_cancel] at k
  unfold sqV
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right k (vol_pos l).le

theorem Invariant.trace (h : Invariant T X) (p : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ∀ᶠ l in volumes d, ∃ F, Square T (l:=l) F ∧ Tame K F ∧
      sqV T (fun x => X l x - F (advance t x)) ≤ δ := by
  obtain ⟨K,hK,w⟩ := h.approx (δ/4) (by positivity)
  refine ⟨K,hK,fun t => ?_⟩
  filter_upwards [w,h.square,(h.fixed t).eventually (gt_mem_nhds (by positivity : 0 < δ/4))]
    with l y f e
  obtain ⟨G,g,b,v⟩ := y
  have a := advance_mp h.dim h.temp l t
  refine ⟨G,g,b,(square_triangle f (f.pull a) (g.pull a)).trans ?_⟩
  have q : sqV T (fun x => X l (advance t x)-G (advance t x)) ≤ δ/4 :=
    (sqV_pull (f.minus g) a).le.trans v
  change sqV T (fun x => X l x - X l (advance t x)) < δ/4 at e
  linarith

def Same (T : ℝ) (X Y Z : Family d) :=
  Tendsto (fun l => innerV T (X l) (Y l) - innerV T (X l) (Z l)) (volumes d) (𝓝 0)

theorem Invariant.erase (h : Invariant T X)
    {D : ∀ l : Size d, Window l}
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (p : ∀ᶠ l in volumes d, Reject b B C (D l)) (t : ℝ) :
    Invisible T X (read t (fun l => totalOf (D l))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/3)^2/(1+C*B)
  have dv : δ * (C*B) ≤ (ε/3)^2 := by
    have s : 0 ≤ δ := by unfold δ;positivity
    exact (mul_le_mul_of_nonneg_left (by linarith : C*B ≤ 1+C*B) s).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨K,hk,w⟩ := h.trace (δ:=δ) (by unfold δ;positivity)
  have z : Tendsto (fun n : ℕ => K * (1/2)^n * B) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul K).mul_const B
  obtain ⟨n,hn⟩ := (z.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).exists
  filter_upwards [p,h.square,w (along b t n)] with l r f y
  obtain ⟨G,g,a,q⟩ := y
  have m := slide_mp h.dim h.temp l 0 t
  have j := advance_mp h.dim h.temp l (along b t n)
  have limit := (sqV_pull (r.square h.temp) m).le.trans (r.ms_le h.temp)
  have v := (innerV_dist f (g.pull j) ((r.square h.temp).pull m)).trans
    ((mul_le_mul q limit (sqV_pos _ _) (by unfold δ; positivity)).trans dv)
  have s := sq_le_sq.mp v
  rw [abs_of_pos (by positivity : 0 < ε/3)] at s
  have k := abs_le.mp ((r.adv h.dim h.temp g a hk t n).trans hn.le)
  rw [Real.dist_eq,sub_zero,abs_lt]
  replace s := abs_le.mp s
  change K * (1/2)^n * B < ε/3 at hn
  unfold read
  constructor <;> linarith

end PureHeat.Charges
