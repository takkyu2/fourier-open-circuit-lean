module

public import Heat.Cover

/-! The exact current mean from a tagged physical wire, up to bounded endpoints. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {x y : Sites d}
  {M t u : ℝ} {j l : Fin d} {N : ℕ}


theorem exact_tally (hd : dimensions d) (ha : short (axes d) a) (hb : Bounded q t M)
    (j : Fin d) (N : ℕ) (x : Sites d) {f : ℤ → ℝ}
    (hf : ∀ m, start a t x ≤ m → f m = (term a q j x m - term a q j (axes d j x) m)/2) :
    |tally f (start a t x) N -
      (potential a t q N j x - potential a t q N j (axes d j x))/2| ≤ M := by
  have e : tally f (start a t x) N =
      (potential a t q N j x - tally (term a q j (axes d j x)) (start a t x) N)/2 := by
    unfold potential tally
    rw [← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun n _ => hf _ (by omega)
  rw [e,abs_le]
  have z := abs_le.mp (offset_le hd hb j N
    (neighbor_start ha (x:=x) (y:=axes d j x) (.inr ⟨j,.inl rfl⟩) t))
  constructor <;> linarith

theorem crossing_time (hd : dimensions d) (a : Sites d → ℝ) (x : Sites d) (j : Fin d) (m : ℤ) :
    a x + m ≤ phase d a (x,j,true) + m ∧ phase d a (x,j,true) + m ≤ a x + m + 1 := by
  have h : (j.val:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have z : 0 ≤ (j.val:ℝ) := by positivity
  rcases hd with rfl|rfl <;> constructor <;> norm_num [phase,slot] <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] at h <;> linarith

def Reports (q : ℝ → Coeff (Sites d)) (a : Sites d → ℝ) (t : ℝ)
    (x : Sites d) (j : Fin d) (f : ℤ → ℝ) :=
  ∀ m : ℤ, ∀ u, t ≤ u → u < phase d a (x,j,true)+m → phase d a (x,j,true)+m ≤ u + step →
    f m = (q u (false,x) - q u (true,axes d j x))/2

theorem Reports.early {f : ℤ → ℝ} (h : Reports q a t x j f) (hb : Bounded q t M)
    (m : ℤ) (ht : t < phase d a (x,j,true)+m) : |f m| ≤ M := by
  let u := max t (phase d a (x,j,true)+m-step)
  have hu : t ≤ u := le_max_left _ _
  rw [h m u hu (max_lt ht (sub_lt_self _ step_pos))
    (by linarith [show phase d a (x,j,true)+m-step ≤ u from le_max_right _ _]),abs_le]
  constructor <;> linarith [abs_le.mp (hb _ hu (false,x)),abs_le.mp (hb _ hu (true,axes d j x))]

theorem Reports.late {f : ℤ → ℝ} (h : Reports q a t x j f) (hd : dimensions d)
    (ha : short (axes d) a) (hq : Solves (axes d) a t q) (m : ℤ) (hm : start a t x ≤ m) :
    f m = (term a q j x m - term a q j (axes d j x) m)/2 := by
  let u := crossAt d a x (label j m) - step
  have e : phase d a (x,j,true)+m = crossAt d a x (label j m) := z_time hd _ _ _ _
  have g : (start a t x:ℝ) ≤ m := by exact_mod_cast hm
  have l : t+4 ≤ crossAt d a x (label j m) := by
    linarith [start_time a t x,crossing_time hd a x j m]
  have k := h m u (by unfold u step;linarith)
    (by rw [e]; exact sub_lt_self _ step_pos) (by rw [e];unfold u;linarith)
  have b (s : Bool) := before_z hd ha hq x j m s (u:=u)
    (by
      have v := (cross_diff hd ha x j s (label j m)).2.1
      have r := (stamp_add hd a (endAt (axes d) s (x,j,true)) (label j m)).2
      unfold step at *;linarith)
    (by unfold u;linarith [(cross_diff hd ha x j s (label j m)).1])
    (sub_lt_self _ step_pos)
  exact k.trans (congrArg (fun z : ℝ => z/2) (congrArg₂ (· - ·) (b false) (b true)))


theorem Reports.error {f : ℤ → ℝ} (h : Reports q a t x j f) (hd : dimensions d)
    (ha : short (axes d) a) (hq : Solves (axes d) a t q) (hb : Bounded q t M)
    (hm : 0 ≤ M) {R τ : ℝ} (ht : 0 ≤ τ) :
    |along (phase d a) (x,j,true) f t (t+R^2*τ) -
      (totalT a t q R τ j x - totalT a t q R τ j (axes d j x))/2| ≤ 15*M := by
  have b := along_error (a:=phase d a) (e:=(x,j,true)) hm (h.early hb)
    (mul_nonneg (sq_nonneg R) ht) (start a t x)
    (by constructor <;> linarith [start_time a t x,crossing_time hd a x j (start a t x)])
  have c := exact_tally hd ha hb j ⌊R^2*τ⌋₊ x (h.late hd ha hq)
  exact (abs_sub_le _ _ _).trans ((add_le_add b c).trans_eq (by ring))

variable [NeZero d] {T : Temperature d} {K H D τ ε : ℝ}

theorem uniform_wire (hd : dimensions d)
    (hk : 0 ≤ K) (hT : SlopeBound T K) (ht : 0 ≤ τ) (hh : 0 ≤ H)
    (hm : 0 ≤ M) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ {a t q}, Started T H (D+1) τ R a t q →
      Bounded q t M → ∀ {x}, Boxed (D*R) x → ∀ {j f}, Reports q a t x j f →
      |along (phase d a) (x,j,true) f t (t+R^2*τ) / R +
        Vgrad T τ j (position R x)/2| ≤ ε := by
  have e : Tendsto (fun R : ℝ => 15*M/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [uniform_gradient hd hk hT ht hh hm D he,eventually_gt_atTop (0:ℝ),
    e.eventually (gt_mem_nhds (half_pos he))] with R g r l a t q s b x hx j f w
  have k := abs_le.mp (w.error (R:=R) hd s.short s.motion b hm ht)
  have p := abs_le.mp (g s b hx j)
  have c := div_le_div_of_nonneg_right k.1 r.le
  have d' := div_le_div_of_nonneg_right k.2 r.le
  rw [abs_le]
  simp only [div_eq_mul_inv] at l c d' p ⊢
  constructor <;> linarith

end PureHeat.Lattice
