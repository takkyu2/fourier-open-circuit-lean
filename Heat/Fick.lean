module

public import Heat.Secant

/-! Uniform convergence of one-bond potential differences to the integrated Fourier field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock
variable {d : ℕ} [NeZero d] {T : Temperature d} {K H D M τ ε : ℝ}

omit [NeZero d] in
theorem total_bound (hd : dimensions d) {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)}
    {t R : ℝ} (hb : Bounded q t M) (hm : 0 ≤ M) (ht : 0 ≤ τ) (j : Fin d) :
    Bdd (totalT a t q R τ j) (τ*M*R^2) := by
  intro x
  apply (potential_le hd hb a j (blocks (R^2) τ) x).trans
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (sq_nonneg R) ht)) hm).trans_eq (by ring)

theorem primitive_limit (hd : dimensions d) {a : ℕ → Sites d → ℝ}
    {q : ℕ → ℝ → Coeff (Sites d)} {t r : ℕ → ℝ} {x : Space d}
    {i : ℕ → Sites d} (hk : 0 ≤ K) (hT : SlopeBound T K)
    (ht : 0 ≤ τ) (hh : 0 ≤ H) (j : Fin d) (hr : Tendsto r atTop atTop)
    (h : ∀ n, Started T H D τ (r n) (a n) (t n) (q n))
    (hi : ∀ n, Boxed (D*r n) (i n))
    (hx : Tendsto (fun n => position (r n) (i n)) atTop (𝓝 x)) :
    Tendsto (fun n => totalT (a n) (t n) (q n) (r n) τ j (i n)/(r n)^2) atTop (𝓝 (V T τ x)) := by
  have g := ((continuous_V T τ).tendsto x).comp hx
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hr.eventually (uniform_primitive hd D hk hT ht hh (show 0 < ε/3 by positivity)),
    Metric.tendsto_nhds.mp g (ε/3) (by positivity)] with n hn hn'
  apply lt_of_le_of_lt (dist_triangle _ (V T τ (position (r n) (i n))) _)
  rw [Real.dist_eq]
  simp only [Function.comp_apply] at hn'
  linarith [hn (h n) (hi n) j]

def gradientSample (T : Temperature d) (H D M τ : ℝ) (j : Fin d) (R : ℝ)
    (x : Space d) (v : ℝ) :=
  ∃ (a : Sites d → ℝ) (t : ℝ) (q : ℝ → Coeff (Sites d)) (i : Sites d),
    Started T H (D+1) τ R a t q ∧ Bounded q t M ∧ Boxed (D*R) i ∧
    x = position R i ∧ v = diff j 1 (totalT a t q R τ j) i / R

theorem sample_limit (hd : dimensions d)
    (hk : 0 ≤ K) (hT : SlopeBound T K) (ht : 0 ≤ τ) (hh : 0 ≤ H)
    (hm : 0 ≤ M) (D : ℝ) (j : Fin d) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ x ∈ Metric.closedBall 0 (Real.sqrt (d*D^2)), ∀ v,
      gradientSample T H D M τ j R x v → |v - Vgrad T τ j x| ≤ ε := by
  refine uniform_limit (isCompact_closedBall _ _) (continuous_Vgrad hT ht j) _ ?_ he
  intro r y v x hr hx _ hr₁ hp
  choose a t q i s b l e u using hp
  rw [funext e] at hx
  rw [funext u]
  exact diffusive_gradient j
    (fun n => potential_defect hd (s n).short (s n).motion (b n) j _)
    (by positivity) (mul_nonneg ht hm)
    (fun n => total_bound hd (b n) hm ht j) hr hr₁ l hx
    (fun g z => primitive_limit hd hk hT ht hh j hr s g z) (V_quotient hT ht j x)

theorem uniform_gradient (hd : dimensions d)
    (hk : 0 ≤ K) (hT : SlopeBound T K) (ht : 0 ≤ τ) (hh : 0 ≤ H)
    (hm : 0 ≤ M) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ {a t q}, Started T H (D+1) τ R a t q →
      Bounded q t M → ∀ {x}, Boxed (D*R) x → ∀ j,
      |(totalT a t q R τ j (axes d j x) - totalT a t q R τ j x) / R -
        Vgrad T τ j (position R x)| ≤ ε := by
  have f := eventually_all.mpr (fun j => sample_limit hd hk hT ht hh hm D j he)
  filter_upwards [f,eventually_gt_atTop (0:ℝ)] with R e hr a t q s b x hx j
  have z := e j (position R x) (hx.ball hr) (diff j 1 (totalT a t q R τ j) x / R) ⟨a,t,q,x,s,b,hx,rfl,rfl⟩
  simpa only [diff,show shift j 1 x = axes d j x from
    (shift_succ j 0 x).trans (by rw [shift_zero])] using z

end PureHeat.Lattice
