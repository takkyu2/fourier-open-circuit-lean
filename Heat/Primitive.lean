module

public import Heat.Cells
public import Heat.Interlaced

/-! Convergence of every interleaved potential to the integrated temperature. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {x y : Sites d}
  {M t u : ℝ} {j l : Fin d} {N : ℕ}


def V (T : Temperature d) (τ : ℝ) (x : Space d) := ∫ s in (0:ℝ)..τ, theta T x s

theorem continuous_V (T : Temperature d) (τ : ℝ) : Continuous (V T τ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f:=theta T)
    (continuous_theta T) continuous_const

def totalT (a : Sites d → ℝ) (t : ℝ) (q : ℝ → Coeff (Sites d)) (R τ : ℝ) (j : Fin d) :=
  potential a t q (blocks (R^2) τ) j

variable [NeZero d] {T : Temperature d} {R τ H K D ε : ℝ}

theorem Started.primitive (hd : dimensions d) (h : Started T H D τ R a t q)
    (hc : Calibrated T D τ R ε) (hr : 0 < R) (hk : 0 ≤ K) (hT : SlopeBound T K)
    (ht : 0 ≤ τ) (he : 0 ≤ ε) (hh : 0 ≤ H) (hx : Boxed (D*R) x) (j : Fin d) :
    |totalT a t q R τ j x / R^2 - V T τ (position R x)| ≤
      (H/R+24*(K/R)+ε)*τ + ‖T‖/R^2 := by
  unfold totalT potential tally V
  refine quadrature (by positivity) ht (by positivity) (norm_nonneg T) _ _
    ((continuous_theta T).comp (continuous_const.prodMk continuous_id))
    (theta_le T _) ?_
  intro n _ s hs f g
  have z := label_time hd a x j (start a t x+n)
  push_cast at z
  apply h.layer hd hc hr hk hT hx hs (.inl rfl)
  · linarith [start_time a t x,Nat.cast_nonneg (α:=ℝ) n]
  · unfold age
    rw [abs_le]
    constructor <;> linarith [start_time a t x]

theorem uniform_primitive (hd : dimensions d) (D : ℝ)
    (hk : 0 ≤ K) (hT : SlopeBound T K) (ht : 0 ≤ τ) (hh : 0 ≤ H) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ {a t q}, Started T H D τ R a t q →
      ∀ {x}, Boxed (D*R) x → ∀ j, |totalT a t q R τ j x / R^2 - V T τ (position R x)| ≤ ε := by
  let δ := ε/(2*(τ+1))
  have hd' : 0 < δ := by unfold δ;positivity
  have gd : δ*τ < ε := by
    have z : δ*(2*(τ+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have s : Tendsto (fun R : ℝ => (H/R+24*(K/R)+δ)*τ+‖T‖/R^2) atTop (𝓝 (δ*τ)) := by
    have z (c : ℝ) : Tendsto (fun R : ℝ => c/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have p := (z ‖T‖).comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
    simpa [Function.comp_def] using
      (((z H).add ((z K).const_mul 24)).add_const δ |>.mul_const τ).add p
  filter_upwards [thermal_uniform hd T D τ hd',eventually_gt_atTop 0,s.eventually (gt_mem_nhds gd)]
    with R hc hr hg a t q h x hx j
  exact (h.primitive hd hc hr hk hT ht hd'.le hh hx j).trans hg.le

end PureHeat.Lattice
