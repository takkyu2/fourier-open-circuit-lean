module

public import Heat.Plane

/-! Characteristic functions at diffusive scales with arbitrary varying schedules. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Real

variable {d : ℕ}

def decay (ξ : Space d) (τ : ℝ) := exp (-(τ * (‖ξ‖^2/4)))

variable {R n : ℕ → ℝ} {τ : ℝ}

theorem expense_small (ξ : Space d) (h : Tendsto R atTop atTop) :
    Tendsto (fun m => expense ξ (R m)) atTop (𝓝 0) := by
  have z := ((expense_limit ξ).comp h).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h)
  apply z.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with m hm
  simp
  field_simp

theorem time_product (ξ : Space d) (h : Tendsto R atTop atTop)
    (g : Tendsto (fun m => n m / (R m)^2) atTop (𝓝 τ)) :
    Tendsto (fun m => n m * expense ξ (R m)) atTop (𝓝 (τ*(‖ξ‖^2/4))) := by
  apply (g.mul ((expense_limit ξ).comp h)).congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with m hm
  simp only [Function.comp_apply]
  field_simp

theorem error_small (ξ : Space d) (h : Tendsto R atTop atTop)
    (g : Tendsto (fun m => n m / (R m)^2) atTop (𝓝 τ)) :
    Tendsto (fun m => waveError (n m) (expense ξ (R m))) atTop (𝓝 0) := by
  have c := expense_small ξ h
  have p := time_product ξ h g
  have z := ((p.const_mul 3).add (c.const_mul 2)).rexp
  have s := ((p.mul c).sqrt.const_mul 2).add (c.const_mul 5)
  have f := z.mul s
  simp only [mul_zero,Real.sqrt_zero,add_zero] at f
  apply f.congr'
  filter_upwards [h.eventually (regular_eventually ξ)] with m hm
  unfold waveError
  rw [mul_assoc (n m),← sq,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq hm.nonneg,
    show (3*n m+2)*expense ξ (R m) = 3*(n m*expense ξ (R m))+2*expense ξ (R m) by ring]
  ring

theorem converge_error {f g e : ℕ → ℝ} {z : ℝ} (hg : Tendsto g atTop (𝓝 z))
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, |f n-g n| ≤ e n) :
    Tendsto f atTop (𝓝 z) := by
  have l := hg.sub he
  have r := hg.add he
  rw [sub_zero] at l
  rw [add_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
    (hb.mono fun _ h => by linarith [abs_le.mp h]) (hb.mono fun _ h => by linarith [abs_le.mp h])

variable [NeZero d] {a : ℕ → Sites d → ℝ} {w : ℕ → Ancestry d} {x : ℕ → Sites d}
  {k : ℕ → ℤ} {t : ℕ → ℝ}

theorem walk_fourier (hd : dimensions d) (ha : ∀ m, short (axes d) (a m))
    (hw : ∀ m, Walk (a m) (t m) (x m) (k m) (w m)) (h : Tendsto R atTop atTop)
    (g : Tendsto (fun m => age (a m) (t m) (x m) (k m) / (R m)^2) atTop (𝓝 τ))
    (ξ : Space d) (θ : ℕ → ℝ) {c : ℝ}
    (hc : Tendsto (fun m => Fourier ξ (R m) (θ m) (x m)) atTop (𝓝 c)) :
    Tendsto (fun m => (w m).val (fun z => Fourier ξ (R m) (θ m) z.1)) atTop (𝓝 (decay ξ τ*c)) :=
  converge_error ((time_product ξ h g).neg.rexp.mul hc) (error_small ξ h g)
    ((h.eventually (regular_eventually ξ)).mono fun m hm => (hw m).error hd (ha m) hm (θ m))

end PureHeat.Lattice
