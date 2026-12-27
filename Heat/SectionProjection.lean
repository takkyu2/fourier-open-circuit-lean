module

public import Heat.EnergyFibers

/-! Disintegrating invariance and the vanishing energy moments simultaneously. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Classical
variable {Z Ω V : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace V]
  {μ : Measure Z} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {S : Ω → V} {F R : Z × Ω → ℝ}

open PureHeat.Lattice Clock Circuit
variable {d : ℕ} {l : Size d} {T : ℝ}

theorem project_energy {R : Z × Charges.Gas l → ℝ} (p : 0 < T) (f : Measurable R)
    (r : MemLp R 2 (μ.prod (Charges.law T l)))
    (v : condExp (observed Z Circuit.energy) (μ.prod (Charges.law T l)) R =ᵐ[μ.prod (Charges.law T l)] 0) :
    ∀ᵐ z ∂μ, Vanishes T (fun x => R (z,x)) := by
  have i := prob_eq (SitesOf l) (Charges.Wire l) p
  have w (s : ℝ) : ∀ᵐ x ∂Charges.law T l, ‖Charges.wave |s| (Circuit.energy x)‖ ≤ 1 := by
    filter_upwards [ae_safe (fun _ => p)] with x hx
    rw [Real.norm_eq_abs,← common_energy]
    exact (common_ray univ (abs_nonneg _)).size hx
  have b (q : ℚ) := project_fiber energy_read r v
    (Charges.wave_cont |(q:ℝ)|).measurable (w q)
  filter_upwards [ae_all_iff.mpr b,fiber_lp f r] with z a u
  exact rational_vanish ⟨p,f.comp (measurable_const.prodMk measurable_id),
    u.integrable (by norm_num)⟩ a

omit [IsProbabilityMeasure μ] in
theorem fiber_period {X E : Type} {w : Wiring X E} {A : Z → E → ℝ}
    {F : Z × Config X E → ℝ} (ht : 0 < T) (hs : ∀ z, Spaced w (A z))
    (h : ∀ n : ℤ, ∀ᵐ y ∂μ.prod (eqLaw X E T),
      F (y.1,route w (A y.1) 0 (-(n:ℝ)*2) y.2) = F y) :
    ∀ᵐ z ∂μ, Fixed w (A z) 0 T (fun x => F (z,x)) := by
  have := prob_eq X E ht
  have k := fun n => Measure.ae_ae_of_ae_prod (h n)
  filter_upwards [ae_all_iff.mpr k] with z v
  intro n
  have q := periodic_route (hs z) (n*2) 0 (-(n:ℝ)*2)
  push_cast at q
  rw [show (n:ℝ)*2 + -n*2 = 0 by ring] at q
  rw [q]
  exact v n

end PureHeat.Ergodic
