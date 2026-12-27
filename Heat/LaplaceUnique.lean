module

public import Heat.ScreenIntegral

/-! Completeness on a countable set of ports, for arbitrary square-integrable weights. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

variable [Countable X] [Countable E]

theorem Null.zero (h : Null T F) (b : Bare T F) (m : Weight T F)
    (i : MemLp F 2 (eqLaw X E T)) : F =ᵐ[eqLaw X E T] 0 := by
  have := prob_eq X E m.temp
  obtain ⟨g,u,k⟩ := b.decode_ae m
  let ν := (eqLaw X E T).map encode
  have z : MeasurePreserving encode (eqLaw X E T) ν := ⟨encode_meas,rfl⟩
  have j : MemLp g (ENNReal.ofReal 2) ν := by
    rw [← z.map_eq,memLp_map_measure_iff u.aestronglyMeasurable z.measurable.aemeasurable]
    simpa using i.ae_eq k
  have l : ms (eqLaw X E T) F = 0 := by
    by_contra d
    have p := (ms_pos _ _).lt_of_ne (Ne.symm d)
    obtain ⟨G,q,_⟩ := j.exists_boundedContinuous_integral_rpow_sub_le
      (by norm_num : (0:ℝ) < 2) (half_pos p)
    let P : C(Screen X,ℝ) := ⟨G,G.continuous⟩
    have r : ms ν (fun x => g x - P x) ≤ ms (eqLaw X E T) F/2 := by
      change ms ν (fun x => g x - G x) ≤ _
      simpa only [ms,Real.rpow_two,Real.norm_eq_abs,sq_abs] using q
    have c : ms (eqLaw X E T) (fun x => F x-P (encode x)) = ms ν (fun x => g x-P x) := by
      refine Eq.trans ?_ (ms_push z (g:=fun x => g x-P x) (u.sub P.continuous.measurable))
      exact integral_congr_ae (k.mono fun x hx => congrArg (fun w => (w-P (encode x))^2) hx)
    rw [ms_sub i (screen_lp m.temp P),h.cont m.temp i P] at c
    linarith [ms_pos (eqLaw X E T) (fun x => P (encode x))]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (F x)) i.integrable_sq).mp l]
    with x hx
  exact sq_eq_zero_iff.mp hx

end PureHeat.Ergodic
