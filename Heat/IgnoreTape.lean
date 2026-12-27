module

public import Heat.DisplacementLimit
public import Heat.CouplingLimit
public import Heat.PeriodFixed

/-! Time invariance eliminates each whole tape. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F : Config X E → ℝ}

theorem Fixed.loss (g : Fixed w a t T F) (m : Measurable F)
    (hs : Spaced w a) (ht : 0 < T) (b : Bool) (n : ℕ) :
    (∫ z, ‖F (displaced w a b t n z) - F z.1‖ ∂(eqLaw X E T).prod (stream E)) =
      ∫ z, ‖F (fill b z.1 z.2)-F z.1‖ ∂(eqLaw X E T).prod (stream E) := by
  have := prob_eq X E ht
  have i : (F ∘ route w a (fromTime b t n) t) =ᵐ[eqLaw X E T] F := g _
  rw [← expect_push (g:=fun z => ‖F (displaced w a b t n z) - F z.1‖) ((hs.mp ht (fromTime b t n) t).prod (MeasurePreserving.id (stream E)))
    (((m.comp (disp_mp hs ht b t n).measurable).sub (m.comp measurable_fst)).norm)]
  refine integral_congr_ae ?_
  filter_upwards [(fill_mp ht b).quasiMeasurePreserving.ae i,Measure.quasiMeasurePreserving_fst.ae i] with z u v
  simp only [Function.comp_apply,Prod.map,displaced,id_eq,hs.via,hs.route_self] at u v ⊢
  rw [u,v]

/-- No integrable period-two invariant can distinguish independently redrawn tapes. -/
theorem Fixed.erase (g : Fixed w a t T F) (m : Measurable F) (i : Integrable F (eqLaw X E T))
    (hs : Spaced w a) (ht : 0 < T) (b : Bool) :
    ∀ᵐ z ∂(eqLaw X E T).prod (stream E), F (fill b z.1 z.2) = F z.1 := by
  have := prob_eq X E ht
  have l := coupling m i measurePreserving_fst (disp_mp hs ht b t) (disp_limit hs ht b t)
  simp_rw [g.loss m hs ht b] at l
  have h := tendsto_nhds_unique tendsto_const_nhds l
  have p := ((fill_mp ht b).integrable_comp m.aestronglyMeasurable).mpr i
  have q := (measurePreserving_fst (ν:=stream E) |>.integrable_comp m.aestronglyMeasurable).mpr i
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (p.sub q).norm).mp h]
    with z hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end PureHeat.Ergodic
