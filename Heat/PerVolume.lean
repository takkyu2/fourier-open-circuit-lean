module

public import Heat.FullSpace

/-! Fluctuation inner products and conditional disintegration on each periodic box. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

theorem vol_pos (l : Size d) : 0 < volumeOf l := bulk_pos l

theorem Square.plus (h : Square T F) (k : Square T G) :
    Square T (fun x => F x+G x) := ⟨h.meas.add k.meas,h.lp.add k.lp⟩

theorem Square.minus (h : Square T F) (k : Square T G) :
    Square T (fun x => F x-G x) := ⟨h.meas.sub k.meas,h.lp.sub k.lp⟩

theorem Square.scale (h : Square T F) (r : ℝ) :
    Square T (fun x => r*F x) := ⟨measurable_const.mul h.meas,h.lp.const_mul _⟩

theorem Square.pull (h : Square T F) {m : Box l → Box l}
    (p : MeasurePreserving m (equilibrium T l) (equilibrium T l)) :
    Square T (fun x => F (m x)) :=
  ⟨h.meas.comp p.measurable,h.lp.comp_measurePreserving p⟩

theorem sqV_pull (h : Square T F) {m : Box l → Box l}
    (p : MeasurePreserving m (equilibrium T l) (equilibrium T l)) :
    sqV T (fun x => F (m x)) = sqV T F := by rw [sqV,sqV,ms_push p h.meas]

theorem innerV_pull (h : Square T F) (g : Square T G) {m : Box l → Box l}
    (p : MeasurePreserving m (equilibrium T l) (equilibrium T l)) :
    innerV T (fun x => F (m x)) (fun x => G (m x)) = innerV T F G := by
  rw [innerV,innerV,cov_push p h.meas g.meas]

theorem sqV_pos (T : ℝ) (F : Box l → ℝ) : 0 ≤ sqV T F :=
  div_nonneg (ms_pos _ _) (vol_pos l).le

theorem schwarz (f : Square T F) (g : Square T G) :
    (innerV T F G)^2 ≤ sqV T F * sqV T G := by
  rw [innerV,sqV,sqV,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (cov_sq f.lp g.lp) (sq_nonneg _)

theorem innerV_dist (f : Square T F) (g : Square T G) (h : Square T H) :
    (innerV T F H-innerV T G H)^2 ≤ sqV T (fun x => F x-G x) * sqV T H := by
  simpa only [innerV,cov_sub_left f.lp g.lp h.lp,sub_div] using schwarz (f.minus g) h

theorem square_fiber (ht : 0 < T) (f : Square T F) :
    ∀ᵐ z ∂base l, MemLp (fun x => F (z,x)) 2 (law T l) := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  filter_upwards [(show Integrable (fun x => F x ^2) ((base l).prod (law T l))
    from f.lp.integrable_sq).prod_right_ae] with z hz
  exact (memLp_two_iff_integrable_sq
    (f.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hz

theorem innerV_fiber (ht : 0 < T) (f : Square T F) (g : Square T G) :
    innerV T F G =
      (∫ z, cov (law T l) (fun x => F (z,x)) (fun x => G (z,x)) ∂base l) / volumeOf l := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  unfold innerV cov equilibrium
  rw [integral_prod _ (show Integrable (fun x => F x*G x) ((base l).prod (law T l))
    from f.lp.integrable_mul g.lp)]

theorem sqV_fiber (ht : 0 < T) (f : Square T F) :
    sqV T F = (∫ z, ms (law T l) (fun x => F (z,x)) ∂base l) / volumeOf l := by
  have y := innerV_fiber ht f f
  simp only [innerV,cov_self] at y
  exact y

end PureHeat.Charges
