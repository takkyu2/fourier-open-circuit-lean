module

public import Heat.HeatVersusEnergy
public import Heat.LocalFields

/-! Zero heat overlap with every representative in the fixed sector. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem orbit_depend (ht : 0 < T) (m : Y ∈ physicalSpan T 𝒜) (z : Env l)
    (x y : Gas l) (e : Circuit.energy x = Circuit.energy y) :
    Y l (z,x) = Y l (z,y) := by
  obtain ⟨U,k,c,rfl⟩ := physical_unpack m
  simp only [Pi.add_apply,Pi.smul_apply,(stationary_of_mem ht k).1.1 l z x y,mass,e]

theorem hot_zero (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (t : ℝ)
    (m : Y ∈ physicalSpan T 𝒜) (q : Square T (Y l)) :
    innerV T (Y l) (hot h t l) = 0 := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have r : ∀ᵐ z ∂base l, Integrable (fun x => (Y l (z,x))^2) (law T l) :=
    q.lp.integrable_sq.prod_right_ae
  rw [innerV_fiber ht q (hot_sq hd ht h t l)]
  suffices k : ∀ᵐ z ∂base l,
      cov (law T l) (fun x => Y l (z,x)) (fun x => hot h t l (z,x)) = 0 by
    rw [integral_congr_ae k,integral_zero,zero_div]
  filter_upwards [r] with z g
  have w : Measurable (fun x => Y l (z,x)) := q.meas.comp (measurable_prodMk_left (x:=z))
  rw [cov_symm]
  exact current_against hd ht z.1 t h w (memLp_two_iff_integrable_sq
    w.aestronglyMeasurable |>.mpr g) (orbit_depend ht m z)

end PureHeat.Charges
