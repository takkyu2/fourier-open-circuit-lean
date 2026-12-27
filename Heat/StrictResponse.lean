module

public import Heat.DriveSpectrum

/-! Exact excess cost over the open value at every positive width. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

open Process

open Spatial (speedObs)

open Real

theorem heat_regular (hd : dimensions d) (ht : 0 < T) (hs : 0 < s) (h : Fin d → ℝ) :
    Process.regular s (bulkC T h) := by
  have a (l : Size d) : Measurable (Lattice.C l T h) := av_meas (angles l) hd ht h
  have k := measurable_of_tendsto_metrizable' (f:=fun l => Lattice.C l T h) (volumes d)
    a (tendsto_pi_nhds.mpr (volume_at hd ht h))
  obtain ⟨B,_,g⟩ := g_bound
  exact regular_bounded hs k (fun t => le_of_tendsto (volume_at hd ht h t).abs
    (Eventually.of_forall fun l => av_bound (angles l) hd ht h g _))

theorem resolved (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    (B : ℝ) (hs : 0 < s) :
    Process.lap s (adjustedBulk T h B) = bulkOpen T h s +
      B * Process.lap s (vLimit d T) / T^2 := by
  have p := (((v_integrable hd ht hs).const_mul B).div_const (T^2))
  have e (t : ℝ) : Process.damp s t * adjustedBulk T h B t =
      Process.damp s t * bulkC T h t + B*(Process.damp s t * vLimit d T t)/T^2 := by
    unfold adjustedBulk;ring
  rw [bulk_open_eq hd ht h hs]
  simp only [Process.lap,e]
  rw [integral_add (heat_regular hd ht hs h) p,integral_div,integral_const_mul]

theorem increasing (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    (hs : 0 < s) : StrictMono fun B => Process.lap s (adjustedBulk T h B) := by
  intro a b k
  dsimp only
  rw [resolved hd ht h _ hs,resolved hd ht h _ hs]
  exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right k
    (v_width_pos hd ht hs)) (sq_pos_of_pos ht)) _

end PureHeat.Charges
