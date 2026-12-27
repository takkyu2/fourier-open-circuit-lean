module

public import Heat.ProjectionBound
public import Heat.OpenFields
public import Heat.Adjusted

/-! The Abel weight of the actual heat current in the whole finite Gibbs space. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Process
variable {d : ℕ} {l : Size d} {s t T B C L : ℝ}
  {J : ℝ → Family d} {X Y : Family d}

theorem heat_orbit (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) :
    Current T (hot h) := by
  refine ⟨hot_bounded hd ht h 0,fun l => current_power hd ht l h,fun s t => ?_⟩
  funext l x
  exact (hot_via hd h x s t).symm

theorem heat_weight (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    (l : Size d) (hs : 0 < s) : weight T (hot h) l s = T^2 * (s * response l T h s) := by
  have := prob_angles l
  have a : response l T h s = Process.lap s (Lattice.C l T h) := (av_lap (angles l) hd ht h hs).2.symm
  have b (t) : Lattice.C l T h t =
      K (equilibrium T l) (fun t => hot h t l) t / density (SitesOf l) T :=
    (joint_entry hd ht l h h t).symm
  have p := vol_pos l
  rw [a,funext b]
  simp only [weight,Process.lap,← mul_div_assoc,integral_div]
  rw [show density (SitesOf l) T = volumeOf l * T^2 from rfl]
  field_simp

theorem heat_no_weight (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) :
    NoWeight T (hot h) := by
  intro δ e
  have y := (Lattice.open_fourier hd ht h).2.const_mul (T^2)
  rw [mul_zero] at y
  have near : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,r,u⟩ := (near.and (y.eventually (gt_mem_nhds e))).exists
  refine ⟨s,r,?_⟩
  have w := ((volume_open hd ht h r).const_mul s).const_mul (T^2)
  filter_upwards [w.eventually (gt_mem_nhds u)] with l g
  rw [heat_weight hd ht h l r]
  exact le_of_lt g

end PureHeat.Charges
