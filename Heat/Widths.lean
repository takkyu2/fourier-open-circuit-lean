module

public import Heat.Darboux

/-! A countable supply of auxiliary chart cuts, disjoint from pulse boundaries. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

theorem width_range (n : ℕ) : width n ∈ Set.Ioo eps (2*eps) := by
  have := eps_pos
  unfold width
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  rw [show 2*eps = eps+eps by ring]
  exact add_lt_add_right (div_lt_self this (by linarith [(show 0 ≤ (n:ℝ) by positivity)])) _

theorem width_limit : Tendsto width atTop (𝓝 eps) := by
  have k : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have q := (tendsto_const_nhds (x:=eps)).div_atTop k
  unfold width
  simpa only [add_zero] using q.const_add eps

theorem width_step (p : w ∈ Set.Ioo eps (2*eps)) : w ≤ -w+step := by
  unfold step
  have h := p.2
  unfold eps at h
  linarith

theorem clear_soon (a : SitesOf l → ℝ) :
    ∀ᶠ n in atTop, ∀ e : Wire l, ∀ k : ℤ,
      |phase d a e + (k:ℝ)| ≤ width n → |phase d a e + (k:ℝ)| ≤ eps := by
  rw [eventually_all]
  intro e
  let I := returns (phase d a) e (-1) 1
  have h (k : ℤ) (_ : k ∈ I) :
      ∀ᶠ n in atTop, |phase d a e + (k:ℝ)| ≤ width n → |phase d a e + (k:ℝ)| ≤ eps := by
    rcases le_or_gt |phase d a e + (k:ℝ)| eps with h|h
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [width_limit.eventually (gt_mem_nhds h)] with n k
    exact fun s => (not_le.mpr k s).elim
  filter_upwards [I.eventually_all.mpr h] with n p k y
  apply p k _ y
  unfold I
  rw [mem_returns]
  have b := (width_range n).2
  unfold eps at b
  obtain ⟨t,u⟩ := abs_le.mp y
  exact ⟨by linarith,by linarith⟩

def narrow (a : SitesOf l → ℝ) (w : ℝ) :=
  ∀ e : Wire l, ∀ k : ℤ, |phase d a e + (k:ℝ)| ≤ w → |phase d a e + (k:ℝ)| ≤ eps

theorem narrow.clear_both (p : narrow a w) (h : eps < w) :
    clear a (-w) ∧ clear a w := by
  have q := eps_pos.trans h
  have k : ∀ e : Wire l, ∀ m : ℤ, |phase d a e + (m:ℝ)| ≠ w :=
    fun e m g => h.not_ge (g ▸ p e m g.le)
  constructor
  · intro e m b
    apply k e m
    rw [show phase d a e + (m:ℝ) = -w by linarith,abs_neg,abs_of_pos q]
  intro e m b
  apply k e m
  rw [show phase d a e + (m:ℝ) = w by linarith,abs_of_pos q]

def indexed (a : SitesOf l → ℝ) (t : ℝ) (e : Wire l) := ⌊t - phase d a e⌋

theorem clear.near (h : clear a t) :
    ∀ᶠ b in 𝓝 a, clear b t ∧ indexed b t = indexed a t := by
  have k (e : Wire l) :
      ∀ᶠ b in 𝓝 a, (∀ m : ℤ, t - phase d b e ≠ m) ∧ indexed b t e = indexed a t e := by
    let y := t - phase d a e
    have p : (⌊y⌋ : ℝ) < y := (Int.floor_le y).lt_of_ne (h e _).symm
    have u : Continuous (fun b : SitesOf l → ℝ => t - phase d b e) := by
      unfold phase;fun_prop
    filter_upwards [u.continuousAt.eventually (lt_mem_nhds p),
      u.continuousAt.eventually (gt_mem_nhds (Int.lt_floor_add_one y))] with b i j
    have eq : ⌊t - phase d b e⌋ = ⌊y⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt i,j⟩
    refine ⟨fun m g => ?_,eq⟩
    rw [g,Int.floor_intCast] at eq
    have r : (⌊y⌋:ℝ) < (m:ℝ) := lt_of_lt_of_eq i g
    rw [eq] at r
    exact lt_irrefl _ r
  filter_upwards [eventually_all.mpr k] with b hb
  exact ⟨fun e => (hb e).1,funext fun e => (hb e).2⟩

theorem indices_returns {b : SitesOf l → ℝ} (p : indexed b t = indexed a t)
    (q : indexed b u = indexed a u) (e : Wire l) :
    returns (phase d b) e t u = returns (phase d a) e t u :=
  congrArg₂ Finset.Ioc (congrFun p e) (congrFun q e)

theorem indices_active {b : SitesOf l → ℝ} (p : indexed b t = indexed a t)
    (q : indexed b u = indexed a u) :
    active (phase d b) t u = active (phase d a) t u := by
  ext e
  simp only [active,Set.mem_ofPred_eq,← mem_returns,indices_returns p q e]

theorem same_schedule (p : clear a t) (q : clear a u) :
    ∀ᶠ b in 𝓝 a, active (phase d b) t u = active (phase d a) t u := by
  filter_upwards [p.near,q.near] with b r s
  exact indices_active r.2 s.2

theorem window_monotone {t u : ℝ} (p : -w ≤ t) (q : u ≤ w) :
    active (phase d a) t u ⊆ window a w := by
  rintro e ⟨m,h,k⟩
  exact ⟨m,p.trans_lt h,k.trans q⟩

end PureHeat.Mechanics
