module

public import Heat.VelocityRange

/-! Strict positive response at positive width, with a linear upper bound at zero. -/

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

theorem area_nonzero (hd : dimensions d) (ht : 0 < T) (hs : 0 < s) (i : SitesOf l) :
    Process.damp s (3/4)*(T/π)/2 ≤ Process.lap s (variance (equilibrium T l) (velocity i)) := by
  have := eq_prob ht l
  let f := variance (equilibrium T l) (velocity i)
  have k : Process.regular s f := ((v_power hd ht i).einstein (v_steady hd ht i) hs).1
  have e : Set.Ioc (1/4:ℝ) (3/4) ⊆ Set.Ioi (0:ℝ) := fun _ h =>
    lt_trans (by norm_num) h.1
  have g : IntegrableOn (fun t => Process.damp s t * f t) (Set.Ioi (0:ℝ)) volume := k
  refine le_trans ?_ (setIntegral_mono_set g (ae_of_all _ fun t =>
    mul_nonneg (damp_pos s t).le (ms_pos _ _)) (Eventually.of_forall fun t => @e t))
  have q : IntegrableOn (fun _ => Process.damp s (3/4)*(T/π)) (Set.Ioc (1/4:ℝ) (3/4))
      volume := integrableOn_const (by rw [Real.volume_Ioc];simp)
  refine le_trans ?_ (setIntegral_mono_on q (g.mono_set e) measurableSet_Ioc ?_)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc];norm_num;ring_nf;exact le_rfl
  intro t p
  have v : Process.damp s (3/4) ≤ Process.damp s t :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left p.2 (neg_nonpos.mpr hs.le))
  exact mul_le_mul v (variance_lower hd ht i ⟨p.1.le,p.2⟩) (by positivity) (damp_pos _ _).le

theorem v_finite_lower (hd : dimensions d) (ht : 0 < T) (hs : 0 < s) (i : SitesOf l) :
    s^2 * Process.damp s (3/4) * (T/π) / 4 ≤ Process.lap s (vCorr T i) := by
  have := eq_prob ht l
  have h := area_nonzero hd ht hs i
  rw [((v_power hd ht i).einstein (v_steady hd ht i) hs).2,le_div_iff₀ (sq_pos_of_pos hs)] at h
  change _ ≤ Process.lap s (K (equilibrium T l) (velocity i))
  linarith

theorem v_finite_upper (hd : dimensions d) (ht : 0 < T) (hs : 0 < s) (i : SitesOf l) :
    Process.lap s (vCorr T i) ≤ s * (T/π) := by
  have := eq_prob ht l
  have h := (v_power hd ht i).einstein (v_steady hd ht i) hs
  have z := integral_mono h.1 ((damp_int hs).mul_const (2*T/π)) (fun t =>
    mul_le_mul_of_nonneg_left (variance_upper hd ht i t) (damp_pos _ _).le)
  rw [← Process.lap,h.2,integral_mul_const,damp_mass hs,div_le_iff₀ (sq_pos_of_pos hs)] at z
  change Process.lap s (K (equilibrium T l) (velocity i)) ≤ _
  have e : 1/s*(2*T/π)*s^2 = 2*(s*(T/π)) := by field_simp
  linarith

end PureHeat.Charges
