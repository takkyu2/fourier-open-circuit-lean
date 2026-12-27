module

public import Heat.Stretch
public import Heat.Distributed

/-! Vanishing of integrated non-energy currents for a bond and spatial tests. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {d : ℕ} {t u R m U τ σ ε : ℝ} {l : Size d} {T : Temperature d}

/-- The rotating coordinates have their actual uniform distribution. -/
theorem no_stretch_uniform {I : Type*} (hd : dimensions d) (m U : ℝ)
    (ht : 0 ≤ τ) (hu : 0 ≤ σ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ T : Temperature d, Range T m U → ∀ l : Size d, ∀ (S : Finset I) (c : I → ℝ) (p : I → SitesOf l),
    ∑ i ∈ S, |c i| ≤ C/R →
    Accuracy (physicalGibbs l U T R) (fun x => ∑ i ∈ S, c i*changeAt l (p i) R τ σ x) 0 ε := by
  filter_upwards [stretch_vanish (I:=I) hd m U ht hu C he] with R h T g l
  have := localGibbs_prob hd g l R
  exact h T g l (physicalGibbs l U T R) Prod.fst measurePreserving_fst Prod.snd measurable_snd

theorem no_stretch {I : Type*} (hd : dimensions d) (g : Range T m U)
    (ht : 0 ≤ τ) (hu : 0 ≤ σ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ l : Size d, ∀ (S : Finset I) (c : I → ℝ) (p : I → SitesOf l),
    ∑ i ∈ S, |c i| ≤ C/R →
    Accuracy (physicalGibbs l U T R) (fun x => ∑ i ∈ S, c i*changeAt l (p i) R τ σ x) 0 ε := by
  filter_upwards [no_stretch_uniform (I:=I) hd m U ht hu C he] with R h
  exact h T g

theorem one_stretch {T : Temperature 1} (g : Range T m U) (ht : 0 ≤ τ) (hu : 0 ≤ σ)
    (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ l : Size 1, ∀ i : SitesOf l,
    Accuracy (physicalGibbs l U T R) (fun x => (1/R)*changeAt l i R τ σ x) 0 ε := by
  filter_upwards [no_stretch (I:=Unit) one_dim g ht hu 1 he,eventually_gt_atTop 0] with R h r l i
  simpa using h l {()} (fun _ => 1/R) (fun _ => i)
    (by simp [abs_of_pos r])

theorem spatial_stretch {ψ : Space d → ℝ} (hd : dimensions d) (g : Range T m U)
    (ht : 0 ≤ τ) (hu : 0 ≤ σ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, Accuracy (physicalGibbs l U T R)
      (fun x => (1/R)^d * ∑ i, ψ (position R (reprSite l i)) * ((1/R)*changeAt l i R τ σ x)) 0 ε := by
  obtain ⟨D,M,hD,hM,hS,hB⟩ := test_bounds hψ hc
  filter_upwards [no_stretch (I:=Sites d) hd g ht hu (countBound d D*M) he,
    eventually_ge_atTop 1] with R h hr
  filter_upwards [eventually_wide d (D*R)] with l hl
  have p : 0 < R := by linarith
  let c (i : Sites d) := ((1/R)^d*ψ (position R i))*(1/R)
  have y : ∑ i ∈ windowSites d (D*R), |c i| ≤ countBound d D*M/R := by
    refine (sum_le_sum (g:=fun _ => ((1/R)^d*M)*(1/R)) ?_).trans ?_
    · intro i _
      simp only [c,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 1/R)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _) (by positivity))
        (by positivity)
    · rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc,mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (scaled_count d hD.le hr) hM.le) p.le
  convert h l _ _ (reduce l) y using 1
  ext x
  rw [torus_sum hD.le p hl hS (fun i => (1/R)*changeAt l i R τ σ x),mul_sum]
  exact sum_congr rfl fun i _ => by unfold c;ring

end PureHeat.Lattice
