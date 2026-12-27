module

public import Heat.FourierOne
public import Heat.Phase

/-! Real displacement amplitude at any macroscopic observation under the local Gibbs law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical Real
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
    {t u R m U τ σ ε : ℝ} {l : Size d} {T : Temperature d}

variable [Fintype X] {Q : X → ℝ} {ν : Measure (Heights b)}

def envelope (b : Moves X d) (i : X) (t : ℝ) (z : Sample b) :=
  radius (component b z.1.1 true i t (mesh b z.1.1 0 t z.2))

theorem env_meas (hd : dimensions d) (b : Moves X d) (i : X) (t : ℝ) :
    Measurable (envelope b i t) :=
  ((component_env hd b true i t).div_const π).sqrt

theorem env_cond (hd : dimensions d) (ha : short b a) (g : Range Q m U) (ht : ReadTime t)
    (i : X) : Accuracy (conditional U Q b a)
      (fun z => radius (seen b a t (true,i) z)) 0 (cap m U/π) := by
  have := conditional_prob hd ha g
  have k : ∀ᵐ z ∂conditional U Q b a, safe z :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_safe (fun _ => g.upper))
  have f : (fun z => radius (seen b a t (true,i) z)^2) =ᵐ[conditional U Q b a]
      (fun z => seen b a t (true,i) z / π) := by
    filter_upwards [k] with z hz
    have p : 0 < seen b a t (true,i) z :=
      component_pos hd ha (mesh_safe hd ha _ _ hz) true i t
    exact sq_sqrt (div_nonneg p.le pi_pos.le)
  have q := seen_L2 hd ha g ht (true,i)
  constructor
  · rw [memLp_two_iff_integrable_sq (by
      have v : Measurable (seen b a t (true,i)) :=
        (meas_component hd ha _ _ _).comp ((ha.spacing hd).meas _ _)
      exact (v.div_const π).sqrt.aestronglyMeasurable)]
    exact ((int_of_lp q).div_const _).congr f.symm
  · simp only [sub_zero,ms]
    rw [integral_congr_ae f,integral_div]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans
      (seen_bound hd ha g ht (true,i))) pi_pos.le

theorem env_gibbs [IsProbabilityMeasure ν] (hd : dimensions d) (g : Range Q m U)
    (ht : ReadTime t) (i : X) :
    Accuracy (gibbs U Q b ν) (envelope b i t) 0 (cap m U/π) := by
  refine gibbs_accuracy hd g (env_meas hd _ _ _) ?_
  intro a
  have e : Gibbs.slice (envelope b i t ∘ enter b) a =
      (fun z => radius (seen b a.1 t (true,i) z)) := by
    ext z
    simp only [Gibbs.slice,Function.comp_apply,enter,envelope,arriving hd a.2,seen]
  rw [e]
  exact env_cond hd a.2 g ht i

theorem safe_gibbs (g : Range Q m U) (ν : Measure (Heights b)) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂gibbs U Q b ν, safe x.2 := by
  have := prob_eq X (Links X d) g.upper
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (measurePreserving_snd (μ:=ν) (ν:=eqLaw X (Links X d) U)).quasiMeasurePreserving.ae
    (ae_safe (fun _ => g.upper))

end PureHeat.Lattice
