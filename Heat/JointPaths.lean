module

public import Heat.JointEquilibrium

/-! One full set supports all observations and all real time shifts, also after arbitrary reweighting. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {K J : Finset (Sites d)}

open PL
open Charges (uniformTime watch)
open Spatial (restrictGas index backLink stream_inj index_inj back_inj)

theorem ae_clock (ν : ProbabilityMeasure (Relative d)) :
    ∀ᵐ a ∂clockLaw ν, a.1 0 ∈ Set.Ioo (0:ℝ) 2 := by
  have h : ∀ᵐ r ∂uniformTime, r ∈ Set.Ioo (0:ℝ) 2 := by
    have p : ∀ᵐ r ∂uniformTime, r ≠ (2:ℝ) := by rw [ae_iff];simp [uniformTime]
    have q : ∀ᵐ r ∂uniformTime, r ∈ Set.Ioc (0:ℝ) 2 :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
    filter_upwards [p,q] with r b k
    exact ⟨k.1,lt_of_le_of_ne k.2 b⟩
  apply (ae_map_iff plant_meas.aemeasurable
    (((measurable_pi_apply (0:Sites d)).comp measurable_subtype_coe) measurableSet_Ioo)).2
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z a
  change (plant z).1 0 ∈ Set.Ioo (0:ℝ) 2
  rwa [plant_at]

theorem act_flow (hd : dimensions d) (ht : 0 < T) (ν : ProbabilityMeasure (Relative d))
    (W : Field d → ENNReal) :
    ∀ᵐ x ∂(productLaw T (axes d) (clockLaw ν)).withDensity W, act 0 x = x ∧
      ∀ t, safe (act t x).2 ∧ Complete (axes d) (act t x).1.1 (act t x).2 ∧
      ∀ u, act u (act t x) = act (t+u) x := by
  have := prob_eq (Sites d) (Edge d) ht
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_clock ν),
    Measure.quasiMeasurePreserving_snd.ae (ae_safe (E:=Edge d) (fun _ : Sites d => ht))] with x h k
  refine ⟨act_zero hd h,fun t => ?_⟩
  have m := mesh_safe hd x.1.2 0 t k
  exact ⟨m,complete hd (act t x).1.2 m,act_add hd x t⟩

end PureHeat.Bulk
