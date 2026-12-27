module

public import Heat.PulseMeas
public import Heat.PatchExponential
public import Heat.CylinderVariation

/-! The raw weights are jointly measurable and depend on just their stated coordinates. -/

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

open Charges (Fits fits_large GasArray)
variable {P : Sites d → ℝ}

open Gibbs
open Spatial (baseLaw)
variable {D : Finset (Sites d)}

variable {F : (↥J → Record d) → ℝ} {ε : ℝ}

theorem weight_meas (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d)) :
    Measurable (weight P b K) :=
  (Finset.measurable_fun_sum _ fun v _ => measurable_const.mul (heat_meas v)).exp

theorem density_meas (hd : dimensions d) (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d)) :
    Measurable (localRatio P b K) := by
  have a : Measurable fun z : Field d => sheet id z := by
    apply Measurable.of_eval
    intro v
    exact (measurable_pi_apply (⟨v,mem_singleton_self v⟩ : ↥({v} : Finset (Sites d)))).comp
      (observe_meas {v} id)
  have g : Cover (axes d) id := fun _ _ => rfl
  have t : localRatio P b K = weight P b K ∘ (fun z : Field d => sheet id z) := by
    ext1 z
    simp only [Function.comp_apply,weight,heat_eq hd g,id,localRatio]
  rw [t]
  exact (weight_meas ..).comp a

def score (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d))
    (x : Sites d → ℝ) (z : Paint d) := weight P b K (draw x z)

theorem score_meas (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d)) :
    Measurable (Function.uncurry (score P b K)) := by
  have a : Measurable (Function.uncurry (draw (d:=d))) := by
    apply Measurable.of_eval
    intro v
    exact (measurable_pi_apply (⟨v,mem_singleton_self v⟩ : ↥({v} : Finset (Sites d)))).comp
      (draw_meas {v})
  exact (weight_meas ..).comp a

theorem score_local (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d)) (z : Paint d) :
    LocalOn (neighbors K) (fun x => score P b K x z) := by
  intro x y k
  apply weight_same
  exact fun i p => by simp only [draw,k p]

end PureHeat.Bulk
