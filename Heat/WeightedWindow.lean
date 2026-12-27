module

public import Heat.EnvelopeLimit

/-! Integrate any bounded local test and the same physical density under one common integrable majorant. -/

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

def weighted (P : Sites d → ℝ) (b U : ℝ) (K J : Finset (Sites d))
    (F : (↥J → Record d) → ℝ) (x : Sites d → ℝ) (z : Paint d) :=
  min (score P b K x z) (cap b U (neighbors K) z) *
    F (fun i => draw x z i.1)

theorem sampled_limited (P : Sites d → ℝ) (b U : ℝ) (K : Finset (Sites d))
    (h : Measurable F) (u : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    Limited (neighbors K ∪ J) (cap b U (neighbors K)) (weighted P b U K J F) := by
  refine ⟨((score_meas P b K).min ((cap_meas b U _).comp measurable_snd)).mul
    (h.comp (draw_meas J)),?_,?_⟩
  · intro z x y e
    have a := score_local P b K z x y
      (fun v hv => e (mem_union_left _ hv))
    have w : (fun i : ↥J => draw x z i.1) = fun i : ↥J => draw y z i.1 := by
      ext1 i
      have p : x i.1 = y i.1 := e (mem_union_right _ i.2)
      rw [draw,draw,p]
    unfold weighted
    dsimp only at a ⊢
    rw [w,a]
  intro x z
  have a : 0 ≤ min (score P b K x z) (cap b U (neighbors K) z) :=
    le_min (Real.exp_pos _).le (Real.exp_pos _).le
  exact ⟨mul_nonneg a (u _).1,
    (mul_le_of_le_one_right a (u _).2).trans (min_le_right ..)⟩

def unnormalized (P : Sites d → ℝ) (b : ℝ) (K J : Finset (Sites d))
    (ν : ProbabilityMeasure (Relative d)) (F : (↥J → Record d) → ℝ) :=
  avg (productLaw b (axes d) (clockLaw ν)) (fun x => localRatio P b K x * F (observe J id x))

end PureHeat.Bulk
