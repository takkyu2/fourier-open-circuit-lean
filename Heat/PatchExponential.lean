module

public import Heat.PatchBudget

/-! A volume-independent integrable upper bound including positive local changes of inverse temperature. -/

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

theorem weight_le (hd : dimensions d) (k : Fits (neighbors K) l)
    (g : Range P m U) (hb : b ∈ Set.Icc m U) (a : Lift l) (z : Paint d)
    (r : Spatial.plus z.2) :
    weight P b K (draw (environment l a).1 z) ≤ cap b U (neighbors K) z := by
  unfold weight cap
  have h := sub_nonneg.mpr (one_div_le_one_div_of_le (g.positive.trans_le hb.1) hb.2)
  refine Real.exp_le_exp.mpr (le_trans ?_ (mul_le_mul_of_nonneg_left (loaded_le hd k a z r) h))
  rw [mul_sum]
  have e : Set.EqOn (draw (environment l a).1 z) (sheet (reduce l) (inset l (a,z))) ↑(neighbors K) :=
    fun v h => (congrFun (finite_draw a z k) ⟨v,h⟩).symm
  apply sum_le_sum;intro i p
  apply mul_le_mul_of_nonneg_right
  · exact sub_le_sub_left (one_div_le_one_div_of_le (g.positive.trans_le (g.low i)) (g.high i)) _
  rw [heat_same e p,heat_eq hd (covers l)]
  have s : Spatial.plus (inset l (a,z)).2 := ⟨fun _ => r.1 _,fun _ => r.2 _⟩
  exact s.at_zero hd _ _

theorem extras_plus (hb : 0 < b) (d : ℕ) :
    ∀ᵐ z ∂extras b d, Spatial.plus z.2 := by
  have := prob_eq (Sites d) (Edge d) hb
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_safe (E:=Edge d) (fun _ : Sites d => hb))] with z p
  exact ⟨fun i => (p.1 i i).1.le,fun i => (p.1 i i).2.1.le⟩

end PureHeat.Bulk
