module

public import Heat.ProfileFrame
public import Heat.EraseOutside

/-! The warmer reference temperature can be changed exactly, even for unbounded changes of density. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {K J : Finset (Sites d)}

open Gibbs
open Spatial (baseLaw)
variable {Q : SitesOf l → ℝ} {P : Sites d → ℝ} {D : Finset (Sites d)}

theorem warm (hd : dimensions d) (g : Range Q m U) :
    Weight (baseLaw U l) (densityRatio U Q (geometry l)) := by
  refine ⟨ratio_meas hd ..,fun _ => Real.exp_pos _,?_⟩
  filter_upwards [Spatial.plus_base g.upper l] with z hz
  exact Real.exp_le_one_iff.mpr (sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (g.beta_nonneg i)) (hz.at_zero hd z.1 i))

theorem constant_gibbs (hd : dimensions d) (hb : 0 < b) (h : b ≤ U) (l : Size d) :
    gibbs U (fun _ => b) (geometry l) (angles l) = baseLaw b l := by
  have q : Range (fun _ : SitesOf l => b) b U := ⟨hb,h,fun _ => le_rfl,fun _ => h⟩
  have a := Mechanics.ensemble_mp hd q
  rw [Mechanics.constant_law hd hb] at a
  exact (measurePreserving_fst.comp a).map_eq.symm.trans
    (measurePreserving_fst.comp (Mechanics.extract_mp hb l)).map_eq

theorem density_mul (b U : ℝ) (Q : SitesOf l → ℝ) (x : Sample (geometry l)) :
    densityRatio U (fun _ => b) (geometry l) x * densityRatio b Q (geometry l) x =
      densityRatio U Q (geometry l) x := by
  rw [densityRatio,densityRatio,densityRatio,← Real.exp_add,← sum_add_distrib]
  congr 1; apply sum_congr rfl;intro i _
  unfold beta;ring

theorem change_int (hd : dimensions d) (hb : 0 < b) (h : b ≤ U) (g : Range Q m U) :
    Integrable (densityRatio b Q (geometry l)) (baseLaw b l) := by
  have := Spatial.base_prob g.upper l
  have q : Range (fun _ : SitesOf l => b) b U := ⟨hb,h,fun _ => le_rfl,fun _ => h⟩
  rw [← constant_gibbs hd hb h]
  apply (warm hd q).iff_int.mpr
  simp only [density_mul]
  exact (warm hd g).int

end PureHeat.Bulk
