module

public import Heat.TemperatureShift
public import Heat.Specific

/-! Exact finite expectation identity at an arbitrary reference temperature, plus a global exponential moment. -/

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

theorem cold_avg (hd : dimensions d) (hb : 0 < b) (h : b ≤ U) (g : Range Q m U)
    (F : Sample (geometry l) → ℝ) :
    avg (baseLaw b l) (fun x => densityRatio b Q (geometry l) x * F x) =
    avg (baseLaw U l) (fun x => densityRatio U Q (geometry l) x * F x) /
      avg (baseLaw U l) (densityRatio U (fun _ => b) (geometry l)) := by
  have := Spatial.base_prob g.upper l
  have q : Range (fun _ : SitesOf l => b) b U := ⟨hb,h,fun _ => le_rfl,fun _ => h⟩
  rw [← constant_gibbs hd hb h]
  exact ((warm hd q).expect _).trans (by simp only [← mul_assoc,density_mul])

theorem changing_base (hd : dimensions d) (hb : 0 < b) (h : b ≤ U) (g : Range Q m U)
    (F : Sample (geometry l) → ℝ) :
    avg (gibbs U Q (geometry l) (angles l)) F =
    avg (baseLaw b l) (fun z => densityRatio b Q (geometry l) z * F z) /
      avg (baseLaw b l) (densityRatio b Q (geometry l)) := by
  have := Spatial.base_prob g.upper l
  have q : Range (fun _ : SitesOf l => b) b U := ⟨hb,h,fun _ => le_rfl,fun _ => h⟩
  have k := cold_avg hd hb h g (fun _ => 1)
  simp only [mul_one] at k
  rw [cold_avg hd hb h g,k,div_div_div_cancel_right₀ (warm hd q).mass.ne']
  exact (warm hd g).expect _

theorem fuel_integrable (hd : dimensions d) (hb : 0 < b) (h : b ≤ U) (l : Size d) :
    Integrable (fun x => Real.exp ((1/b-1/U)*Circuit.energy x.2)) (baseLaw b l) := by
  have q : Range (fun _ : SitesOf l => U) b U := ⟨hb,h,fun _ => h,fun _ => le_rfl⟩
  convert change_int hd hb h q using 1
  ext x
  rw [← Response.total_heat hd _ 0 x,densityRatio,mul_sum]
  simp only [beta,neg_sub]

end PureHeat.Bulk
