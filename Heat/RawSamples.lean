module

public import Heat.ObserveAngles
public import Heat.SampleReading
public import Heat.EnvironmentLaw

/-! Use one copy of the countable momentum and scatterer array as a source of finite and infinite readings. -/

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

abbrev Paint (d : ℕ) := ℝ × GasArray d

def extras (b : ℝ) (d : ℕ) : Measure (Paint d) := uniformTime.prod (eqLaw (Sites d) (Edge d) b)

theorem extras_prob (hb : 0 < b) (d : ℕ) : IsProbabilityMeasure (extras b d) := by
  have := prob_eq (Sites d) (Edge d) hb
  unfold extras
  infer_instance

def draw (x : Sites d → ℝ) (z : Paint d) (i : Sites d) : Record d :=
  (x i + z.1,z.2.1.1 i,z.2.1.2 i,fun e => (z.2.2.1 (i,e),z.2.2.2 (i,e)))

def bundle (z : Relative d × Paint d) : Field d :=
  (plant (z.1,z.2.1),z.2.2)

def inset (l : Size d) (z : Lift l × Paint d) : Sample (geometry l) :=
  (Charges.reset z.1 z.2.1,restrictGas (watch l 0) z.2.2)

theorem bundle_mp (hb : 0 < b) (ν : ProbabilityMeasure (Relative d)) :
    MeasurePreserving bundle ((ν : Measure (Relative d)).prod (extras b d))
      (productLaw b (axes d) (clockLaw ν)) := by
  have := prob_eq (Sites d) (Edge d) hb
  exact ((plant_mp ν).prod (MeasurePreserving.id (eqLaw (Sites d) (Edge d) b))).comp
    (measurePreserving_prodAssoc (ν : Measure (Relative d)) uniformTime
      (eqLaw (Sites d) (Edge d) b)).symm

theorem restrict_mp (hb : 0 < b) (l : Size d) :
    MeasurePreserving (restrictGas (watch l 0)) (eqLaw (Sites d) (Edge d) b)
      (eqLaw (SitesOf l) (Wire l) b) := by
  have := Gate.prob hb
  have p := stream_inj (index_inj (watch l 0)) (Gate.law b)
  have q := stream_inj (back_inj (watch l 0)) coin
  exact (p.prod p).prod (q.prod q)

theorem inset_mp (hb : 0 < b) (l : Size d) :
    MeasurePreserving (inset l) ((angles l).prod (extras b d))
      (productLaw b (geometry l) (angles l)) := by
  have := prob_eq (Sites d) (Edge d) hb
  have := prob_eq (SitesOf l) (Wire l) hb
  exact ((Charges.reset_mp l).prod (restrict_mp hb l)).comp
    (measurePreserving_prodAssoc (angles l) uniformTime (eqLaw (Sites d) (Edge d) b)).symm

end PureHeat.Bulk
