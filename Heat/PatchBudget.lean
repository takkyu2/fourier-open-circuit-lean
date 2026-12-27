module

public import Heat.PatchDensity

/-! Only the raw momenta from the neighborhood can contribute to the tilted cells. -/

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

theorem zero_env (K : Finset (Sites d)) (a : Lift l) (ξ : Gas l) :
    Set.EqOn (sheet (c:=geometry l) (reduce l) (a,ξ))
      (sheet (c:=geometry l) (reduce l) (a,Spatial.filled ((neighbors K).image (reduce l)) ξ))
      ↑(neighbors K) := by
  intro v h
  have p : reduce l v ∈ (neighbors K).image (reduce l) := mem_image_of_mem _ h
  simp only [sheet,Function.comp_apply,read,Spatial.filled,ite_eq_left p]

theorem total_filled (k : Fits D l) (z : Paint d) :
    Circuit.energy (Spatial.filled (D.image (reduce l)) (restrictGas (watch l 0) z.2)) =
    raw D z := by
  rw [Circuit.energy,← sum_subset (subset_univ (D.image (reduce l))) ?_,sum_raw k]
  · exact sum_congr rfl fun i h => by simp only [Spatial.filled,ite_eq_left h]
  exact fun i _ h => by simp only [Spatial.filled,ite_eq_right h,add_zero]

theorem loaded_le (hd : dimensions d) (k : Fits (neighbors K) l)
    (a : Lift l) (z : Paint d) (r : Spatial.plus z.2) :
    (∑ v ∈ K, heat v (draw (environment l a).1 z)) ≤ raw (neighbors K) z := by
  let y := inset l (a,z)
  let q := Spatial.filled ((neighbors K).image (reduce l)) y.2
  have qx : Spatial.plus q := Spatial.plus.fill
    (show Spatial.plus y.2 from ⟨fun _ => r.1 _,fun _ => r.2 _⟩)
  have eq : Set.EqOn (draw (environment l a).1 z) (sheet (reduce l) (c:=geometry l) (y.1,q))
      ↑(neighbors K) := by
    apply Set.EqOn.trans _ (zero_env K y.1 y.2)
    exact fun v h => (congrFun (finite_draw a z k) ⟨v,h⟩).symm
  rw [← total_filled k z]
  change _ ≤ Circuit.energy q
  have j : Fits K l := fun v p => k v (mem_union_left _ p)
  rw [← Response.total_heat hd (geometry l) 0 (y.1,q)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (K.image (reduce l))) (fun i _ _ => qx.at_zero hd y.1 i))
  rw [sum_image (inject j)]
  exact le_of_eq (sum_congr rfl fun i h => by rw [heat_same eq h,heat_eq hd (covers l)])

end PureHeat.Bulk
