module

public import Heat.WarmEnvelope
public import Heat.SupportHeat
public import Heat.WindowLink

/-! The physical reweighting of the whole torus is a function of the same fixed patch in every sufficiently large box. -/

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

theorem box_weight (hd : dimensions d) (k : Fits K l) (u : ∀ v ∉ K, P v = b)
    (x : Sample (geometry l)) :
    densityRatio b (P ∘ reprSite l) (geometry l) x = weight P b K (sheet (reduce l) x) := by
  rw [densityRatio,weight]
  congr 1
  rw [← sum_subset (subset_univ (K.image (reduce l))) ?_,sum_image (inject k)]
  · refine sum_congr rfl fun v a => ?_
    rw [heat_eq hd (covers l),Function.comp_apply,k v a,beta,neg_sub]
  intro i _ h
  have n : reprSite l i ∉ K := fun e => h (mem_image.mpr ⟨_,e,reduce_repr _ _⟩)
  rw [Function.comp_apply,u _ n,beta,sub_self,neg_zero,zero_mul]

theorem pull_weight (hd : dimensions d) (k : Fits (neighbors K) l)
    (u : ∀ v ∉ K, P v = b) (a : Lift l) (z : Paint d) :
    densityRatio b (P ∘ reprSite l) (geometry l) (inset l (a,z)) =
    weight P b K (draw (environment l a).1 z) := by
  rw [box_weight hd (K:=K) (fun v h => k v (mem_union_left _ h)) u]
  apply weight_same
  exact fun i h => congrFun (finite_draw a z k) ⟨i,h⟩

theorem infinite_weight (hd : dimensions d) (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d))
    {x : Relative d} (h : x.1 0 = 0 ∧ short (axes d) x.1) (z : Paint d) :
    localRatio P b K (bundle (x,z)) = weight P b K (draw x.1 z) := by
  have g : Cover (axes d) id := fun _ _ => rfl
  have e : sheet id (bundle (x,z)) = draw x.1 z := by
    ext1 i
    exact congrFun (infinite_draw (J:={i}) h z) ⟨i,mem_singleton_self i⟩
  rw [← e]
  simp only [localRatio,weight,heat_eq hd g,id]

end PureHeat.Bulk
