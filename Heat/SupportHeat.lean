module

public import Heat.InstantHeat

/-! An explicit finite domain of dependence of the local density change. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ}
  {K J : Finset (Sites d)}

open Band
variable {X : Type} {c : Moves X d} {p : Sites d → X} {e : Edge d}
  {P : Sites d → ℝ} {D : Finset (Sites d)}

def neighbors (K : Finset (Sites d)) := K ∪
  (K ×ˢ ((univ : Finset Bool) ×ˢ (univ : Finset ((Fin d × Bool) × Bool)))).image
    (fun x => endAt (axes d) x.2.2.2 (localWire (axes d) x.2.1 x.1 x.2.2.1))

theorem members {v : Sites d} (k : v ∈ K) (b : Bool) (p : Fin d × Bool) (s : Bool) :
    endAt (axes d) s (localWire (axes d) b v p) ∈ neighbors K := by
  exact mem_union_right _ (mem_image.mpr ⟨(v,b,p,s),
    mem_product.mpr ⟨k,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,rfl⟩)

theorem heat_same {x y : Sheet d} (h : Set.EqOn x y ↑(neighbors K))
    {v : Sites d} (k : v ∈ K) : heat v x = heat v y := by
  have m : x v = y v := h (mem_union_left _ k)
  have a (b : Bool) (p : Fin d × Bool) :
      pulse (localWire (axes d) b v p) x = pulse (localWire (axes d) b v p) y := by
    have u : x (localWire (axes d) b v p).1 = y (localWire (axes d) b v p).1 :=
      h (members k b p false)
    have w := h (mem_coe.mpr (members k b p true))
    rw [pulse,pulse,u,w]
  simp only [heat,a,m]

def weight (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d)) (y : Sheet d) :=
  Real.exp (∑ v ∈ K, (1/b - 1/P v)*heat v y)

theorem weight_same {x y : Sheet d} (h : Set.EqOn x y ↑(neighbors K)) :
    weight P b K x = weight P b K y := by
  unfold weight
  congr 1
  exact sum_congr rfl fun _ k => by rw [heat_same h k]

end PureHeat.Bulk
