module

public import Heat.PortFactor

/-! Uniformly few overlaps per row when a centered factor occupies a fresh port. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v : Letter}

def repeatAt (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d)
    (v : Letter) (ρ : Fin N → Idx d) (z : Env l) (i : Fin N × SitesOf l) :=
  fiber (script R (insert (ρ i.1) J) (Function.update φ (ρ i.1) v) l i.2) z

theorem repeat_row (ht : 0 < T) (w : Minor M R) (ha : a ∈ J)
    (c : Centered T (φ a)) (g : Centered T v) (z : Env l)
    (h : ∀ n, ρ n ∉ J ∧ (ρ n).1 ≠ a.1)
    (r : ∀ i, Function.Injective (placed l i ∘ ρ))
    (m : ∀ n i, Set.InjOn (placed l i) (↑(insert (ρ n) J) : Set (Idx d)))
    (k : Fin N × SitesOf l) :
    ∃ s : Finset (Fin N × SitesOf l), s.card ≤ J.card*(J.card+1) ∧
      ∀ j, j ∉ s → cov (law T l) (repeatAt R J φ v ρ z k) (repeatAt R J φ v ρ z j) = 0 := by
  obtain ⟨s,b,q⟩ := both_meets a J (fun n => (h n).2) r k
  refine ⟨s,b,?_⟩
  intro j hj
  have g₁ : Centered T (Function.update φ (ρ k.1) v a) := by
    rwa [Function.update_of_ne (show a ≠ ρ k.1 from fun e => (h k.1).1 (e ▸ ha))]
  have g₂ : Centered T (Function.update φ (ρ j.1) v (ρ j.1)) := by
    rwa [Function.update_self]

  by_cases u : loc a l k.2 ∈ supportAt (insert (ρ j.1) J) l j.2
  · have e := cross_zero (φ':=Function.update φ (ρ k.1) v) ht w z (m j.1 j.2)
      (mem_insert_self _ _) g₂ (fun p => hj (q j u p))
    exact Eq.trans (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)) e
  · exact cross_zero ht w z (m k.1 k.2) (mem_insert_of_mem ha) g₁ u

theorem repeat_ms (ht : 0 < T) (w : Minor M R) (ha : a ∈ J)
    (c : Centered T (φ a)) (g : Centered T v) (z : Env l)
    (h : ∀ n, ρ n ∉ J ∧ (ρ n).1 ≠ a.1)
    (r : ∀ i, Function.Injective (placed l i ∘ ρ))
    (m : ∀ n i, Set.InjOn (placed l i) (↑(insert (ρ n) J) : Set (Idx d))) :
    ms (law T l) (totalOf (repeatAt R J φ v ρ z)) ≤
      volumeOf l * (N * (((J.card*(J.card+1):ℕ):ℝ) * M^2)) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have p (i) : ∀ᵐ x ∂law T l, |repeatAt R J φ v ρ z i x| ≤ M :=
    (gas_safe ht l).mono fun x hx => w.script_bound _ _ _ (z,x) hx
  refine (row_est (sq_nonneg M)
    (fun i => bounded_lp (w.script_fiber _ _ _ z) (p i)) (fun i => bounded_ms (p i))
    (repeat_row ht w ha c g z h r m)).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,volumeOf]
  ring

end PureHeat.Charges
