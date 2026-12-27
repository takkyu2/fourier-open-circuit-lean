module

public import Heat.MixedCylinder
public import Heat.RateCoverage

/-! A one-factor divided difference in terms of the next higher diagonal. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

theorem extra (p : j ∉ J) (q : j ∉ L) (s t : ℝ) :
    mix (insert j J) L s t = fun z => mix J L s t z * wave s (z j) := by
  ext z
  unfold mix
  rw [cyl_insert p,ite_eq_right q]

theorem Complete.increment (m : Complete T F) (a : i ∈ J) (b : i ∉ L)
    (u : j ∉ J) (d : L ⊆ J) (p : 0 ≤ s) (q : 0 ≤ t) :
    t * read T F (mix J (insert i L) s t) - s * read T F (mix J L s t) =
      (t-s) * read T F (mix (insert j J) (insert i L) s t) := by
  have v : i ≠ j := fun e => u (e ▸ a)
  have k : j ∉ insert i L := by simp [v.symm,show j ∉ L from fun e => u (d e)]
  have y : Avoid i j (mix (J.erase i) L s t) :=
    cyl_avoid (notMem_erase _ _) (fun e => u (mem_erase.mp e).2) _
  have l := m.rates i j v _ (mix_ray _ _ p q) y
  rw [extra u k,mix_new a,mix_old a b]
  have h := l s s p p
  rw [sub_self,zero_mul,sub_eq_zero] at h
  rw [h]
  exact l t s q p

theorem Complete.increment_scaled (m : Complete T F) (a : i ∈ J) (b : i ∉ L)
    (u : j ∉ J) (d : L ⊆ J) (p : 0 ≤ s) (q : 0 ≤ t) :
    t^(insert i L).card * read T F (mix J (insert i L) s t) -
      s * (t^L.card * read T F (mix J L s t)) =
      (t-s) * (t^L.card * read T F (mix (insert j J) (insert i L) s t)) := by
  rw [card_insert_of_notMem b,pow_succ]
  linear_combination t^L.card * m.increment a b u d p q

end PureHeat.Ergodic
