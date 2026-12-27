module

public import Heat.RimChain

/-! Exact boundary costs independent of the number of replicas. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real PureHeat.Lattice Classical
variable {d : ℕ} {k l : Size d}

def countAt (l : Size d) (j : Fin d) (u : ZMod (l.L j)) : ℝ :=
  if u = 0 ∨ u+1 = 0 then 1 else 0

theorem countAt_total (l : Size d) (j : Fin d) : ∑ u, countAt l j u = 2 := by
  have h := l.large j
  have a : Fact (1 < l.L j) := ⟨by omega⟩
  have e (u : ZMod (l.L j)) : countAt l j u =
      (if u = 0 then (1:ℝ) else 0) + (if u = -1 then 1 else 0) := by
    by_cases k : u = 0
    · subst u;norm_num [countAt]
    · simp [countAt,k,eq_neg_iff_add_eq_zero]
  norm_num [e,sum_add_distrib]

theorem rim_volume (k l : Size d) (j : Fin d) :
    (l.L j:ℝ)*((rim k l j).card:ℝ) = (Fintype.card (Blocks k l):ℝ)*2 := by
  have u (a : ZMod (l.L j)) :
      ∑ x : Blocks k l, countAt l j (x.2 j+a) = ((rim k l j).card:ℝ) := by
    let e := Equiv.addRight ((0,Pi.single j a) : Blocks k l)
    have t := Equiv.sum_comp e (fun x : Blocks k l => countAt l j (x.2 j))
    simp only [e,Equiv.coe_addRight,Prod.snd_add,Pi.add_apply,Pi.single_eq_same] at t
    rw [t]
    simp [countAt,rim]
  have e := sum_congr (show (univ : Finset (ZMod (l.L j))) = univ from rfl) (fun a _ => u a)
  rw [sum_comm,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at e
  rw [← e]
  have w (x : Blocks k l) : ∑ a, countAt l j (x.2 j+a) = 2 :=
    (Equiv.sum_comp (Equiv.addLeft (x.2 j)) (countAt l j)).trans (countAt_total l j)
  simp [w]

def boundary (l : Size d) := ∑ j, 2/(l.L j:ℝ)
def overhead (l : Size d) := ∑ j, 2*logCost (l.L j)/(l.L j:ℝ)

theorem rim_card (k l : Size d) (j : Fin d) :
    ((rim k l j).card:ℝ) = (Fintype.card (Blocks k l):ℝ)*(2/l.L j) := by
  rw [← mul_div_assoc,eq_div_iff (by exact_mod_cast (NeZero.ne (l.L j))),mul_comm]
  exact rim_volume k l j

theorem rim_count (k l : Size d) :
    count (rim k l) = Fintype.card (Blocks k l) * boundary l := by
  simp only [count,boundary,mul_sum,rim_card]

theorem rim_cost (k l : Size d) :
    price (rim k l) l.L = Fintype.card (Blocks k l) * overhead l := by
  simp only [price,overhead,mul_sum,rim_card]
  exact sum_congr rfl fun j _ => by ring

end PureHeat.PL
