module

public import Heat.Observables

/-! The symmetric two-port averaging operator and its matching involution. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs Classical
variable {X E : Type*} {w : Wiring X E} {S : Set E} {e : E}
  {i j : Port X} {c f g : Coeff X}

def busy (w : Wiring X E) (S : Set E) (i : Port X) := ∃ e ∈ S, i ∈ dual w e
def mate (w : Wiring X E) (S : Set E) (i : Port X) :=
  if h : busy w S i then node w h.choose (!i.1) else i

def shade (w : Wiring X E) (S : Set E) (u : E → ℝ) (i : Port X) :=
  if h : busy w S i then u h.choose else 0

theorem busy_iff : busy w S i ↔ ¬idle w S i := by
  unfold busy idle
  push Not
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => (dual_node h).imp fun _ he => he.symm,
    by rintro ⟨p,rfl⟩; exact node_dual ..⟩

theorem mate_off (h : idle w S i) : mate w S i = i := by
  unfold mate;split
  · rename_i k;exact (busy_iff.mp k h).elim
  · rfl

theorem shade_off (h : idle w S i) (u : E → ℝ) : shade w S u i = 0 := by
  unfold shade;split
  · rename_i k;exact (busy_iff.mp k h).elim
  · rfl

theorem mate_on (hm : w.Matching S) (he : e ∈ S) (p : Bool) :
    mate w S (node w e p) = node w e (!p) := by
  have h : busy w S (node w e p) := ⟨e,he,node_dual ..⟩
  rw [mate,dite_eq_left h,node_unique hm h.choose_spec.1 he h.choose_spec.2 (node_dual w e p)]
  cases p <;> rfl

theorem shade_on (hm : w.Matching S) (he : e ∈ S) (u : E → ℝ) (p : Bool) :
    shade w S u (node w e p) = u e := by
  have h : busy w S (node w e p) := ⟨e,he,node_dual ..⟩
  rw [shade,dite_eq_left h,node_unique hm h.choose_spec.1 he h.choose_spec.2 (node_dual w e p)]

theorem port_cases (w : Wiring X E) (S : Set E) (i : Port X) :
    idle w S i ∨ ∃ e ∈ S, ∃ p, i = node w e p := by
  by_cases h : idle w S i
  · exact Or.inl h
  obtain ⟨e,k,t⟩ := busy_iff.mpr h
  exact .inr ⟨e,k,dual_node t⟩

theorem mate_inv (hm : w.Matching S) : Function.Involutive (mate w S) := by
  intro i
  rcases port_cases w S i with h|⟨e,k,p,rfl⟩
  · rw [mate_off h,mate_off h]
  · rw [mate_on hm k,mate_on hm k,Bool.not_not]

theorem same_shade (hm : w.Matching S) (u : E → ℝ) (i : Port X) :
    shade w S u (mate w S i) = shade w S u i := by
  rcases port_cases w S i with h|⟨e,k,p,rfl⟩
  · rw [mate_off h]
  · rw [mate_on hm k,shade_on hm k,shade_on hm k]

def wash (w : Wiring X E) (S : Set E) (c : Coeff X) (i : Port X) :=
  (1/2:ℝ)*(c i+c (mate w S i))

theorem wash_on (hm : w.Matching S) (he : e ∈ S) (c : Coeff X) (p : Bool) :
    wash w S c (node w e p) = average w e c := by
  rw [wash,mate_on hm he,Stats.average]
  cases p
  · rfl
  · exact congrArg _ (add_comm _ _)

theorem wash_off (h : idle w S i) (c : Coeff X) : wash w S c i = c i := by
  rw [wash,mate_off h];ring

theorem wash_unique (hm : w.Matching S)
    (a : ∀ e ∈ S, ∀ p, g (node w e p) = average w e f)
    (b : ∀ i, idle w S i → g i = f i) : g = wash w S f := by
  ext i
  rcases port_cases w S i with h|⟨e,k,p,rfl⟩
  · rw [wash_off h,b i h]
  · rw [wash_on hm k,a e k]


def partialAvg (w : Wiring X E) (S : Set E) (r c : Coeff X) (i : Port X) :=
  (1-r i)*c i + r i*wash w S c i

theorem partial_estimate {K : ℝ} {r : Coeff X} (h : r i ∈ Set.Icc (0:ℝ) 1)
    (b : |c (mate w S i)-c i| ≤ K) : |partialAvg w S r c i - c i| ≤ K := by
  rw [partialAvg,wash,show (1-r i)*c i + r i*(1/2*(c i+c (mate w S i)))-c i =
    (r i/2)*(c (mate w S i)-c i) by ring,abs_mul,abs_of_nonneg (div_nonneg h.1 (by norm_num))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [h.2])).trans b

variable [Fintype X]

def pairing (c f : Coeff X) := ∑ i, c i * f i

theorem pair_flip (c f : Coeff X) : pairing c f = pairing f c :=
  sum_congr rfl fun _ _ => mul_comm ..

theorem mate_self (hm : w.Matching S) (c f : Coeff X) :
    ∑ i, c i * f (mate w S i) = ∑ i, c (mate w S i)*f i := by
  let e := (mate_inv hm).toPerm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change _ = c (mate w S (mate w S i)) * f (mate w S i)
  rw [mate_inv hm i]

theorem wash_self (hm : w.Matching S) (c f : Coeff X) :
    pairing c (wash w S f) = pairing (wash w S c) f := by
  unfold pairing wash
  have u (x y z : ℝ) : x * (1/2 * (y+z)) = 1/2*(x*y+x*z) := by ring
  have v (x y z : ℝ) : 1/2*(x+y)*z = 1/2*(x*z+y*z) := by ring
  simp only [u,v,← mul_sum,sum_add_distrib,mate_self hm]

theorem partial_self (hm : w.Matching S) {r : Coeff X}
    (hr : ∀ i, r (mate w S i) = r i) (c f : Coeff X) :
    pairing c (partialAvg w S r f) = pairing (partialAvg w S r c) f := by
  have a := wash_self hm (fun i => r i*c i) f
  have b (i) : wash w S (fun i => r i*c i) i = r i*wash w S c i := by
    rw [wash,wash,hr];ring
  simp only [pairing,b] at a
  unfold pairing partialAvg
  simp only [mul_add,add_mul,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · convert a using 1
    exact sum_congr rfl fun _ _ => by ring

end PureHeat.Response
