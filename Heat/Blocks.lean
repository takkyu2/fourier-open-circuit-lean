module

public import Heat.Replace
public import Heat.Split

/-! Port blocks of size at most two and the actual convex band energies. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

inductive Block (w : Wiring X E) (S : Set E) : Finset (Port X) → Prop where
  | one {i : Port X} (h : idle w S i) : Block w S {i}
  | two {e : E} (h : e ∈ S) : Block w S (dual w e)

theorem blocks (w : Wiring X E) (S : Set E) (i : Port X) : ∃ L, Block w S L ∧ i ∈ L := by
  by_cases h : idle w S i
  · exact ⟨_,.one h,mem_singleton_self _⟩
  unfold idle at h;push Not at h
  obtain ⟨e,g,p,rfl⟩ := h
  exact ⟨_,.two g,node_dual w e p⟩

theorem Block.small (h : Block w S L) : L.card ≤ 2 := by
  cases h with
  | one => simp
  | @two e he => simp [dual,ab]

theorem Block.unique (h : Block w S L) (hm : w.Matching S) (g : Block w S N)
    (a : i ∈ L) (b : i ∈ N) : L = N := by
  cases h with
  | one p =>
    rw [mem_singleton] at a; subst i
    cases g with
    | one => rw [mem_singleton] at b;rw [b]
    | two he => exact (idle_not p he b).elim
  | two he =>
    cases g with
    | one p => rw [mem_singleton] at b;subst i;exact (idle_not p he a).elim
    | two hf => rw [node_unique hm he hf a b]

theorem Block.copies (h : Block w S L) (hm : w.Matching S) (hu : 0 < U) :
    ∃ J, Copies w S L J ∧ MeasurePreserving J
      ((eqLaw X E U).prod (eqLaw X E U)) (eqLaw X E U) := by
  cases h with
  | one hi => exact ⟨_,copy_single hm hi,single_mp hu _⟩
  | two he => exact ⟨_,copy_pair hm he,pair_mp hu _ _⟩

structure Blend (w : Wiring X E) (S : Set E) (F : Port X → Config X E → ℝ) : Prop where
  matchS : w.Matching S
  shape : ∀ i, ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ z, F i z =
    (1-r)*value i z + r*value i (post w S z)
  total : ∀ e ∈ S, ∀ z, F (A w e) z + F (B w e) z = value (A w e) z + value (B w e) z

theorem Blend.meas (h : Blend w S F) (i : Port X) : Measurable (F i) := by
  obtain ⟨r,_,e⟩ := h.shape i
  rw [funext e]
  fun_prop

theorem value_positive {z : Config X E} (hz : safe z) (i : Port X) : 0 < value i z :=
  by
    rcases i with ⟨b,i⟩
    cases b
    · exact (hz.1 i i).1
    · exact (hz.1 i i).2.1

theorem Blend.positive (h : Blend w S F) {z : Config X E} (hz : safe z) (i : Port X) :
    0 < F i z := by
  obtain ⟨r,hr,e⟩ := h.shape i
  have z₁ := value_positive hz i
  have z₂ : 0 < value i (post w S z) := value_positive (hz.forward h.matchS) i
  rw [e]
  rcases hr.2.eq_or_lt with rfl|p
  · simpa
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) z₁) (mul_nonneg hr.1 z₂.le)

theorem Blend.lone (h : Blend w S F) (hi : idle w S i) (z : Config X E) :
    F i z = value i z ∧ value i (post w S z) = value i z := by
  obtain ⟨r,_,e⟩ := h.shape i
  rw [e,post,idle_value hi];constructor <;> ring

theorem post_total (hm : w.Matching S) (he : e ∈ S) (z : Config X E) :
    value (A w e) (post w S z) + value (B w e) (post w S z) = value (A w e) z + value (B w e) z := by
  change (w.get (post w S z) e).1.1 + (w.get (post w S z) e).1.2 = _
  rw [post,hm.get_update _ _ he];exact Gate.total _

end PureHeat.Gibbs
