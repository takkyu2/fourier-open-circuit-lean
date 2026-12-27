module

public import Heat.DiagonalBox

/-! Reduce every unequal Laplace test to tests with fewer factors. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

theorem Complete.eliminate (m : Complete T F) (u : ∀ i ∈ J, 0 ≤ r i)
    (a : i ∈ J) (b : j ∈ J) (d : r i ≠ r j)
    (p : read T F (cyl (J.erase i) r) = 0)
    (q : read T F (cyl (J.erase j) r) = 0) : read T F (cyl J r) = 0 := by
  have e : i ≠ j := fun h => d (congrArg r h)
  let D := (J.erase i).erase j
  have k : D ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have x : i ∉ D := fun g => (mem_erase.mp (mem_erase.mp g).2).1 rfl
  have y : j ∉ D := notMem_erase _ _
  have h := m.rates i j e _ (cyl_ray fun _ g => u _ (k g)) (cyl_avoid x y r)
    (r i) (r j) (u _ a) (u _ b)
  have l : insert i D = J.erase j := by
    unfold D
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨e,a⟩)]
  have v : insert j D = J.erase i := insert_erase (mem_erase.mpr ⟨e.symm,b⟩)
  have z : j ∉ insert i D := by simp [e.symm,y]
  have f : insert j (insert i D) = J := by rw [l,insert_erase b]
  have o : cyl J r = fun t => cyl D r t * wave (r i) (t i) * wave (r j) (t j) := by
    rw [← f]
    ext t
    rw [cyl_insert z,cyl_insert x]
  rw [← funext (cyl_insert x r),← funext (cyl_insert y r),l,v,p,q,mul_zero,mul_zero,sub_zero,← o] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr d)

def Null (T : ℝ) (F : Config X E → ℝ) :=
  ∀ J r, (∀ i ∈ J, 0 ≤ r i) → read T F (cyl J r) = 0

theorem Complete.all_rays [Fintype X] [Countable E]
    (m : Complete T F) (g : Vanishes T F) : Null T F := by
  intro J r
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro u
    by_cases c : ∃ s, 0 ≤ s ∧ ∀ i ∈ J, r i = s
    · obtain ⟨s,p,q⟩ := c
      rw [cyl_match q]
      exact m.diagonal g _ _ p
    have n : J.Nonempty := by
      by_contra! h
      exact c ⟨0,le_rfl,by simp [h]⟩
    obtain ⟨i,a⟩ := n
    have v : ¬ ∀ j ∈ J, r j = r i := fun t => c ⟨_,u _ a,t⟩
    push Not at v
    obtain ⟨j,b,d⟩ := v
    exact m.eliminate u a b d.symm
      (ih _ (erase_ssubset a) fun _ p => u _ (mem_erase.mp p).2)
      (ih _ (erase_ssubset b) fun _ p => u _ (mem_erase.mp p).2)

end PureHeat.Ergodic
