module

public import Heat.DiagonalStep

/-! Annihilation of the total-energy rays implies annihilation of every smaller diagonal. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

variable [Fintype X]

theorem flat_sum (x : Config X E) : (∑ i, flat x i) = energy x := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,energy,sum_add_distrib,add_comm]
  rfl

theorem common_energy (s : ℝ) (x : Config X E) :
    common univ s (flat x) = wave s (energy x) := by rw [common,cyl_const,flat_sum]

def Vanishes (T : ℝ) (F : Config X E → ℝ) :=
  ∀ s, 0 ≤ s → (∫ x, F x * wave s (energy x) ∂eqLaw X E T) = 0

theorem Vanishes.mean (g : Vanishes T F) : (∫ x, F x ∂eqLaw X E T) = 0 := by
  simpa [wave] using g 0 le_rfl

theorem Complete.diagonal [Countable E] (m : Complete T F) (g : Vanishes T F)
    (J : Finset (Port X)) (s : ℝ) (h : 0 ≤ s) : read T F (common J s) = 0 := by
  rcases h.eq_or_lt with rfl|h
  · simpa [read,common,cyl,wave] using g.mean
  by_cases e : J = ∅
  · simpa [read,e,common,cyl] using g.mean
  suffices ∀ U D : Finset (Port X), (∀ k, k ∈ D ∨ k ∈ U) → D.Nonempty →
      ∀ t, 0 < t → read T F (common D t) = 0 from
    this univ J (fun k => Or.inr (mem_univ _)) (nonempty_iff_ne_empty.mpr e) s h
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro D k _ t p
    have a : D = univ := eq_univ_of_forall fun i => (k i).resolve_right (notMem_empty i)
    rw [a,read]
    simp only [common_energy]
    exact g t p.le
  | @insert j U _ ih =>
    intro D k n
    by_cases w : j ∈ D
    · exact ih D (fun i => by
        rcases k i with b|b
        · exact Or.inl b
        rcases mem_insert.mp b with rfl|b
        · exact Or.inl w
        exact Or.inr b) n
    refine m.descend n w (ih _ ?_ (insert_nonempty ..))
    intro i
    simpa only [mem_insert,or_left_comm,or_assoc] using (k i)

end PureHeat.Ergodic
