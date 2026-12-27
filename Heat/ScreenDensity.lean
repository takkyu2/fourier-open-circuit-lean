module

public import Heat.ScreenMon

/-! Uniform density of the exponential polynomials on the countable compact cube. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

variable {X : Type} {ε : ℝ}
variable {F G : C(Screen X, ℝ)}

def spanScreen (X : Type) :=
  Submodule.span ℝ {F : C(Screen X, ℝ) | ScreenMon F}

theorem mon_mem (p : ScreenMon F) : F ∈ spanScreen X := Submodule.subset_span p

theorem mono_left (p : ScreenMon F) (q : G ∈ spanScreen X) : F*G ∈ spanScreen X := by
  unfold spanScreen at q
  induction q using Submodule.span_induction with
  | mem _ h => exact mon_mem (p.mult h)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul s _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

theorem mono_both (p : F ∈ spanScreen X) (q : G ∈ spanScreen X) : F*G ∈ spanScreen X := by
  unfold spanScreen at p
  induction p using Submodule.span_induction with
  | mem _ h => exact mono_left h q
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul s _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a

def screenTests (X : Type) : Subalgebra ℝ C(Screen X, ℝ) where
  carrier := spanScreen X
  zero_mem' := Submodule.zero_mem _
  one_mem' := mon_mem (ScreenMon.unit X)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (mon_mem (ScreenMon.unit X))
  add_mem' := fun a b => Submodule.add_mem _ a b
  mul_mem' := mono_both

theorem screens_separate (X : Type) : (screenTests X).SeparatesPoints := by
  intro x y h
  obtain ⟨k,p⟩ : ∃ k, (x k:ℝ) ≠ y k := by
    by_contra! hn
    exact h (funext fun k => Subtype.ext (hn k))
  exact ⟨window k,⟨window k,mon_mem (ScreenMon.coord k),rfl⟩,p⟩

theorem uniform_screens (F : C(Screen X, ℝ)) (h : 0 < ε) :
    ∃ G ∈ spanScreen X, ∀ x, |F x - G x| ≤ ε := by
  obtain ⟨G,p⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _
    (screens_separate X) F F.continuous ε h
  exact ⟨G.1,G.2,fun x => by rw [abs_sub_comm,← Real.norm_eq_abs]; exact (p x).le⟩

end PureHeat.Ergodic
