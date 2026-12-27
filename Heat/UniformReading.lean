module

public import Heat.SeparateSensors

/-! Stone–Weierstrass approximation by finite linear combinations with the same window. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {F G : C(Reading J, ℝ)}

def monSpan (J : Finset (Sites d)) :=
  Submodule.span ℝ {F : C(Reading J, ℝ) | Monomial F}

theorem mon_mem (p : Monomial F) : F ∈ monSpan J := Submodule.subset_span p

theorem mono_left (p : Monomial F) (q : G ∈ monSpan J) : F*G ∈ monSpan J := by
  unfold monSpan at q
  induction q using Submodule.span_induction with
  | mem _ h => exact mon_mem (p.mult h)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul s _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

theorem mono_both (p : F ∈ monSpan J) (q : G ∈ monSpan J) : F*G ∈ monSpan J := by
  unfold monSpan at p
  induction p using Submodule.span_induction with
  | mem _ h => exact mono_left h q
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul s _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a

def polyTests (J : Finset (Sites d)) : Subalgebra ℝ C(Reading J, ℝ) where
  carrier := monSpan J
  zero_mem' := Submodule.zero_mem _
  one_mem' := mon_mem (mono_unit J)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (mon_mem (mono_unit J))
  add_mem' := fun a b => Submodule.add_mem _ a b
  mul_mem' := mono_both

theorem readings_separate (J : Finset (Sites d)) : (polyTests J).SeparatesPoints := by
  intro x y h
  obtain ⟨k,p⟩ : ∃ k, (x k:ℝ) ≠ y k := by
    by_contra! hn
    exact h (funext fun k => Subtype.ext (hn k))
  exact ⟨sensorFn k,⟨sensorFn k,mon_mem (mono_sensor k),rfl⟩,p⟩

theorem uniform_readings (F : C(Reading J, ℝ)) (h : 0 < ε) :
    ∃ G ∈ monSpan J, ∀ x, |F x - G x| ≤ ε := by
  obtain ⟨G,p⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _
    (readings_separate J) F F.continuous ε h
  exact ⟨G.1,G.2,fun x => by rw [abs_sub_comm,← Real.norm_eq_abs]; exact (p x).le⟩

end PureHeat.Charges
