module

public import Heat.Coordinates

/-! Compact space of height differences and a separating algebra. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice
variable {d : ℕ}

def spanOf (v : Sites d) := (Probe.coordinate v).choose.bound
def compactSet (d : ℕ) := {x : Sites d → ℝ | ∀ v, x v ∈ Set.Icc (-(spanOf v)) (spanOf v)}
abbrev Relative (d : ℕ) := ↥(compactSet d)

instance (d : ℕ) : CompactSpace (Relative d) :=
  isCompact_iff_compactSpace.mp (isCompact_pi_infinite (fun _ => isCompact_Icc))

def relative (x : Sites d → ℝ) (hx : short (axes d) x) : Relative d :=
  ⟨centered x,fun v => by
    have p := (Probe.coordinate v).choose_spec x hx 0
    rw [zero_add] at p
    exact abs_le.mp (show |x v-x 0| ≤ spanOf v by
      rw [← p]
      exact (Probe.coordinate v).choose.small ..)⟩

def represents (F : C(Relative d, ℝ)) : Prop :=
  ∃ f : Probe d, ∀ x (hx : short (axes d) x), F (relative x hx) = f.read (axes d) 0 x

def probes (d : ℕ) : Subalgebra ℝ C(Relative d, ℝ) where
  carrier := {F | represents F}
  zero_mem' := ⟨Probe.scalar d 0,fun _ _ => rfl⟩
  one_mem' := ⟨Probe.scalar d 1,fun _ _ => rfl⟩
  algebraMap_mem' c := ⟨Probe.scalar d c,fun _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨f,h⟩ ⟨g,k⟩
    exact ⟨f.plus g,fun x hx => congrArg₂ (· + ·) (h x hx) (k x hx)⟩
  mul_mem' := by
    rintro F G ⟨f,h⟩ ⟨g,k⟩
    exact ⟨f.times g,fun x hx => congrArg₂ (· * ·) (h x hx) (k x hx)⟩

theorem separates (d : ℕ) : (probes d).SeparatesPoints := by
  intro x y h
  obtain ⟨v,p⟩ : ∃ v, x.1 v ≠ y.1 v := by
    by_contra! hn
    exact h (Subtype.ext (funext hn))
  let F : C(Relative d, ℝ) := ⟨fun z => z.1 v,(continuous_apply v).comp continuous_subtype_val⟩
  refine ⟨F,⟨F,?_,rfl⟩,p⟩
  refine ⟨(Probe.coordinate v).choose,fun z hz => ?_⟩
  simpa [F,relative,centered] using ((Probe.coordinate v).choose_spec z hz 0).symm

end PureHeat.PL
