module

public import Heat.Sections

/-! A second countable Hausdorff smooth manifold with periodic angles and symplectic transition maps. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k m : Turns l} {b : Origin l}

variable {α β : Index l} {p q : State l}

theorem overlap_open (hd : dimensions d) (α β : Index l) :
    IsOpen ((chart hd α).symm.trans (chart hd β)).source := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  have p : x ∈ model α ∧ read β (build α x) ∈ model β := h
  have g := (transition hd p.1 p.2).smooth.continuousAt
  exact inter_mem ((model_open _).mem_nhds p.1) (g ((model_open _).mem_nhds p.2))

def book (hd : dimensions d) (l : Size d) : ChartedSpaceCore (Frame l) (State l) where
  atlas := Set.range (chart hd)
  chartAt p := chart hd (joint_model hd p p).choose
  mem_chart_source p := (joint_model hd p p).choose_spec.1
  chart_mem_atlas p := Set.mem_range_self _
  open_source := by
    rintro _ _ ⟨α,rfl⟩ ⟨β,rfl⟩
    exact overlap_open hd α β
  continuousOn_toFun := by
    rintro _ _ ⟨α,rfl⟩ ⟨β,rfl⟩ x hx
    exact (transition (α:=α) (β:=β) hd hx.1 hx.2).smooth.continuousAt.continuousWithinAt

open TopologicalSpace
open scoped Manifold

theorem darboux (hd : dimensions d) (l : Size d) :
    letI := (book hd l).toTopologicalSpace
    letI := (book hd l).toChartedSpace
    T2Space (State l) ∧ SecondCountableTopology (State l) ∧
      IsManifold 𝓘(ℝ,Frame l) ⊤ (State l) := by
  let := (book hd l).toTopologicalSpace
  let := (book hd l).toChartedSpace
  let C (a : Index l) := (book hd l).openPartialHomeomorph (chart hd a) (Set.mem_range_self _)
  refine ⟨t2Space_iff_disjoint_nhds.mpr ?_,?_,?_⟩
  · intro p q h
    obtain ⟨a,i,j⟩ := joint_model hd p q
    rw [disjoint_iff]
    rcases eq_or_neBot (𝓝 p ⊓ 𝓝 q) with b|b
    · exact b
    have f : Tendsto (C a) (𝓝 p ⊓ 𝓝 q) (𝓝 (C a p)) :=
      ((C a).continuousAt i).tendsto.mono_left inf_le_left
    have g : Tendsto (C a) (𝓝 p ⊓ 𝓝 q) (𝓝 (C a q)) :=
      ((C a).continuousAt j).tendsto.mono_left inf_le_right
    exact (h ((C a).injOn i j (tendsto_nhds_unique f g))).elim
  · let U : Index l → Set (State l) := fun a => (C a).source
    have sc (a) : SecondCountableTopology (U a) := (C a).secondCountableTopology_source
    apply secondCountableTopology_of_countable_cover (U:=U) (fun a => (C a).open_source)
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨a,i,_⟩ := joint_model hd p p
    exact Set.mem_iUnion.mpr ⟨a,i⟩
  apply isManifold_of_contDiffOn
  intro e f he hf x p
  obtain ⟨e',j⟩ := Set.mem_iUnion.mp he
  obtain ⟨h,h'⟩ := Set.mem_iUnion.mp j
  obtain ⟨a,rfl⟩ : ∃ a, chart hd a = e' := h
  rw [Set.mem_singleton_iff] at h'
  subst e
  obtain ⟨f',j⟩ := Set.mem_iUnion.mp hf
  obtain ⟨h,h'⟩ := Set.mem_iUnion.mp j
  obtain ⟨b,rfl⟩ : ∃ b, chart hd b = f' := h
  rw [Set.mem_singleton_iff] at h'
  subst f
  exact (transition (x:=x) (α:=a) (β:=b) hd p.1.1 p.1.2).smooth.contDiffWithinAt

end PureHeat.Mechanics
