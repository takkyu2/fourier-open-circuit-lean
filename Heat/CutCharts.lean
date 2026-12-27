module

public import Heat.GateDomain
public import Heat.Widths
public import Heat.Contraction

/-! Incoming Darboux charts cut before all relevant pulse centers. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Gate
variable {F : Gate.State → Gate.State} {q : Gate.State}

theorem fit.short (p : fit x) : Lattice.short (geometry l) x.1.1 := p.1.1

theorem fit_open (l : Size d) : IsOpen {x : Frame l | fit x} :=
  (clearBox_open l).inter ((legal_open l).preimage continuous_snd.fst)

theorem go_then (hd : dimensions d) (p : short (geometry l) x.1.1) (t u v : ℝ) :
    go u v (go t u x) = go t v x := by
  simp only [go,replaceGas,Lattice.mesh,(p.spacing hd).via]

theorem go_self (hd : dimensions d) (p : short (geometry l) x.1.1) (t : ℝ) :
    go t t x = x := by
  simp [go,replaceGas,Lattice.mesh,(p.spacing hd).route_self]

theorem go_fit (hd : dimensions d) (p : fit x) (a : t ≤ u) (b : u ≤ t+step) :
    fit (go t u x) ∧ fit (go u t x) := by
  have hs := p.short.spacing hd
  constructor
  · refine ⟨p.1,?_⟩
    simp only [go,replaceGas,Lattice.mesh,hs.run a b]
    exact p.2.advance (fun _ h => h.forward) (hs.active_matching b)
  refine ⟨p.1,?_⟩
  simp only [go,replaceGas,Lattice.mesh,Charges.past hs a b]
  exact p.2.advance (fun _ h => h.reverse) (hs.active_matching b)

theorem domain_open (w : ℝ) (l : Size d) : IsOpen (domain w l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x p
  obtain ⟨f,h,k,g⟩ := p
  have m : Continuous (fun x : Frame l => x.1.1) := continuous_fst.fst
  have n (e : Wire l) : ∀ᶠ y in 𝓝 x, e ∈ window x.1.1 w → regular (loadGate e y.2.1) := by
    by_cases a : e ∈ window x.1.1 w
    · have o : Continuous (fun y : Frame l => loadGate e y.2.1) :=
        (gate_cont e).comp continuous_snd.fst
      filter_upwards [(regular_open.preimage o).mem_nhds (g e a)] with y q _
      exact q
    exact Eventually.of_forall fun _ u => (a u).elim
  filter_upwards [(fit_open l).mem_nhds f,m.continuousAt.eventually h.near,
    m.continuousAt.eventually k.near,eventually_all.mpr n] with y c r s v
  exact ⟨c,r.1,s.1,fun e a => v e (by unfold window; rwa [← indices_active r.2 s.2])⟩

end PureHeat.Mechanics
