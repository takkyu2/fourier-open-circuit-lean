module

public import Heat.HeatRead

/-! A deterministic estimate after setting arbitrary outside momenta to zero. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

open Charges (Sector actualLaw Actual)


variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

open Stats
variable {f h : Notice d}

section
variable {X E : Type} {w : Wiring X E} {s : Set E} {σ : Config X E}

def plus (σ : Config X E) := (∀ i, 0 ≤ σ.1.1 i) ∧ ∀ i, 0 ≤ σ.1.2 i

def keepsPlus (F : Gate.State → Gate.State) :=
  ∀ z, 0 ≤ z.1.1 → 0 ≤ z.1.2 → 0 ≤ (F z).1.1 ∧ 0 ≤ (F z).1.2

theorem keeps_scatter : keepsPlus scatter := by
  intro z a b
  by_cases h : regular z
  · obtain ⟨c,h⟩ := h
    have k : patch c z.1 := h.1
    rw [scatter_tile h]
    exact ⟨k.rev.cells.1.le,k.rev.cells.2.1.le⟩
  rw [scatter,dite_eq_right h]
  exact ⟨a,b⟩

theorem keeps_back : keepsPlus backward := fun z a b => keeps_scatter (flip z) a b

theorem plus.next (p : plus σ) (k : keepsPlus F) (m : w.Matching s) :
    plus (w.update s F σ) := by
  have g (e) (h : e ∈ s) := m.get_update σ F h
  have b e := k (w.get σ e) (p.1 _) (p.2 _)
  constructor
  · intro i
    by_cases a : Wiring.onPort w.src s i
    · obtain ⟨e,h,rfl⟩ := a
      specialize b e
      rw [← g e h] at b
      exact b.1
    rw [Wiring.off_src σ F a]
    exact p.1 _
  intro i
  by_cases a : Wiring.onPort w.dst s i
  · obtain ⟨e,h,rfl⟩ := a
    specialize b e
    rw [← g e h] at b
    exact b.2
  rw [Wiring.off_dst σ F a]
  exact p.2 _

theorem plus.port (p : plus σ) (b : Bool) (i : X) : 0 ≤ Circuit.port b i σ := by
  cases b
  · exact p.1 _
  · exact p.2 _

end

variable {ξ : Gas l}

theorem plus.at_zero (hd : dimensions d) (p : plus ξ) (a : Lift l) (i : SitesOf l) :
    0 ≤ Lattice.energy (geometry l) i 0 (a,ξ) := by
  have m := a.2.spacing hd
  have s : 0 ≤ 0-eps+step := by unfold step eps;norm_num
  have t : 0+eps ≤ 0+step := by unfold step eps;norm_num
  have f : plus (front (geometry l) a.1 0 ξ) := by
    unfold front Lattice.mesh
    rw [Charges.past m (by linarith [eps_pos]) s]
    exact p.next keeps_back (m.active_matching s)
  have k : plus (back (geometry l) a.1 0 ξ) := by
    unfold back Lattice.mesh
    rw [m.run (by linarith [eps_pos]) t]
    exact p.next keeps_scatter (m.active_matching t)
  have r (b : Bool) : 0 ≤ component (geometry l) a.1 b i 0 ξ := by
    obtain ⟨⟨a,b'⟩,q,_⟩ := wave_formula hd a.2 0 b i ξ
    rw [q]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr b') (f.port b _)) (mul_nonneg a (k.port b _))
  unfold Lattice.energy Lattice.mesh
  rw [m.route_self]
  exact add_nonneg (r false) (r true)

end PureHeat.Spatial
