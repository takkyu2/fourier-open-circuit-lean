module

public import Heat.CutCharts

/-! The countable incoming charts cover the specified regular set, including both closed band endpoints. -/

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

variable {m : ℤ}

theorem gate_before (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : t ≤ u) (f : u < phase d x.1.1 e + m)
    (k : phase d x.1.1 e + m ≤ t+step) :
    loadGate e (go t u x).2.1 = loadGate e x.2.1 := by
  have q := p.spacing hd
  have b := q.input_via t u e m x.2.1
  rw [q.read f (by linarith),q.read (h.trans_lt f) k] at b
  exact b

theorem gate_after (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : t ≤ u) (f : phase d x.1.1 e + m ∈ Set.Ioc t u) (k : u ≤ t+step) :
    loadGate e (go t u x).2.1 = scatter (loadGate e x.2.1) := by
  have q := p.spacing hd
  simp only [loadGate,go,replaceGas,Lattice.mesh,q.run h k]
  exact (q.active_matching k).get_update x.2.1 scatter ⟨m,f⟩

theorem sound_go (hd : dimensions d) (h : w ∈ Set.Ioo eps (2*eps))
    (p : x ∈ domain w l) : sound (go (-w) 0 x) := by
  have k := width_step h
  have q := eps_pos.trans h.1
  refine ⟨(go_fit hd p.1 (by linarith) (by linarith)).1,?_⟩
  intro e m
  simp only [neg_div]
  change let a := 0 - (phase d x.1.1 e + m)
         (-eps ≤ a ∧ a < 0 → regular (loadGate e (go (-w) 0 x).2.1)) ∧
         (0 ≤ a ∧ a ≤ eps → regular (flip (loadGate e (go (-w) 0 x).2.1)))
  dsimp only
  have a := h.1
  constructor
  · rintro ⟨b,c⟩
    have z : 0 < phase d x.1.1 e + m := by linarith
    rw [gate_before hd p.1.short (by linarith) z (by linarith)]
    exact p.2.2.2 e ⟨m,by linarith,by linarith⟩
  rintro ⟨b,c⟩
  have z : phase d x.1.1 e + m ∈ Set.Ioc (-w) 0 := ⟨by linarith,by linarith⟩
  rw [gate_after hd p.1.short (by linarith) z (by linarith)]
  exact branch (p.2.2.2 e ⟨m,z.1,z.2.trans q.le⟩)


theorem return_chart (hd : dimensions d) (h : w ∈ Set.Ioo eps (2*eps))
    (p : sound x) (g : narrow x.1.1 w) : go 0 (-w) x ∈ domain w l := by
  have k := width_step h
  have q := eps_pos.trans h.1
  obtain ⟨g₁,g₂⟩ := g.clear_both h.1
  refine ⟨(go_fit hd p.1 (by linarith) (by linarith)).2,g₁,g₂,?_⟩
  change ∀ e ∈ window x.1.1 w, regular (loadGate e (go 0 (-w) x).2.1)
  rintro e ⟨m,b,c⟩
  have a := abs_le.mp (g e m (abs_le.mpr ⟨b.le,c⟩))
  have v := p.2 e m
  simp only [neg_div,show (1/32:ℝ) = eps from rfl] at v
  have inv : go (-w) 0 (go 0 (-w) x) = x :=
    (go_then hd p.1.short _ _ _).trans (go_self hd p.1.short _)
  rcases le_or_gt (phase d x.1.1 e + (m:ℝ)) 0 with j|j
  · have z : loadGate e (go (-w) 0 (go 0 (-w) x)).2.1 =
        scatter (loadGate e (go 0 (-w) x).2.1) :=
      gate_after (x:=go 0 (-w) x) hd p.1.short (m:=m) (by linarith) ⟨b,j⟩ (by linarith)
    rw [inv] at z
    have r : regular (flip (loadGate e x.2.1)) := v.2 ⟨by linarith,by linarith⟩
    have d := branch r
    change regular (backward (loadGate e x.2.1)) at d
    rwa [z,undo] at d
  have z : loadGate e (go (-w) 0 (go 0 (-w) x)).2.1 =
      loadGate e (go 0 (-w) x).2.1 :=
    gate_before (x:=go 0 (-w) x) hd p.1.short (m:=m) (by linarith) j (c.trans k)
  rw [inv] at z
  rw [← z]
  exact v.1 ⟨by linarith,by linarith⟩

theorem chart_cover (hd : dimensions d) (p : sound x) :
    ∀ᶠ n in atTop, go 0 (-(width n)) x ∈ domain (width n) l :=
  (clear_soon x.1.1).mono fun n h => return_chart hd (width_range n) p h

end PureHeat.Mechanics
