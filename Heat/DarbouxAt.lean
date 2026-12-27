module

public import Heat.AffineChange

/-! A smooth symplectic derivative through arbitrary simultaneous scatterings. -/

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

def DarbouxAt (f : Frame l → Frame l) (x : Frame l) :=
  ∃ h : Wire l → ℝ, (∀ e, 0 < h e) ∧ ∀ᶠ y in 𝓝 x, f y = f x + mat h (y-x)

variable {A : Frame l → Frame l}

theorem DarbouxAt.smooth (p : DarbouxAt A x) : ContDiffAt ℝ ⊤ A x := by
  obtain ⟨h,_,w⟩ := p
  refine ContDiffAt.congr_of_eventuallyEq ?_ w
  fun_prop

theorem DarbouxAt.symplectic (p : DarbouxAt A x) (y z : Frame l) :
    form (fderiv ℝ A x y) (fderiv ℝ A x z) = form y z := by
  obtain ⟨h,p,w⟩ := p
  have e : HasFDerivAt A (mat h) x := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ w
    simp only [map_sub]
    exact ((mat h).hasFDerivAt.sub_const _).const_add _
  rw [e.fderiv]
  exact preserves p y z

theorem from_update (m : (wiring (geometry l)).Matching S) (k : linearNear S F x.2.1)
    (g : ∀ᶠ y in 𝓝 x, A y = replaceGas y ((wiring (geometry l)).update S F y.2.1)) :
    DarbouxAt A x := by
  obtain ⟨h,p,q⟩ := affine_gas k m
  have c : Continuous (fun y : Frame l => y.2.1) := continuous_snd.fst
  refine ⟨h,p,?_⟩
  filter_upwards [c.continuousAt.eventually q,g] with y a b
  rw [b,g.self_of_nhds,a]
  change _ = _ + frameMap h (y-x)
  simp [frameMap,replaceGas]

theorem forward_change (hd : dimensions d) (p : short (geometry l) x.1.1)
    (a : clear x.1.1 t) (b : clear x.1.1 u) (h : t ≤ u) (k : u ≤ t+step)
    (g : ∀ e ∈ active (phase d x.1.1) t u, regular (loadGate e x.2.1)) :
    DarbouxAt (go t u) x := by
  apply from_update ((p.spacing hd).active_matching k)
    (F:=scatter) (fun e he => direct (g e he))
  have c : Continuous (fun y : Frame l => y.1.1) := continuous_fst.fst
  filter_upwards [c.continuousAt.eventually (same_schedule a b),
    c.continuousAt.eventually ((short_open _).mem_nhds p)] with y j m
  have z : short (geometry l) y.1.1 := m
  rw [go,Lattice.mesh,(z.spacing hd).run h k,j]

theorem reverse_change (hd : dimensions d) (p : short (geometry l) x.1.1)
    (a : clear x.1.1 t) (b : clear x.1.1 u) (h : t ≤ u) (k : u ≤ t+step)
    (g : ∀ e ∈ active (phase d x.1.1) t u, regular (Gate.flip (loadGate e x.2.1))) :
    DarbouxAt (go u t) x := by
  apply from_update ((p.spacing hd).active_matching k)
    (F:=backward) (fun e he => inverse (g e he))
  have c : Continuous (fun y : Frame l => y.1.1) := continuous_fst.fst
  filter_upwards [c.continuousAt.eventually (same_schedule a b),
    c.continuousAt.eventually ((short_open _).mem_nhds p)] with y j m
  have z : short (geometry l) y.1.1 := m
  rw [go,Lattice.mesh,Charges.past (z.spacing hd) h k,j]


theorem overlap (hd : dimensions d) (h : w ∈ Set.Ioo eps (2*eps))
    (k : v ∈ Set.Ioo eps (2*eps)) (p : x ∈ domain w l)
    (q : go (-w) (-v) x ∈ domain v l) :
    DarbouxAt (go (-w) (-v)) x := by
  have a := eps_pos.trans h.1
  have b := eps_pos.trans k.1
  have r : clear x.1.1 (-v) := q.2.1
  rcases le_total v w with m|m
  · apply forward_change hd p.1.short p.2.1 r (by linarith) (by linarith [width_step h])
    exact fun e g => p.2.2.2 _ (window_monotone le_rfl (by linarith) g)
  have f : -v ≤ -w := by linarith
  have u : -w ≤ -v+step := by linarith [width_step k]
  apply reverse_change hd p.1.short r p.2.1 f u
  rintro e ⟨n,h₁,h₂⟩
  let y := go (-w) (-v) x
  have m : regular (loadGate e y.2.1) := q.2.2.2 e ⟨n,h₁,h₂.trans (by linarith)⟩
  have z : loadGate e (go (-v) (-w) y).2.1 = scatter (loadGate e y.2.1) :=
    gate_after (x:=y) (m:=n) hd p.1.short f ⟨h₁,h₂⟩ u
  have i : go (-v) (-w) y = x := (go_then hd p.1.short _ _ _).trans (go_self hd p.1.short _)
  rw [i] at z
  rw [z]
  exact branch m

theorem H_go (hd : dimensions d) (p : short (geometry l) x.1.1) (t u : ℝ) :
    H (go t u x) = H x := conservation (p.spacing hd) t u _

theorem identity_go (hd : dimensions d) (x : Frame l) (p : short (geometry l) x.1.1)
    (t u : ℝ) : go u t (go t u x) = x :=
  (go_then hd p _ _ _).trans (go_self hd p _)

end PureHeat.Mechanics
