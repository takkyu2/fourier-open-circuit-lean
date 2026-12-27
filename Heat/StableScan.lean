module

public import Heat.Scan

/-! Open branches keep the exchange constant and the energy and current smooth to every order. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Gate (Code tile regular scatter_tile tile_open)

theorem on_tile {c : Code} {q : Gate.State} (p : q ∈ tile c) : delta q = c.d := by
  rw [delta,scatter_tile p]
  exact sub_sub_cancel _ _

theorem stable_drop (p : Gate.regular (loadGate e x.2.1)) :
    ∀ᶠ y in 𝓝 x, delta (loadGate e y.2.1) = delta (loadGate e x.2.1) := by
  obtain ⟨c,h⟩ := p
  have k : Continuous (fun y : Frame l => loadGate e y.2.1) :=
    (gate_cont e).comp (by fun_prop)
  filter_upwards [k.continuousAt.eventually ((tile_open c).eventually_mem h)] with y r
  exact (on_tile r).trans (on_tile h).symm

def peak (e : Wire l) (m : ℤ) (y : Frame l) := -(phase d y.1.1 e + m)

def fixed (w : ℝ) (F : ℝ → ℝ) (e : Wire l) (x y : Frame l) :=
  ∑ m ∈ returns (phase d x.1.1) e (-w) w,
    F (peak e m y) * delta (loadGate e x.2.1)

theorem scan_locally (p : x ∈ domain w l) (F : ℝ → ℝ) (e : Wire l) :
    scan w F e =ᶠ[𝓝 x] fixed w F e x := by
  have c : Continuous (fun y : Frame l => y.1.1) := by fun_prop
  have k : ∀ᶠ y in 𝓝 x, e ∈ window x.1.1 w →
      delta (loadGate e y.2.1) = delta (loadGate e x.2.1) := by
    by_cases g : e ∈ window x.1.1 w
    · exact (stable_drop (p.2.2.2 e g)).mono fun _ j _ => j
    exact Eventually.of_forall fun _ i => (g i).elim
  filter_upwards [c.continuousAt.eventually p.2.1.near,
    c.continuousAt.eventually p.2.2.1.near,k] with y i j h
  rw [scan,indices_returns i.2 j.2]
  apply sum_congr rfl
  intro m hm
  rw [h ⟨m,(mem_returns m).mp hm⟩]
  rfl

theorem smooth_G : ContDiff ℝ (⊤ : ℕ∞) G := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (G_deriv x).differentiableAt,?_⟩
  rw [show deriv G = g from funext fun x => (G_deriv x).deriv]
  exact g_smooth ⊤

theorem smooth_scan (p : x ∈ domain w l) {F : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F)
    (e : Wire l) : ContDiffAt ℝ (⊤ : ℕ∞) (scan w F e) x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (scan_locally p F e)
  unfold fixed
  apply ContDiffAt.sum
  intro m _
  unfold peak phase
  fun_prop

end PureHeat.Mechanics
