module

public import Heat.PathRegularity

/-! Two velocities agree in every common chart. The equality set of two trajectories is open and closed. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {α β : Index l} {p q : State l}

variable {f g : ℝ → State l}

theorem HamiltonPath.agree_near (hd : dimensions d) (hf : HamiltonPath f) (hg : HamiltonPath g)
    (h : f t = g t) : ∀ᶠ s in 𝓝 t, f s = g s := by
  obtain ⟨α,p,q⟩ := joint_model hd (f t) (g t)
  obtain ⟨δ,r,u⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.remain p).and (hg.remain q))
  let D := (read α ∘ f) - (read α ∘ g)
  have a (s) (k : s ∈ Metric.ball t δ) : HasDerivAt D 0 s := by
    simpa only [sub_self] using (hf.velocity (u s k).1).sub (hg.velocity (u s k).2)
  filter_upwards [Metric.ball_mem_nhds t r] with s k
  have b : D s = D t :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t δ).isPreconnected
      (fun i hi => (a i hi).differentiableAt.differentiableWithinAt)
      (fun i hi => (a i hi).deriv) k (Metric.mem_ball_self r)
  have e : read α (f s) = read α (g s) := by
    simp only [D,Pi.sub_apply,Function.comp_apply,h,sub_self,sub_eq_zero] at b
    exact b
  exact (chart hd α).injOn (u s k).1 (u s k).2 e

theorem HamiltonPath.unique (hd : dimensions d) (hf : HamiltonPath f) (hg : HamiltonPath g)
    (h : f t = g t) : f = g := by
  let := (book hd l).toTopologicalSpace
  have : T2Space (State l) := (darboux hd l).1
  have c : IsClopen {s | f s = g s} := by
    exact ⟨isClosed_eq (hf.continuous hd) (hg.continuous hd),
      isOpen_iff_mem_nhds.mpr fun _ a => hf.agree_near hd hg a⟩
  have w := c.eq_univ ⟨t,h⟩
  exact funext fun s => (Set.eq_univ_iff_forall.mp w) s

end PureHeat.Mechanics
