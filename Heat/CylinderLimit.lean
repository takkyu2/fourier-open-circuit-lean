module

public import Heat.MomentumCylinder

/-! Continuity of the Laplace transform on finite collections of ports. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

theorem Weight.read_limit [Countable X] [Countable E] (m : Weight T F)
    {l : Filter ℝ} [l.IsCountablyGenerated] {Y : ℝ → Coeff X → ℝ}
    (p : ∀ᶠ t in l, Ray (Y t))
    (q : ∀ z, Tendsto (fun t => Y t z) l (𝓝 (H z))) :
    Tendsto (fun t => read T F (Y t)) l (𝓝 (read T F H)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
    ?_ ?_ m.int.norm (ae_of_all _ fun x => tendsto_const_nhds.mul (q _))
  · filter_upwards [p] with t ht
    exact (m.meas.mul (ht.cont.measurable.comp flat_meas)).aestronglyMeasurable
  · filter_upwards [p] with t ht
    filter_upwards [ae_safe (fun _ => m.temp)] with x hx
    rw [norm_mul,Real.norm_eq_abs (Y t _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (ht.size hx)

def common (J : Finset (Port X)) (s : ℝ) := cyl J (fun _ => s)

theorem common_ray (J : Finset (Port X)) (h : 0 ≤ s) : Ray (common J s) :=
  cyl_ray fun _ _ => h

theorem Weight.diag_limit [Countable X] [Countable E] (m : Weight T F)
    {l : Filter ℝ} [l.IsCountablyGenerated] (J : Finset (Port X))
    (p : ∀ᶠ t in l, 0 ≤ t) (v : Tendsto id l (𝓝 s)) :
    Tendsto (fun t => read T F (common J t)) l (𝓝 (read T F (common J s))) := by
  refine m.read_limit (p.mono fun t ht => common_ray J ht) ?_
  intro z
  simp only [common,cyl_const,wave]
  exact (v.mul tendsto_const_nhds).neg.rexp

end PureHeat.Ergodic
