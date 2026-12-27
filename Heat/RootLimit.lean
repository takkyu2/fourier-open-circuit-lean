module

public import Heat.Places

/-! The local limit is uniform in the observation site. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

def sampleMean (F : Place d → ℝ) (i : SitesOf l) :=
  ∫ a, F ⟨l,i,a⟩ ∂angles l

def SummableAtSites (F : Place d → ℝ) :=
  ∀ (l : Size d) (i : SitesOf l), Integrable (fun a => F ⟨l,i,a⟩) (angles l)

def typical (G : C(Relative d, ℝ)) (l : Size d) :=
  ∫ a, G (environment l a) ∂angles l

theorem relative_average (G : C(Relative d, ℝ)) (i : SitesOf l) :
    sampleMean (fun z => G (field z)) i = typical G l := by
  let F := fun y : Sites d → ℝ => if h : y ∈ compactSet d then G ⟨y,h⟩ else 0
  have f (a) (p : short (axes d) a) :
      F (centered a) = G (relative a p) := by
    unfold F
    exact dite_eq_left (show centered a ∈ compactSet d from (relative a p).2)
  refine Eq.trans ?_ ((root_mean l i F).trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun a =>
      (f _ ((cover_shift l i).short a.2)).symm)
  exact integral_congr_ae (ae_of_all _ fun a => f _ ((covers l).short a.2))

theorem relative_integrable (G : C(Relative d, ℝ)) : SummableAtSites (fun z => G (field z)) := by
  intro l i
  have := prob_angles l
  have m : Continuous (fun a : Charges.Lift l => field ⟨l,i,a⟩) :=
    Continuous.subtype_mk (continuous_pi fun v =>
      ((continuous_apply (recenter l i v)).comp continuous_subtype_val).sub
        ((continuous_apply (recenter l i 0)).comp continuous_subtype_val)) _
  exact Integrable.of_bound (G.continuous.comp m).aestronglyMeasurable ‖G‖
    (ae_of_all _ fun _ => G.norm_coe_le_norm _)

theorem uniform_test {F : Place d → ℝ} (p : HasBoundary F) (hi : SummableAtSites F)
    (hη : 0 < η) : ∃ G : C(Relative d, ℝ), ∀ᶠ l in volumes d, ∀ i : SitesOf l,
      |sampleMean F i - typical G l| ≤ η := by
  obtain ⟨G,g⟩ := interpolate_field p hη
  refine ⟨G,?_⟩
  filter_upwards [g] with l h i
  have := prob_angles l
  rw [← relative_average G i,sampleMean,sampleMean,← integral_sub (hi l i)
    (relative_integrable G l i),← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs];exact h i a)).trans_eq (by simp)

theorem local_limit [NeZero d] {F : Place d → ℝ} (p : HasBoundary F) (hi : SummableAtSites F) :
    ∃ c, ∀ ε > 0, ∀ᶠ l in volumes d, ∀ i : SitesOf l, |sampleMean F i-c| < ε := by
  have w : ∃ c, Tendsto (fun l => sampleMean F (0 : SitesOf l)) (volumes d) (𝓝 c) := by
    apply Probe.continuous_limit
    intro ε he
    obtain ⟨G,q⟩ := uniform_test p hi (half_pos he)
    exact ⟨typical G,gradient_limit G G.continuous,q.mono fun l h =>
      (h 0).trans_lt (half_lt_self he)⟩
  obtain ⟨c,k⟩ := w
  refine ⟨c,fun ε he => ?_⟩
  have r : 0 < ε/4 := by positivity
  obtain ⟨G,q⟩ := uniform_test p hi r
  filter_upwards [q,Metric.tendsto_nhds.mp k _ r] with l h v i
  rw [Real.dist_eq] at v
  rw [abs_lt] at v ⊢
  constructor <;> linarith [abs_le.mp (h i),abs_le.mp (h 0)]

end PureHeat.Spatial
