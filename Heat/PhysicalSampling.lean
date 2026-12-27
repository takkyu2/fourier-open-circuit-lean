module

public import Heat.LocalContinuity

/-! Transfer from the common sample to the real Gibbs integral at each observation site. -/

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
abbrev Observable (d : ℕ) := (l : Size d) → SitesOf l → Sector l → ℝ

def prepare (f : Observable d) : Reading d := fun o r z =>
  f o.size o.site (dial o r,noise o z)

def own (l : Size d) (i : SitesOf l) : (Lift l × ℝ) × Input d → Sector l :=
  Prod.map (fun z => dial ⟨l,i,z.1⟩ z.2) (noise ⟨l,i,⟨0,fun j i => by norm_num⟩⟩)

theorem own_eq (l : Size d) (i : SitesOf l) (a : Lift l) (r : ℝ) (z : Input d) :
    own l i ((a,r),z) = (dial ⟨l,i,a⟩ r,noise ⟨l,i,a⟩ z) := rfl

theorem own_mp (ht : 0 < T) (l : Size d) (i : SitesOf l) :
    MeasurePreserving (own l i) (((angles l).prod uniformTime).prod (rand T d)) (actualLaw T l) := by
  have := prob_eq (Sites d) (Edge d) ht
  have := prob_eq (SitesOf l) (Wire l) ht
  have := prob_angles l
  exact (dial_mp l i).prod (noise_mp ht ⟨l,i,⟨0,fun j i => by norm_num⟩⟩)

variable {f : Observable d}

theorem prepare_meas (ht : 0 < T) (m : ∀ l i, Measurable (f l i)) (o : Place d) :
    Measurable (Function.uncurry (prepare f o)) := by
  have g := (m o.size o.site).comp (own_mp ht o.size o.site).measurable
  exact g.comp (f:=fun w : ℝ × Input d => ((o.clock,w.1),w.2)) (by fun_prop)

theorem integrated (ht : 0 < T) (m : ∀ l i, Measurable (f l i))
    (p : ∀ l i, Integrable (f l i) (actualLaw T l)) :
    SummableAtSites (average T (prepare f)) ∧ ∀ l i, sampleMean (average T (prepare f)) i =
      ∫ u, f l i u ∂actualLaw T l := by
  have := prob_eq (Sites d) (Edge d) ht
  have k (l : Size d) (i : SitesOf l) :
      Integrable (fun z => f l i (own l i z)) (((angles l).prod uniformTime).prod (rand T d)) :=
    by
      have u := own_mp ht l i
      exact (integrable_map_measure (m l i).aestronglyMeasurable
        u.measurable.aemeasurable).mp (by rw [u.map_eq];exact p l i)
  constructor
  · intro l i
    have := prob_angles l
    exact (k l i).integral_prod_left.integral_prod_left
  intro l i
  have := prob_angles l
  rw [← expect_push (own_mp ht l i) (m l i),integral_prod _ (k l i),
    integral_prod _ (k l i).integral_prod_left]
  rfl

theorem observable_limit [NeZero d] (ht : 0 < T) (m : ∀ l i, Measurable (f l i))
    (p : ∀ l i, Integrable (f l i) (actualLaw T l)) (a : LocalTest T (prepare f)) :
    ∃ c, ∀ ε > 0, ∀ᶠ l in volumes d, ∀ i : SitesOf l,
      |(∫ u, f l i u ∂actualLaw T l)-c| < ε := by
  obtain ⟨k,y⟩ := integrated ht m p
  simpa only [y] using local_limit (a.limit ht) k

end PureHeat.Spatial
