module

public import Heat.TimedPlace

/-! A single array of equilibrium variables couples the samples on growing boxes. -/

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

abbrev Input (d : ℕ) := StateX (Sites d) d
abbrev rand (T : ℝ) (d : ℕ) := lawX (Sites d) d T

def index (o : Place d) (i : SitesOf o.size) : Sites d :=
  reprSite o.size (i-o.site)

def backLink (o : Place d) (e : Wire o.size) : Edge d := (index o e.1,e.2)

def restrictGas (o : Place d) (z : PhaseSpace (Sites d) d) : Gas o.size :=
  ((z.1.1 ∘ index o,z.1.2 ∘ index o),(z.2.1 ∘ backLink o,z.2.2 ∘ backLink o))

def noise (o : Place d) (z : Input d) : StateX (SitesOf o.size) d :=
  (restrictGas o z.1,z.2 ∘ index o)

theorem index_inj (o : Place d) : Function.Injective (index o) := by
  intro i j h
  simpa [index] using congrArg (reduce o.size) h

theorem back_inj (o : Place d) : Function.Injective (backLink o) := by
  intro e f h
  exact Prod.ext (index_inj o (congrArg Prod.fst h)) (show (backLink o e).2 = (backLink o f).2 from congrArg Prod.snd h)

theorem stream_inj {A B : Type} {f : B → A} (h : Function.Injective f)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : A → ℝ => x ∘ f)
      (Measure.infinitePi (fun _ => μ)) (Measure.infinitePi (fun _ => μ)) :=
  ⟨by unfold Function.comp; fun_prop,Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => μ) h⟩

theorem noise_mp (ht : 0 < T) (o : Place d) :
    MeasurePreserving (noise o) (rand T d) (lawX (SitesOf o.size) d T) := by
  have := Gate.prob ht
  have a := stream_inj (index_inj o) (Gate.law T)
  have b := stream_inj (back_inj o) Gate.coin
  exact ((a.prod a).prod (b.prod b)).prod (stream_inj (index_inj o) Gate.coin)

theorem restrict_safe (o : Place d) {z : Input d} (h : safe z.1) : safe (noise o z).1 :=
  ⟨fun i j => h.1 (index o i) (index o j),fun e => h.2.1 (backLink o e),
    fun e => h.2.2 (backLink o e)⟩

theorem index_eventually (v : Sites d) (x : Relative d) :
    ∀ᶠ o in approach x, index o (siteMap o v) = v := by
  obtain ⟨B,k⟩ := (Set.finite_range (fun j => |(v j : ℝ)|)).bddAbove
  filter_upwards [(grows x).eventually (eventually_wide d B)] with o h
  rw [index,siteMap,recenter,add_sub_cancel_right]
  exact h.exact (fun j => k (Set.mem_range_self j))

theorem back_eventually (e : Edge d) (x : Relative d) :
    ∀ᶠ o in approach x, backLink o (link o e) = e := by
  filter_upwards [index_eventually e.1 x] with o h
  exact Prod.ext h rfl

end PureHeat.Spatial
