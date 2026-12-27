module

public import Heat.Actual

/-! Full finite-volume Gibbs sampling by physical cell energies, including the random height field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {t u R m U v ε : ℝ}

variable [Fintype X] {P : X → ℝ} {ν : Measure (Heights b)}

theorem ratio_meas (hd : dimensions d) (U : ℝ) (P : X → ℝ) (b : Moves X d) :
    Measurable (densityRatio U P b) :=
  (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (energy_meas hd b i 0)).exp

theorem ratio_section (hd : dimensions d) (U : ℝ) (P : X → ℝ) (b : Moves X d)
    (a : Heights b) :
    Gibbs.slice (densityRatio U P b ∘ enter b) a = portion U P (seen b a.1 0) univ := by
  ext z
  simp only [Gibbs.slice,Function.comp_apply,densityRatio,energy_enter hd,portion,← Real.exp_sum,
    Fintype.sum_prod_type,Fintype.sum_bool,heatAt,cell,seen,mul_add,sum_add_distrib,add_comm]

theorem ratio_weight (hd : dimensions d) (g : Range P m U) (b : Moves X d) (a : Heights b) :
    Weight (eqLaw X (Links X d) U) (Gibbs.slice (densityRatio U P b ∘ enter b) a) := by
  rw [ratio_section hd]
  exact weight_of (original hd a.2) g _

theorem enter_mp (hd : dimensions d) (hu : 0 < U) (ν : Measure (Heights b)) :
    MeasurePreserving (enter b) (productLaw U b ν) (productLaw U b ν) := by
  have := prob_eq X (Links X d) hu
  have m := enter_meas hd b
  refine ⟨m,?_⟩
  ext S hs
  rw [Measure.map_apply m hs,productLaw,Measure.prod_apply (m hs),Measure.prod_apply hs]
  apply lintegral_congr_ae
  filter_upwards with a
  have h := (a.2.spacing hd).mp hu (-eps) 0
  exact h.measure_preimage ((measurable_const.prodMk measurable_id) hs).nullMeasurableSet

theorem enter_gibbs (hd : dimensions d) (hu : 0 < U) (P : X → ℝ)
    (ν : Measure (Heights b)) :
    MeasurePreserving (enter b) (tilt (productLaw U b ν) (densityRatio U P b ∘ enter b))
      (gibbs U P b ν) :=
  tilt_mp (enter_mp hd hu ν) (ratio_meas hd _ _ _)

variable [IsProbabilityMeasure ν]

theorem gibbs_prob (hd : dimensions d) (g : Range P m U) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (gibbs U P b ν) := by
  have := prob_eq X (Links X d) g.upper
  have := (product_weight (ν:=ν) ((ratio_meas hd U P b).comp (enter_meas hd b))
    (ratio_weight hd g b)).prob
  have q := enter_gibbs hd g.upper P ν
  constructor
  rw [← q.map_eq,Measure.map_apply q.measurable MeasurableSet.univ,Set.preimage_univ]
  unfold productLaw
  exact measure_univ

theorem gibbs_flow (hd : dimensions d) (g : Range P m U) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂gibbs U P b ν, Complete b x.1.1 x.2 := by
  have := prob_eq X (Links X d) g.upper
  have h : ∀ᵐ z ∂eqLaw X (Links X d) U, ∀ a, short b a → Complete b a z :=
    complete_ae hd (fun _ => g.upper)
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have k := (measurePreserving_snd (μ:=ν) (ν:=eqLaw X (Links X d) U)).quasiMeasurePreserving
  filter_upwards [k.ae h] with x hx
  exact hx _ x.1.2

theorem gibbs_accuracy (hd : dimensions d) (g : Range P m U) {f : Sample b → ℝ}
    (hf : Measurable f) (h : ∀ a : Heights b,
      Accuracy (conditional U P b a.1) (Gibbs.slice (f ∘ enter b) a) v ε) :
    Accuracy (gibbs U P b ν) f v ε := by
  have := prob_eq X (Links X d) g.upper
  refine mp_accuracy (enter_gibbs hd g.upper P ν) hf ?_
  refine mixed_accuracy ((ratio_meas hd U P b).comp (enter_meas hd b)) (ratio_weight hd g b)
    (hf.comp (enter_meas hd b)) ?_
  intro a
  rw [ratio_section hd]
  exact h a

variable {l : Size d} {T : Temperature d}

theorem localGibbs_prob (hd : dimensions d) (g : Range T m U) (l : Size d) (R : ℝ) :
    IsProbabilityMeasure (localGibbs l U T R) :=
  gibbs_prob hd (profile_range g l R) (angles l)

theorem localGibbs_flow (hd : dimensions d) (g : Range T m U) (l : Size d) (R : ℝ) :
    ∀ᵐ x ∂localGibbs l U T R, Complete (geometry l) x.1.1 x.2 :=
  gibbs_flow hd (profile_range g l R) (angles l)

theorem localGibbs_accuracy (hd : dimensions d) (g : Range T m U)
    {f : Sample (geometry l) → ℝ} (hf : Measurable f)
    (h : ∀ a : Heights (geometry l),
      Accuracy (preparation l R U T a.1) (Gibbs.slice (f ∘ enter (geometry l)) a) v ε) :
    Accuracy (localGibbs l U T R) f v ε :=
  gibbs_accuracy hd (profile_range g l R) hf h

end PureHeat.Lattice
