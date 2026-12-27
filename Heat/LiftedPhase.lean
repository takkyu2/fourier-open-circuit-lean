module

public import Heat.TrainGauge

/-! Uniformity of actual oscillator phases at fixed height, including all sites jointly. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

open Gate

theorem frac_mp (s : ℝ) :
    MeasurePreserving (fun x => Int.fract (x-s)) coin coin := by
  have m : Measurable (fun x : ℝ => Int.fract (x-s)) := by unfold Int.fract; fun_prop
  refine ⟨m,ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_⟩
  have p : Function.Periodic (fun t : ℝ => φ (Int.fract t)) 1 :=
    fun t => congrArg φ (Int.fract_add_one _)
  rw [integral_map m.aemeasurable φ.continuous.aestronglyMeasurable,coin,Gate.unit,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right (fun t => φ (Int.fract t)) (-s),zero_add,
    add_comm (1:ℝ),p.intervalIntegral_add_eq _ 0,zero_add,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t h =>
    congrArg φ (Int.fract_eq_self.mpr ⟨h.1.le,h.2⟩)

theorem phi_meas (l : Size d) : Measurable (phi (l:=l)) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable (fun z : Env l => z.1.1 i) :=
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst)
  unfold phi Int.fract; fun_prop

theorem phi_mp (a : Lift l) :
    MeasurePreserving (fun z => phi (a,z)) (labelLaw l) (stream (SitesOf l)) := by
  have m : Measurable (fun z => phi (a,z)) :=
    (phi_meas l).comp (measurable_const.prodMk measurable_id)
  refine ⟨m,Measure.eq_infinitePi (fun _ => coin) ?_⟩
  intro s t h
  have k : MeasurableSet (Set.pi (s : Set (SitesOf l)) t) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => h i)
  let f := fun (i : SitesOf l) (q : Mark d) => Int.fract (q 0 - a.1 i)
  have p (i) : MeasurePreserving (f i) (stream (Fin (2*d+1))) coin :=
    (frac_mp _).comp (stream_eval _)
  rw [Measure.map_apply m k]
  change labelLaw l (Set.pi (s : Set (SitesOf l)) (fun i => f i ⁻¹' t i)) = _
  rw [labelLaw,Measure.infinitePi_pi _ (fun i _ => (p i).measurable (h i))]
  exact prod_congr rfl fun i _ => (p i).measure_preimage (h i).nullMeasurableSet

def actualLaw (T : ℝ) (l : Size d) := (angles l).prod (lawX (SitesOf l) d T)

def localState (x : Box l) := (x.1.1,state x)

theorem state_mp (l : Size d) (ht : 0 < T) :
    MeasurePreserving localState (equilibrium T l) (actualLaw T l) := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have h : MeasurePreserving (fun z : Env l => (z.1,phi z)) (base l)
      ((angles l).prod (stream (SitesOf l))) :=
    (MeasurePreserving.id (angles l)).skew_product (μc:=labelLaw l)
      (μd:=stream (SitesOf l)) (show Measurable (Function.uncurry (fun a b => phi (l:=l) (a,b))) from phi_meas l)
      (ae_of_all _ fun a => (phi_mp a).map_eq)
  exact ((MeasurePreserving.id (angles l)).prod Measure.measurePreserving_swap).comp
    ((measurePreserving_prodAssoc (angles l) (stream (SitesOf l)) (law T l)).comp
      (h.prod (MeasurePreserving.id (law T l))))

theorem phase_congr (z : Env l) (t : ℝ) (i : SitesOf l) :
    ∃ k : ℤ, phi (rename t z) i = phi z i + t + k := by
  obtain ⟨n,h⟩ := rotate_height z.1 t
  simp only [phi,rename,h,Int.fract]
  refine ⟨2*n + ⌊z.2 i 0 - z.1.1 i⌋ - ⌊z.2 i 0 - (z.1.1 i-t-n*2)⌋,?_⟩
  push_cast; ring

open Real

theorem spinX_period (x : ℝ) : Function.Periodic (spinX x) 1 := by
  intro t
  rw [spinX,spinX,mul_add,mul_one,Real.cos_add_two_pi]

theorem spinV_period (x v : ℝ) : Function.Periodic (spinV x v) 1 := by
  intro t
  rw [spinV,spinV,mul_add,mul_one,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem phase_add {f : ℝ → ℝ} (p : Function.Periodic f 1) (z : Env l) (t u : ℝ)
    (i : SitesOf l) : f (phi (rename t z) i + u) = f (phi z i + (t+u)) := by
  obtain ⟨k,h⟩ := phase_congr z t i
  rw [h,add_right_comm,add_assoc (phi z i) t u]
  simpa only [zsmul_eq_mul,mul_one] using p.zsmul k (phi z i+(t+u))

end PureHeat.Charges
