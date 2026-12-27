module

public import Heat.RotateMean

/-! The normalized phase and rotations modulo period two. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice PL Circuit
variable {d : ℕ} {l : Size d}

instance : IsProbabilityMeasure uniformTime := by
  constructor
  simp [uniformTime,Real.volume_Ioc]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem cycle_avg (f : ℝ → ℝ) :
    (∫ t, f t ∂uniformTime) = (∫ t in (0:ℝ)..2, f t)/2 := by
  rw [uniformTime,integral_smul_measure,intervalIntegral.integral_of_le (by norm_num)]
  norm_num [smul_eq_mul];ring

@[fun_prop] theorem mod_meas : Measurable tickMod := by
  unfold tickMod Int.fract;fun_prop

theorem tick_period : Function.Periodic tickMod 2 := by
  intro t
  rw [tickMod,show (t+2)/2 = t/2+1 by ring,Int.fract_add_one]
  rfl

theorem tick_fix (x : ℝ) (h : x ∈ Set.Ioo (0:ℝ) 2) : tickMod x = x := by
  rw [tickMod,Int.fract_eq_self.mpr ⟨by linarith [h.1],by linarith [h.2]⟩];ring

theorem tick_mp (s : ℝ) :
    MeasurePreserving (fun t => tickMod (t-s)) uniformTime uniformTime := by
  have m : Measurable (fun t => tickMod (t-s)) := by fun_prop
  refine ⟨m,ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_⟩
  rw [integral_map m.aemeasurable φ.continuous.aestronglyMeasurable,cycle_avg,cycle_avg]
  congr 1
  have p : Function.Periodic (fun t => φ (tickMod t)) 2 :=
    fun t => congrArg φ (tick_period t)
  simp_rw [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right (fun t => φ (tickMod t)) (-s),zero_add,
    add_comm (2:ℝ),p.intervalIntegral_add_eq _ 0,zero_add]
  rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t h => congrArg φ (tick_fix t h)

@[fun_prop] theorem reset_meas :
    Measurable (Function.uncurry (reset (l:=l))) := by
  apply Measurable.subtype_mk
  refine Measurable.of_eval fun i => ?_
  have v : Measurable (fun z : Lift l × ℝ => z.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have h (i : SitesOf l) := (measurable_pi_apply i).comp v
  exact (h i).add (measurable_snd.sub (h 0))

theorem reset_mp (l : Size d) :
    MeasurePreserving (Function.uncurry reset) ((angles l).prod uniformTime) (angles l) := by
  have := prob_angles l
  have h : MeasurableEmbedding (Subtype.val : Lift l → SitesOf l → ℝ) :=
    MeasurableEmbedding.subtype_coe (short_open (geometry l)).measurableSet
  refine ⟨reset_meas,h.map_injective (ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_)⟩
  rw [Measure.map_map h.measurable reset_meas,integral_map
    (h.measurable.comp reset_meas).aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map h.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
  have p := (φ.integrable (((angles l).prod uniformTime).map
    (Subtype.val ∘ Function.uncurry reset)))
  have g := (integrable_map_measure φ.continuous.aestronglyMeasurable
    (h.measurable.comp reset_meas).aemeasurable).mp p
  erw [integral_prod _ g]
  change (∫ a, (∫ t, φ (move 0 t a.1) ∂uniformTime) ∂angles l) = _
  simp_rw [cycle_avg]
  rw [integral_div,← raw_rotate l φ.continuous,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem rotate_mp (l : Size d) (s : ℝ) :
    MeasurePreserving (rotate s) (angles l) (angles l) := by
  have h := reset_mp l
  have := prob_angles l
  have k := h.comp ((MeasurePreserving.id (angles l)).prod (tick_mp s))
  have m : Measurable (rotate (l:=l) s) :=
    reset_meas.comp (measurable_id.prodMk (mod_meas.comp (((measurable_pi_apply 0).comp measurable_subtype_coe).sub measurable_const)))
  refine ⟨m,?_⟩
  have p : (rotate s) ∘ (Function.uncurry (reset (l:=l))) =
      (Function.uncurry reset) ∘ (Prod.map id (fun t => tickMod (t-s))) := by
    funext z
    apply Subtype.ext
    ext i
    simp only [Function.comp_apply,Function.uncurry,rotate,reset,move_at,Prod.map,id]
    simp only [move,Pi.add_apply]
    ring
  rw [← h.map_eq,Measure.map_map m h.measurable,p,k.map_eq,h.map_eq]

end PureHeat.Charges
