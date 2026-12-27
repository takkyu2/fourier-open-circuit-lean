module

public import Heat.WeakAngles

/-! Restoring the uniform common angular coordinate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {d : ℕ} {X : Type} [Fintype X] {b : Moves X d}

theorem raw_finite (l : Size d) {f : (SitesOf l → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun x => (gauge (x 0)*gradientWeight (geometry l) x)*f x) volume := by
  choose C k using torus_extent l.L
  have h : box (geometry l) 0 ⊆ Set.Icc (fun i => -C i) (fun i => C i + 2) := by
    intro a ha
    have e (i) := abs_le.mp (k i a ha.2 0)
    simp only [zero_add] at e
    constructor <;> intro i <;> dsimp <;> linarith [e i,ha.1.1,ha.1.2]
  have z := ((gradientWeight_factor (geometry l)).cont.mul hf)
  have r : IntegrableOn (fun x => gradientWeight (geometry l) x*f x) (box (geometry l) 0) volume :=
    (z.continuousOn.integrableOn_compact isCompact_Icc).mono_set h
  refine ((integrable_indicator_iff (box_open _ _).measurableSet).mpr r).congr
    (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases p : x 0 ∈ Set.Ioo (0:ℝ) 2
  · rw [gauge,Set.indicator_of_mem p,one_mul]
    by_cases q : short (geometry l) x
    · exact Set.indicator_of_mem (show x ∈ box (geometry l) 0 from ⟨p,q⟩) _
    · rw [Set.indicator_of_notMem (show x ∉ box (geometry l) 0 from fun u => q u.2),
        off_short x q,zero_mul]
  · rw [Set.indicator_of_notMem (show x ∉ box (geometry l) 0 from fun u => p u.1),gauge,
      Set.indicator_of_notMem p,zero_mul,zero_mul]

theorem raw_rotate (l : Size d) {f : (SitesOf l → ℝ) → ℝ} (hf : Continuous f) :
    (∫ a, f a.1 ∂angles l)*2 = ∫ a, (∫ t in (0:ℝ)..2, f (move 0 t a.1)) ∂angles l := by
  have k : Integrable gauge volume := .of_integral_ne_zero (by rw [gauge_mass];norm_num)
  have e := (raw_finite l hf).mul_prod k
  have v := reanchor_mp (0:SitesOf l) 0
  have z := (v.integrable_comp e.aestronglyMeasurable).mpr e
  rw [angles,angular,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,mul_assoc]
  congr 1
  rw [raw,raw (geometry l) 0 (fun x => ∫ t in (0:ℝ)..2, f (move 0 t x))]
  conv_lhs => rw [← gauge_mass,← integral_prod_mul,← v.integral_comp']
  erw [integral_prod _ z]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ t, gauge (move 0 t x 0)*gradientWeight (geometry l) (move 0 t x)*
    f (move 0 t x)*gauge (x 0)) = _
  simp only [move_at,grad_move]

  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
    integral_Ioc_eq_integral_Ioo,← integral_indicator measurableSet_Ioo,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases p : t ∈ Set.Ioo (0:ℝ) 2
  · simp only [show gauge t = (1:ℝ) from Set.indicator_of_mem p _, Set.indicator_of_mem p]
    ring
  · simp [show gauge t = (0:ℝ) from Set.indicator_of_notMem p _, Set.indicator_of_notMem p]

theorem absolute_limit [NeZero d] (F : (Sites d → ℝ) → ℝ) (hF : Continuous F) :
    ∃ a, Tendsto (fun l : Size d => ∫ x, F (x.1 ∘ reduce l) ∂angles l) (volumes d) (𝓝 a) := by
  let G := fun (x : Sites d → ℝ) (t : ℝ) => F (fun v => x v + t)
  have v : Continuous (Function.uncurry G) := hF.comp <| continuous_pi fun _ =>
    ((continuous_apply _).comp continuous_fst).add continuous_snd
  let J := fun x => ∫ t in (0:ℝ)..2, G x t
  have j : Continuous J := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous v
    continuous_const
  obtain ⟨a,p⟩ := cylinder_limit J j
  refine ⟨a/2,(p.div_const 2).congr' (Eventually.of_forall fun l => ?_)⟩
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),raw_rotate l
    (f:=fun x => F (x ∘ reduce l)) (hF.comp (continuous_pi fun _ => continuous_apply _))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  apply intervalIntegral.integral_congr
  intro t _
  unfold G
  refine congrArg F (funext fun v => ?_)
  simp only [move,centered,Function.comp_apply,show reduce l 0 = 0 by ext; simp [reduce],Pi.add_apply]
  ring


theorem root_range (l : Size d) : ∀ᵐ a ∂angles l, a.1 0 ∈ Set.Ioo (0:ℝ) 2 := by
  let b := geometry l
  have h : MeasurableEmbedding (Subtype.val : Heights b → SitesOf l → ℝ) :=
    MeasurableEmbedding.subtype_coe (short_open b).measurableSet
  have k : ∀ᵐ a ∂reference b 0, a.1 0 ∈ Set.Ioo (0:ℝ) 2 := by
    let S : Set (Heights b) := {a | a.1 0 ∉ Set.Ioo (0:ℝ) 2}
    have m : MeasurableSet S :=
      (measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_subtype_coe)).compl
    rw [ae_iff]
    change reference b 0 S = 0
    rw [reference,Measure.comap_apply _ h.injective h.measurableSet_image' _ m,
      Measure.restrict_apply (h.measurableSet_image' m)]
    have y : Subtype.val '' S ∩ box b 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨⟨a,ha,rfl⟩,z⟩
      exact ha z.1
    rw [y,measure_empty]
  exact Measure.ae_smul_measure ((ae_withDensity_iff (angular_meas b)).mpr
    (k.mono fun _ p _ => p)) _

end PureHeat.PL
