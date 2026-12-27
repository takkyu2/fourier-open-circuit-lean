module

public import Heat.VolumeFirst

/-! The actual equilibrium measure on lifted heights after integrating out the static bond rectangles. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Classical

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}

/- `Lattice.box` is defined in Heat.Specification.
For a lifted representative we integrate the common coordinate over a single cell.
The extra periodic phase in the correlation is harmless for every fixed a. -/

theorem wall_pos {x : ℝ} (h : |x| < 1/64) : 0 ≤ wall x := by
  have p : 0 < (1/64:ℝ)^2 - x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  exact div_nonneg (sq_nonneg _) p.le

theorem short_open [Fintype X] (b : Moves X d) : IsOpen {a | short b a} := by
  unfold short
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) continuous_const

theorem box_open [Fintype X] (b : Moves X d) (o : X) : IsOpen (box b o) :=
  (isOpen_Ioo.preimage (continuous_apply o)).inter (short_open b)

theorem box_nonempty (b : Moves X d) (o : X) : (box b o).Nonempty :=
  ⟨fun _ => 1,by norm_num,by simp [short]⟩

section Finite

variable [Fintype X]

theorem reference_mass (b : Moves X d) (o : X) :
    reference b o Set.univ = volume (box b o) := by
  have h : MeasurableEmbedding (Subtype.val : Heights b → X → ℝ) :=
    MeasurableEmbedding.subtype_coe (short_open b).measurableSet
  rw [reference,Measure.comap_apply _ h.injective h.measurableSet_image' _ MeasurableSet.univ,
    Measure.restrict_apply (h.measurableSet_image' MeasurableSet.univ)]
  have g : box b o ⊆ (Subtype.val : Heights b → X → ℝ) '' Set.univ :=
    fun x hx => ⟨⟨x,hx.2⟩,Set.mem_univ _,rfl⟩
  rw [Set.inter_eq_right.mpr g]

theorem angular_meas (b : Moves X d) : Measurable (angularWeight b) := by
  have m (i : X) : Measurable fun a : Heights b => a.1 i :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have w : Measurable wall := by unfold wall; fun_prop
  exact (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    w.comp ((m (b j i)).sub (m i))).neg.exp.ennreal_ofReal

theorem angular_pos (b : Moves X d) (a : Heights b) : 0 < angularWeight b a :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem angular_le (b : Moves X d) (a : Heights b) : angularWeight b a ≤ 1 := by
  refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => wall_pos (a.2 j i)

theorem angular_mass (b : Moves X d) (o : X) :
    0 < angularRaw b o Set.univ ∧ angularRaw b o Set.univ ≤ volume (box b o) := by
  rw [angularRaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  constructor
  · have e : Function.support (angularWeight b) = Set.univ :=
      Set.eq_univ_of_forall fun a => (angular_pos b a).ne'
    rw [lintegral_pos_iff_support (angular_meas b),e,reference_mass]
    exact (box_open b o).measure_pos _ (box_nonempty b o)
  · have h : (∫⁻ a, angularWeight b a ∂reference b o) ≤ ∫⁻ _ : Heights b, (1:ENNReal) ∂reference b o :=
      lintegral_mono (angular_le b)
    simpa [lintegral_const,reference_mass] using h

theorem angular_prob {o : X} (hb : volume (box b o) < ⊤) : IsProbabilityMeasure (angular b o) := by
  have h := angular_mass b o
  constructor
  rw [angular,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h.1.ne' (h.2.trans_lt hb).ne]

end Finite

section Periodic

variable (L : Fin d → ℕ) [∀ j, NeZero (L j)]

theorem torus_extent (i : Torus L) :
    ∃ C : ℝ, ∀ a, short (periodic L) a → ∀ x, |a (x+i) - a x| ≤ C := by
  let P := fun i : Torus L => ∃ C : ℝ, ∀ a, short (periodic L) a → ∀ x, |a (x+i) - a x| ≤ C
  have add (u v) (p : P u) (q : P v) : P (u+v) := by
    obtain ⟨c,h⟩ := p
    obtain ⟨d,k⟩ := q
    refine ⟨c+d, fun a ha x => ?_⟩
    rw [← add_assoc]
    linarith [abs_sub_le (a (x+u+v)) (a (x+u)) (a x),h a ha x,k a ha (x+u)]
  have base : P 0 := ⟨0,by simp⟩
  have e (j : Fin d) : P (Pi.single j (1 : ZMod (L j))) :=
    ⟨1/64,fun a ha x => (ha j x).le⟩
  have k (j : Fin d) (n : ℕ) : P (n • Pi.single j (1 : ZMod (L j))) := by
    induction n with
    | zero => simpa using base
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih (e j)
  change P i
  rw [← Finset.univ_sum_single i]
  refine sum_induction _ _ add base fun j _ => ?_
  have q := k j (i j).val
  rwa [← Pi.single_smul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at q

theorem torus_finite : volume (box (periodic L) 0) < ⊤ := by
  choose C k using torus_extent L
  have h : box (periodic L) 0 ⊆ Set.Icc (fun i => -C i) (fun i => C i + 2) := by
    intro a ha
    have e (i) := abs_le.mp (k i a ha.2 0)
    simp only [zero_add] at e
    constructor <;> intro i <;> dsimp <;> linarith [e i,ha.1.1,ha.1.2]
  exact (measure_mono h).trans_lt isCompact_Icc.measure_lt_top

theorem torus_prob : IsProbabilityMeasure (angular (periodic L) 0) :=
  angular_prob (torus_finite L)

end Periodic

end PureHeat.Lattice
