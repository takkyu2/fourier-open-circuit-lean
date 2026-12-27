module

public import Heat.FixedPoint

/-! Equivalence of the period cell integral and the pinned integral on gradients. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {X : Type} [Fintype X] {d : ℕ} {b : Moves X d}

def gauge (t : ℝ) := (Set.Ioo 0 2).indicator (fun _ => (1:ℝ)) t

theorem gauge_mass : (∫ t, gauge t) = 2 := by
  unfold gauge
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo]
  norm_num

theorem actual_weight (a : Heights b) : (angularWeight b a).toReal = gradientWeight b a.1 := by
  rw [angularWeight,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [← Finset.sum_neg_distrib,Real.exp_sum,gradientWeight]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => (edge_eq (a.2 j i)).symm

theorem off_short (x : X → ℝ) (h : ¬short b x) : gradientWeight b x = 0 :=
  le_antisymm (le_of_not_gt (gradientWeight_pos.not.mpr h)) ((gradientWeight_factor b).nn x)

theorem raw (b : Moves X d) (i : X) (f : (X → ℝ) → ℝ) :
    (∫ a, f a.1 ∂angularRaw b i) = ∫ x, (gauge (x i)*gradientWeight b x)*f x := by
  rw [angularRaw,integral_withDensity_eq_integral_toReal_smul (angular_meas b)
    (ae_of_all _ fun a => ENNReal.ofReal_lt_top)]
  simp_rw [actual_weight,smul_eq_mul]
  erw [reference,integral_subtype_comap (short_open b).measurableSet (fun x => gradientWeight b x*f x),
    Measure.restrict_restrict (short_open b).measurableSet,
    Set.inter_eq_right.mpr (show box b i ⊆ {x | short b x} from fun _ h => h.2),
    ← integral_indicator (box_open b i).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp
  by_cases ha : short b x
  · by_cases hx : x i ∈ Set.Ioo 0 2
    · rw [Set.indicator_of_mem (show x ∈ box b i from ⟨hx,ha⟩),gauge,Set.indicator_of_mem hx,one_mul]
    · rw [Set.indicator_of_notMem (show x ∉ box b i from fun k => hx k.1),gauge,
        Set.indicator_of_notMem hx,zero_mul,zero_mul]
  · rw [Set.indicator_of_notMem (show x ∉ box b i from fun k => ha k.2),off_short x ha,mul_zero,zero_mul]

theorem raw_reg (b : Moves X d) (i : X) (f : (X → ℝ) → ℝ) (h : ∀ x t, f (move i t x) = f x) :
    (∫ a, f a.1 ∂angularRaw b i)*(∫ t, tent 1 t) = (∫ x, regularized b i x*f x)*2 := by
  rw [raw]
  simpa only [gauge_mass,reg_eq] using reanchor_integral i i b gauge (tent 1) f h


theorem angular_reg (l : Size d) (f : (SitesOf l → ℝ) → ℝ) (h : ∀ x t, f (move 0 t x) = f x) :
    (∫ a, f a.1 ∂angles l) = mean (regularized (geometry l) 0) f := by
  have A := raw_reg (geometry l) 0 f h
  have B := raw_reg (geometry l) 0 (fun _ => 1) (by simp)
  simp only [integral_const,smul_eq_mul,mul_one] at B
  have p := (angular_mass (geometry l) 0).1
  have q := ((angular_mass (geometry l) 0).2.trans_lt (torus_finite _)).ne
  have w := (regularized_law l.L 0).pos
  have z := ENNReal.toReal_pos p.ne' q
  rw [angles,angular,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,inv_mul_eq_div,mean]
  refine (div_eq_div_iff z.ne' w.ne').mpr ?_
  unfold Z
  rw [Measure.real] at B
  linear_combination ((angularRaw (geometry l) 0 Set.univ).toReal/2) * A -
    ((∫ a, f a.1 ∂angularRaw (geometry l) 0)/2) * B


theorem Probe.point_limit [NeZero d] (f : Probe d) :
    ∃ a, Tendsto (fun l : Size d => ∫ x, f.read (geometry l) 0 x.1 ∂angles l) (volumes d) (𝓝 a) := by
  obtain ⟨a,p⟩ := f.spatial_limit
  refine ⟨a,p.congr' (Eventually.of_forall fun l => ?_)⟩
  rw [f.mean_total]
  exact (angular_reg l (f.read (geometry l) 0) (f.read_move _ 0 0)).symm

end PureHeat.PL
