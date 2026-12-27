module

public import Heat.Walls

/-! Disintegration of the *same* input coordinate, not an external noise source. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

open Grid Row
open scoped ENNReal

def stretch (a l u : ℝ) : ℝ := (u-a)/l

theorem stretch_map (a l : ℝ) (hl : 0 < l) : Measure.map (stretch a l)
    (volume.restrict (Set.Ioo a (a+l))) = ENNReal.ofReal l • coin := by
  have full : Measure.map (stretch a l) volume = ENNReal.ofReal l • volume := by
    have e : stretch a l = (fun t => l⁻¹ * t) ∘ (fun u => u-a) := by
      ext; simp [stretch,div_eq_inv_mul]
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_sub_right volume a).map_eq,
      Real.map_volume_mul_left (inv_ne_zero hl.ne'), inv_inv, abs_of_pos hl]
  have eq : stretch a l ⁻¹' unit = Set.Ioo a (a+l) := by
    ext u
    simp only [Set.mem_preimage, stretch, unit, Set.mem_Ioo, lt_div_iff₀ hl, div_lt_iff₀ hl]
    constructor <;> intro h <;> constructor <;> linarith
  rw [← eq,← Measure.restrict_map (by unfold stretch; fun_prop) unit_meas,full,Measure.restrict_smul]
  rfl

def width (p : Pair) (r : ℕ) := count p.1 p.2 (mesh r (p.1+p.2))
abbrev Choices (p : Pair) := Σ r : ℕ, Fin (width p r)
def label (p : Pair) (i : Choices p) : Code := address p i.1 i.2.val
def slice (p : Pair) (i : Choices p) : Set ℝ :=
  let c := label p i
  segment c.r c.N c.j c.k
def atom (p : Pair) (i : Choices p) : Measure Pair :=
  ENNReal.ofReal (label p i).len • Measure.dirac ((label p i).hit p)
def kernel (p : Pair) : Measure Pair := Measure.sum (atom p)
def roll (p : Pair) (u : ℝ) : Pair × ℝ :=
  let z := scatter (p,u,1/2)
  (z.1,z.2.1)

variable {p : Pair} {u v : ℝ}

theorem label_patch (hp : fuel p) (i : Choices p) : patch (label p i) p :=
  hp.address_patch _ _ i.2.isLt

theorem slice_meas (p : Pair) (i : Choices p) : MeasurableSet (slice p i) :=
  measurableSet_Ioo

theorem slices_disjoint (hp : fuel p) :
    Pairwise (Function.onFun Disjoint (slice p)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun u hui huj => hij ?_
  have h : (p,u,1/2) ∈ tile (label p i) := ⟨label_patch hp i,hui,by norm_num [unit]⟩
  have h' : (p,u,1/2) ∈ tile (label p j) := ⟨label_patch hp j,huj,by norm_num [unit]⟩
  have eq := tile_unique h h'
  rcases i with ⟨r,i⟩
  rcases j with ⟨s,j⟩
  have e : r = s := congrArg Code.r eq
  subst s
  have ee : i = j := Fin.ext (congrArg Code.k eq)
  rw [ee]

theorem slice_cover (hp : fuel p) (hu : u ∈ unit) (hi : Irrational u) :
    ∃ i, u ∈ slice p i := by
  obtain ⟨r,lo,up⟩ := level_exists hu hi
  obtain ⟨k,hk,h⟩ := (row_of_pos hp.1 hp.2.1 r).cover hi ⟨lo,up⟩
  exact ⟨⟨r,⟨k,hk⟩⟩,h⟩

theorem coin_slices (hp : fuel p) :
    coin = Measure.sum (fun i => volume.restrict (slice p i)) := by
  rw [← Measure.restrict_iUnion (slices_disjoint hp) (slice_meas p)]
  apply Measure.restrict_congr_set
  filter_upwards [ae_irr] with t ht
  rw [Set.mem_iUnion]
  refine ⟨fun hu => slice_cover hp hu ht, ?_⟩
  rintro ⟨i,hi⟩
  exact (label_patch hp i).row.inside (label_patch hp i).2.1 hi

@[fun_prop] theorem measurable_roll (p : Pair) : Measurable (roll p) := by
  unfold roll; fun_prop

theorem slice_roll (hp : fuel p) (i : Choices p) :
    Measure.map (roll p) (volume.restrict (slice p i)) = (atom p i).prod coin := by
  let c := label p i
  have eq : roll p =ᵐ[volume.restrict (slice p i)]
      (Prod.mk (c.hit p)) ∘ stretch c.a c.len := by
    filter_upwards [ae_restrict_mem (slice_meas p i)] with t ht
    have h : (p,t,1/2) ∈ tile c := ⟨label_patch hp i,ht,by norm_num [unit]⟩
    simp only [roll, scatter_tile h]
    rfl
  rw [Measure.map_congr eq, ← Measure.map_map (by fun_prop) (by unfold stretch; fun_prop),
    show slice p i = Set.Ioo c.a (c.a+c.len) from c.segment_eq,
    stretch_map _ _ (label_patch hp i).width.1, Measure.map_smul _ (by fun_prop),
    atom,Measure.prod_smul_left, Measure.dirac_prod]

theorem roll_law (hp : fuel p) : MeasurePreserving (roll p) coin ((kernel p).prod coin) := by
  refine ⟨measurable_roll p,?_⟩
  nth_rw 1 [coin_slices hp]
  rw [Measure.map_sum (measurable_roll p).aemeasurable, kernel, Measure.prod_sum_left]
  exact congrArg Measure.sum (funext (slice_roll hp))

theorem roll_actual (hp : fuel p) (hu : u ∈ unit) (hi : Irrational u) (hv : v ∈ unit) :
    ((scatter (p,u,v)).1,(scatter (p,u,v)).2.1) = roll p u := by
  obtain ⟨i,h⟩ := slice_cover hp hu hi
  have ht : (p,u,v) ∈ tile (label p i) := ⟨label_patch hp i,h,hv⟩
  have h' : (p,u,1/2) ∈ tile (label p i) := ⟨label_patch hp i,h,by norm_num [unit]⟩
  simp only [roll, scatter_tile ht, scatter_tile h']
  rfl

theorem roll_clean (hp : fuel p) (hu : u ∈ unit) (hi : Irrational u) :
    fuel (roll p u).1 ∧ (roll p u).2 ∈ unit ∧ Irrational (roll p u).2 := by
  obtain ⟨i,h⟩ := slice_cover hp hu hi
  have ht : (p,u,1/2) ∈ tile (label p i) := ⟨label_patch hp i,h,by norm_num [unit]⟩
  simp only [roll,scatter_tile ht]
  refine ⟨Code.fuel_out (label_patch hp i) hp, (flip_tile ht).2.2,?_⟩
  let c := label p i
  change Irrational ((u-c.a)/c.len)
  obtain ⟨q,hq⟩ := mem_rat.mp (show c.len ∈ rationals from length_rat _ _ _ _)
  have h0 : q ≠ 0 := by
    intro e; rw [e, Rat.cast_zero] at hq; exact (label_patch hp i).width.1.ne hq
  rw [← hq,sub_eq_add_neg]
  exact (shift_irr hi (rationals.neg_mem (start_rat _ _ _ _))).div_ratCast h0

theorem draw_law (hp : fuel p) :
    MeasurePreserving (fun u => (roll p u).1) coin (kernel p) := by
  refine ⟨(measurable_roll p).fst,?_⟩
  change coin.map (Prod.fst ∘ roll p) = _
  rw [← Measure.map_map measurable_fst (measurable_roll p), (roll_law hp).map_eq,
    Measure.map_fst_prod,measure_univ,one_smul]

theorem kernel_prob (hp : fuel p) : IsProbabilityMeasure (kernel p) := by
  rw [← (draw_law hp).map_eq]
  constructor
  rw [Measure.map_apply (measurable_roll p).fst MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem kernel_support (hp : fuel p) :
    ∀ᵐ q ∂kernel p, fuel q ∧ q.1 + q.2 = p.1 + p.2 := by
  rw [← (draw_law hp).map_eq]
  apply ae_map_iff (measurable_roll p).fst.aemeasurable ?_ |>.mpr
  · filter_upwards [ae_seed] with u hu
    exact ⟨(roll_clean hp hu.1 hu.2).1,total (p,u,1/2)⟩
  · simp only [fuel,Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurable_fst meas_irr).inter
          ((measurable_snd meas_irr).inter ((measurable_fst.add measurable_snd) meas_irr)))) |>.inter
        (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const)

end PureHeat.Gate
