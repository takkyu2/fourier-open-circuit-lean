module

public import Heat.Senses

/-! The uniform norm controls fluctuation variance before the volume limit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {F G : C(Reading J, ℝ)}

theorem cell_meas (F : C(Reading J, ℝ)) (i : SitesOf l) : Measurable (cellRead J F l i) :=
  F.continuous.measurable.comp (meas_view _ _)

theorem cell_int (ht : 0 < T) (F : C(Reading J, ℝ)) (i : SitesOf l) (z : Env l) :
    Integrable (fiber (cellRead J F l i) z) (law T l) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  exact Integrable.of_bound ((cell_meas F i).comp (measurable_const.prodMk
    measurable_id)).aestronglyMeasurable ‖F‖ (ae_of_all _ fun x => F.norm_coe_le_norm _)

theorem centered_cell (ht : 0 < T) (h : ∀ x, |F x| ≤ B) (l : Size d) :
    Cent T (2*B) J (fluct T (cellRead J F) l) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  constructor
  · intro i
    exact (cell_meas F i).sub
      (((cell_meas F i).stronglyMeasurable.integral_prod_right' (ν:=law T l)).measurable.comp
        measurable_fst)
  · intro i x _
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    refine add_le_add (h _) ?_
    rw [← Real.norm_eq_abs]
    simpa using (norm_integral_le_of_norm_le_const (μ:=law T l)
      (f:=fun y => cellRead J F l i (x.1,y))
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (h _)))
  · intro z i
    simp only [fluct]
    have a := cell_int ht F i z
    unfold fiber at a
    rw [integral_sub a (integrable_const _)]
    simp
  · intro z i x y p q
    exact congrArg (· - _) (cell_reads F i z x y p q)


def windowMap (ht : 0 < T) (J : Finset (Sites d)) :
    C(Reading J, ℝ) →ₗ[ℝ] Family d where
  toFun := cylinder T J
  map_add' F G := by
    funext l x
    simp only [cylinder,Pi.add_apply,total,totalOf]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [fluct,cellRead,ContinuousMap.add_apply]
    have a := cell_int ht F i x.1
    have b := cell_int ht G i x.1
    unfold fiber cellRead at a b
    rw [integral_add a b]; ring
  map_smul' c F := by
    funext l x
    simp only [cylinder,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,total,totalOf]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [fluct,cellRead,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,mul_sub]

theorem sq_cylinder (ht : 0 < T) (F : C(Reading J, ℝ)) (l : Size d) :
    Square T (cylinder T J F l) :=
  (centered_cell ht (fun x => (Real.norm_eq_abs _).symm.trans_le
    (F.norm_coe_le_norm x)) l).sq ht

theorem read_error (ht : 0 < T) (h : ∀ x, |F x - G x| ≤ ε) (l : Size d) :
    sqV T (fun x => cylinder T J F l x - cylinder T J G l x) ≤
      (↑(J.card * J.card:ℕ):ℝ) * (2*ε)^2 := by
  change sqV T (((windowMap ht J) F - (windowMap ht J) G) l) ≤ _
  rw [← map_sub]
  exact (centered_cell (F:=F-G) ht h l).bound ht

end PureHeat.Charges
