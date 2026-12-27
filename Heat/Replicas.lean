module

public import Heat.Shared

/-! Product Lebesgue measures and additive probes on independent copies. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Classical
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem uncurry_mp (Y X : Type*) [Fintype Y] [Fintype X] :
    MeasurePreserving (MeasurableEquiv.curry Y X ℝ).symm volume volume := by
  refine ⟨(MeasurableEquiv.curry Y X ℝ).symm.measurable,Eq.symm (Measure.pi_eq ?_)⟩
  intro s h
  have e : (MeasurableEquiv.curry Y X ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun y => Set.univ.pi fun x => s (y,x)) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Prod.forall]
    rfl
  rw [MeasurableEquiv.map_apply,e,Fintype.prod_prod_type]
  simp only [volume_pi,Measure.pi_pi]

def replica (Y : Type*) [Fintype Y] (w : (X → ℝ) → ℝ) (x : Y × X → ℝ) :=
  ∏ i, w (fun j => x (i,j))

def joint (Y : Type*) [Fintype Y] (f : (X → ℝ) → ℝ) (x : Y × X → ℝ) :=
  ∑ i, f (fun j => x (i,j))

def pick (i : Y) (f : (X → ℝ) → ℝ) (x : Y × X → ℝ) := f (fun j => x (i,j))

omit [Fintype X] [Fintype Y] in
theorem pick_cont {f : (X → ℝ) → ℝ} (k : Continuous f) (i : Y) :
    Continuous (pick i f) := k.comp (continuous_pi fun j => continuous_apply (i,j))

theorem replica_integral (Y : Type*) [Fintype Y] (w : (X → ℝ) → ℝ) :
    Z (replica Y w) = ∏ _ : Y, Z w := by
  rw [Z,← (uncurry_mp Y X).integral_comp']
  exact integral_fintype_prod_volume_eq_prod (E:=fun _ : Y => X → ℝ) fun _ => w

theorem pick_int {w : (X → ℝ) → ℝ} (h : Law w) (f : (X → ℝ) → ℝ) (i : Y) :
    (∫ x, replica Y w x * pick i f x) = Z (replica Y w) * mean w f := by
  let a (j : Y) (x : X → ℝ) := w x * (if j = i then f x else 1)
  have q (j : Y) : (∫ x, a j x) = Z w * (if j = i then mean w f else 1) := by
    by_cases r : j = i
    · simpa only [a,r,ite_true] using integral_mean h f
    · simp [a,r,Z]
  rw [← (uncurry_mp Y X).integral_comp',replica_integral]
  have e (x : Y → X → ℝ) :
      replica Y w ((MeasurableEquiv.curry Y X ℝ).symm x) *
        pick i f ((MeasurableEquiv.curry Y X ℝ).symm x) = ∏ j, a j (x j) := by
    simp only [a,prod_mul_distrib,Fintype.prod_ite_eq']
    rfl
  simp only [e,integral_fintype_prod_volume_eq_prod,q,prod_mul_distrib,Fintype.prod_ite_eq']

theorem joint_mean {w f : (X → ℝ) → ℝ} (h : Law w) (q : Law (replica Y w))
    (k : Continuous f) :
    mean (replica Y w) (joint Y f) = Fintype.card Y * mean w f := by
  rw [mean,div_eq_iff q.pos.ne']
  have l (i : Y) (_ : i ∈ univ) := den_mul q.toDensity (pick_cont k i)
  change (∫ x, replica Y w x * ∑ i : Y, pick i f x) = _
  simp only [mul_sum,integral_finsetSum univ l,pick_int h,sum_const,card_univ,nsmul_eq_mul]
  ring

end PureHeat.PL
