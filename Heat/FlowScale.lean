module

public import Heat.Simultaneous

/-! Space and time scaling of the integrated physical current. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

theorem continuum_cont (hT : SlopeBound T K) (ht : 0 ≤ τ) (j : Fin d) :
    Continuous (continuum T τ j) := ((continuous_Vgrad hT ht j).div_const _).neg

theorem continuum_bound (hT : SlopeBound T K) (ht : 0 ≤ τ)
    (j : Fin d) (x : Space d) :
    |continuum T τ j x| ≤ (K*τ)/2 := by
  rw [continuum,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← Real.norm_eq_abs,Vgrad,intervalIntegral.integral_of_le ht]
  have a := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun s => gradT T x s j)
    (s:=Set.Ioc (0:ℝ) τ) (C:=K) measure_Ioc_lt_top (fun s hs => grad_bound hT hs.1 x j)
  rwa [Real.volume_real_Ioc_of_le ht,sub_zero] at a

def shortFlow (b : Moves X d) (a : X → ℝ) (τ R : ℝ) (e : Links X d) (z : PhaseSpace X d) :=
  (1/R)*through b a (R^2*τ) e z

variable [Fintype X] {I : Type*} {P : X → ℝ}

theorem short_lp (hd : dimensions d) (ha : short b a) (g : Range P m U)
    (r : ReadTime (R^2*τ)) (e : Links X d) :
    MemLp (shortFlow b a τ R e) 2 (conditional U P b a) :=
  (through_L2 hd ha g r e).const_mul _

def flowCost (m U τ : ℝ) := 4*Gibbs.budget m U*(τ+13)

theorem short_var (hd : dimensions d) (ha : short b a) (g : Range P m U)
    (r : ReadTime (R^2*τ)) (hr : 1 ≤ R)
    {S : Finset I} {p : I → Links X d} (hp : Set.InjOn p ↑S) (c : I → ℝ) :
    var (conditional U P b a) (fun z => ∑ i ∈ S, c i * shortFlow b a τ R (p i) z) ≤
      flowCost m U τ * ∑ i ∈ S, c i ^2 := by
  have hr' : 0 < R := by linarith
  have v := group_flow hd ha g r hp c
  have eq (z) : ∑ i ∈ S, c i * shortFlow b a τ R (p i) z =
      (1/R)*∑ i ∈ S, c i * through b a (R^2*τ) (p i) z := by
    rw [mul_sum];exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [eq]
  rw [var_scale]
  refine (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [flowCost,mul_comm ((1/R)^2),mul_assoc (4*Gibbs.budget m U)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (budget_nonneg g))
  field_simp
  nlinarith

theorem flowCost_nn (g : Range T m U) (ht : 0 ≤ τ) : 0 ≤ flowCost m U τ :=
  mul_nonneg (mul_nonneg (by norm_num) (budget_nonneg g)) (by linarith)

theorem short_avg [NeZero d] (hd : dimensions d) (g : Range T m U)
    {A : ℝ → Temperature d} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ {a}, short (geometry l) a →
      ∀ {x}, Boxed (D*R) x → ∀ j,
        |avg (preparation l R U (A R) a) (shortFlow (geometry l) a τ R (reduce l x,j,true)) -
          continuum T τ j (position R x)| ≤ ε := by
  filter_upwards [current_mean hd g qA hT hk ht D he] with R hr
  filter_upwards [hr] with l hl a ha x hx j
  unfold shortFlow
  rw [avg_scale,one_div,inv_mul_eq_div,continuum,sub_neg_eq_add]
  exact hl ha hx j

end PureHeat.Lattice
