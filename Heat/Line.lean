module

public import Heat.PhysicalFlux

/-! One-dimensional coboundary identity for the actual time-integrated current. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {b : Moves X 1} {a : X → ℝ} {t R m U τ K D ε : ℝ}
  {l : Size 1} {x : Sites 1} {N : ℕ}

theorem one_dim : dimensions 1 := .inl rfl

theorem balance_one (ha : short b a) (t : ℝ) (i : X) (z : PhaseSpace X 1) :
    through b a t (link i) z - through b a t (link (b 0 i)) z =
      heatAt b a t (b 0 i) z - heatAt b a 0 (b 0 i) z := by
  have h := ha.spacing one_dim
  have r (i : X) : Continuous (fun v => current (wiring b) (phase 1 a) (link i) v (arrive b a v z)) :=
    current_cont h _ _ _
  have p (v : ℝ) := cell_rate b a (b 0 i) v (arrive b a v z)
  simp only [Fin.sum_univ_one,Equiv.symm_apply_apply,bond] at p
  unfold heatAt cell through
  rw [← intervalIntegral.integral_sub ((r i).intervalIntegrable ..) ((r (b 0 i)).intervalIntegrable ..)]
  unfold link
  simp_rw [← p]
  unfold arrive
  rw [intervalIntegral.integral_add ((rate_cont one_dim ha false _ _ z).intervalIntegrable ..)
    ((rate_cont one_dim ha true _ _ z).intervalIntegrable ..),integral_rate one_dim ha,
    integral_rate one_dim ha]
  ring

theorem line_sum (q E F : ℕ → ℝ) (h : ∀ i, q i - q (i+1) = E i - F i) (N : ℕ) :
    (N:ℝ) * q 0 = (∑ i ∈ range N, q (i+1)) + (∑ i ∈ range N, ((N:ℝ)-i)*E i) -
      ∑ i ∈ range N, ((N:ℝ)-i)*F i := by
  let p := fun i : ℕ => ((N:ℝ)-i)*q i
  have t := sum_range_sub' p N
  simp only [p,sub_self,zero_mul,Nat.cast_zero,sub_zero] at t
  rw [← t,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  linarith [congrArg (fun r => ((N:ℝ)-i)*r) (h i)]

theorem test_square (N : ℕ) :
    ∑ i ∈ range N, ((N:ℝ)-i)^2 ≤ (N:ℝ)^3 := by
  refine (sum_le_sum (s:=range N) (g:=fun _ => (N:ℝ)^2) (fun i hi => ?_)).trans_eq ?_
  · have e : (i:ℝ) < N := by exact_mod_cast mem_range.mp hi
    exact pow_le_pow_left₀ (sub_nonneg.mpr e.le) (sub_le_self _ (Nat.cast_nonneg _)) _
  · rw [sum_const,card_range,nsmul_eq_mul];ring

def line (x : Sites 1) (i : ℕ) : Sites 1 := fun j => x j + i

@[simp] theorem line_zero (x : Sites 1) : line x 0 = x := by ext;simp [line]

theorem line_succ (x : Sites 1) (i : ℕ) :
    line x (i+1) = axes 1 0 (line x i) := by
  ext j;fin_cases j;simp [line,axes,add_assoc]

def row (l : Size 1) (x : Sites 1) (i : ℕ) := reduce l (line x i)
def strip (l : Size 1) (x : Sites 1) (i : ℕ) := row l x (i+1)

theorem strip_inj (h : Wide l (D+N)) (hx : Boxed D x) :
    Set.InjOn (strip l x) ↑(range N) := by
  have h₁ (i) (hi : i ∈ range N) : Boxed (D+N) (line x (i+1)) := by
    intro j
    have b : ((i+1:ℕ):ℝ) ≤ N := by exact_mod_cast mem_range.mp hi
    unfold line; rw [Int.cast_add,Int.cast_natCast]
    refine (abs_add_le _ _).trans (add_le_add (hx j) ?_)
    rwa [abs_of_nonneg (Nat.cast_nonneg _)]
  intro i hi j hj e
  have f := h.inj (h₁ i hi) (h₁ j hj) e
  have p := congrFun f 0
  simpa [line] using p

theorem local_balance (a : SitesOf l → ℝ) (ha : short (geometry l) a)
    (x : Sites 1) (N : ℕ) (t : ℝ) (z : PhaseSpace (SitesOf l) 1) :
    (N:ℝ) * through (geometry l) a t (link (reduce l x)) z =
      (∑ i ∈ range N, through (geometry l) a t (link (strip l x i)) z) +
      (∑ i ∈ range N, ((N:ℝ)-i)*heatAt (geometry l) a t (strip l x i) z) -
       ∑ i ∈ range N, ((N:ℝ)-i)*heatAt (geometry l) a 0 (strip l x i) z := by
  have eq (i) : row l x (i+1) = geometry l 0 (row l x i) := by
    rw [row,line_succ,covers]; rfl
  have h := line_sum (fun i => through (geometry l) a t (link (row l x i)) z)
    (fun i => heatAt (geometry l) a t (strip l x i) z)
    (fun i => heatAt (geometry l) a 0 (strip l x i) z) (fun i => by
      simp only [strip,eq];exact balance_one ha t _ z) N
  simpa only [strip,row,line_zero] using h

variable {c : SitesOf l → ℝ} {P : SitesOf l → ℝ}

theorem line_variance (ha : short (geometry l) c) (g : Range P m U) (ht : ReadTime t)
    (h : Wide l (D+N)) (hx : Boxed D x) :
    (N:ℝ)^2 * var (conditional U P (geometry l) c) (through (geometry l) c t (link (reduce l x))) ≤
      16*Gibbs.budget m U * ((t+13)*N + 2*(N:ℝ)^3) := by
  have := conditional_prob one_dim ha g
  have hp := strip_inj h hx
  have hf : Set.InjOn (fun i => link (strip l x i)) ↑(range N) :=
    fun _ hi _ hj e => hp hi hj (congrArg Prod.fst e)
  have b := group_flow one_dim ha g ht hf (fun _ => 1)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at b
  have vl (s : ℝ) (hs : ReadTime s) :=
    group_heat one_dim ha g hs hp (fun i => (N:ℝ)-i)
  have a₁ : MemLp (fun z => ∑ i ∈ range N, through (geometry l) c t (link (strip l x i)) z)
      2 (conditional U P (geometry l) c) :=
    memLp_finsetSum _ fun _ _ => through_L2 one_dim ha g ht _
  have a₂ (s : ℝ) (hs : ReadTime s) :
      MemLp (fun z => ∑ i ∈ range N, ((N:ℝ)-i)*heatAt (geometry l) c s (strip l x i) z)
        2 (conditional U P (geometry l) c) :=
    memLp_finsetSum _ fun i _ => (heat_L2 one_dim ha g hs _).const_mul ((N:ℝ)-i)
  rw [← var_scale]
  simp only [local_balance c ha]
  refine (var_three a₁ (a₂ t ht) (a₂ 0 (.inl rfl))).trans ?_
  linarith [vl t ht,vl 0 (.inl rfl),mul_le_mul_of_nonneg_left (test_square N) (budget_nonneg g)]

theorem length_control (h : 1 ≤ R) :
    R ≤ (⌈R⌉₊:ℝ) ∧ (⌈R⌉₊:ℝ) ≤ 2*R := by
  exact ⟨Nat.le_ceil R,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R)]⟩

theorem line_scaling {C V : ℝ} (hc : 0 ≤ C) (hr : 1 ≤ R)
    (hn : R ≤ N) (hu : (N:ℝ) ≤ 2*R) (ht : 0 ≤ τ)
    (h : (N:ℝ)^2 * V ≤ 16*C*((R^2*τ+13)*N+2*(N:ℝ)^3)) :
    (1/R)^2 * V ≤ (16*C*(τ+21))/R := by
  have r : 0 < R := by linarith
  have n : 0 < (N:ℝ) := r.trans_le hn
  have k : (R^2*τ+13)*N + 2*(N:ℝ)^3 ≤ (τ+21)*R^2*N := by
    have l : R^2*τ+13+2*(N:ℝ)^2 ≤ (τ+21)*R^2 := by
      nlinarith [pow_le_pow_left₀ n.le hu 2]
    linarith [mul_le_mul_of_nonneg_right l n.le]
  have f := h.trans (mul_le_mul_of_nonneg_left k (by positivity))
  refine le_trans (b:=16*C*(τ+21)/(N:ℝ)) ?_
    (div_le_div_of_nonneg_left (by positivity) r hn)
  field_simp
  apply le_of_mul_le_mul_left _ n
  linarith

end PureHeat.Lattice
