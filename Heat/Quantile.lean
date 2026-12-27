module

public import Mathlib

/-! A one-dimensional nonnegative compact density and its inverse distribution function. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
open Set (Icc Ioo Ioc)
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

structure Density (f : E → ℝ) : Prop where
  cont : Continuous f
  nn : ∀ x, 0 ≤ f x
  compact : HasCompactSupport f
  shape : Convex ℝ {x | 0 < f x}

variable {f g h : ℝ → ℝ} {a b u v : ℝ}

def cum (f : ℝ → ℝ) (a x : ℝ) := ∫ z in a..x, f z

theorem Density.der (hf : Density f) (a x : ℝ) :
    HasDerivAt (cum f a) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.cont.intervalIntegrable ..)
    hf.cont.stronglyMeasurable.stronglyMeasurableAtFilter hf.cont.continuousAt

theorem Density.mono (hf : Density f) (a : ℝ) : Monotone (cum f a) :=
  monotone_of_deriv_nonneg (fun x => (hf.der a x).differentiableAt)
    (fun x => by rw [(hf.der a x).deriv];exact hf.nn x)

theorem Density.jump (hf : Density f) (a u v : ℝ) :
    cum f a v - cum f a u = ∫ x in u..v, f x := by
  rw [sub_eq_iff_eq_add',cum,cum]
  exact (intervalIntegral.integral_add_adjacent_intervals (hf.cont.intervalIntegrable ..)
    (hf.cont.intervalIntegrable ..)).symm

theorem Density.strict (hf : Density f) (a : ℝ) (lt : u < v)
    (h : 0 < f u ∨ 0 < f v) : cum f a u < cum f a v := by
  rw [← sub_pos,hf.jump]
  refine intervalIntegral.integral_pos lt hf.cont.continuousOn (fun x _ => hf.nn x) ?_
  rcases h with h|h
  · exact ⟨u,⟨le_rfl,lt.le⟩,h⟩
  · exact ⟨v,⟨lt.le,le_rfl⟩,h⟩

theorem Density.witness (hf : Density f) (h : cum f a u < cum f a v) :
    ∃ x ∈ Icc u v, 0 < f x := by
  have p : u ≤ v := le_of_not_gt (fun q => h.not_ge (hf.mono a q.le))
  rw [← sub_pos,hf.jump] at h
  by_contra! k
  have e : Set.EqOn f (fun _ => 0) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le p]
    exact fun x hx => le_antisymm (k x hx) (hf.nn x)
  rw [intervalIntegral.integral_congr e] at h
  simp at h

theorem Density.inner (hf : Density f) (p : cum f a a < cum f a u)
    (q : cum f a u < cum f a b) : 0 < f u := by
  obtain ⟨x,hx,k⟩ := hf.witness p
  obtain ⟨y,hy,r⟩ := hf.witness q
  exact hf.shape.ordConnected.out (x:=x) k (y:=y) r ⟨hx.2,hy.1⟩

def mass (f : ℝ → ℝ) := ∫ x, f x

theorem Density.span (hf : Density f) : ∃ a b, a ≤ b ∧ cum f a b = mass f := by
  obtain ⟨x,hx⟩ := hf.compact.isCompact.bddBelow
  obtain ⟨y,hy⟩ := hf.compact.isCompact.bddAbove
  have p : x-1 ≤ max y x := by linarith [le_max_right y x]
  refine ⟨x-1,max y x,p,?_⟩
  rw [cum,intervalIntegral.integral_of_le p]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  by_contra k
  have s := subset_tsupport f (show z ∈ Function.support f from k)
  exact hz ⟨by linarith [hx s],(hy s).trans (le_max_left ..)⟩

def inv (f : ℝ → ℝ) (a : ℝ) := Function.invFun (cum f a)

theorem Density.cdf (hf : Density f) (hab : a ≤ b) (h : cum f a b = mass f)
    (k : u ∈ Ioo 0 (mass f)) : cum f a (inv f a u) = u := by
  have c : Continuous (cum f a) := continuous_iff_continuousAt.mpr fun x =>
    (hf.der a x).continuousAt
  have s : u ∈ Icc (cum f a a) (cum f a b) := by
    rw [h,show cum f a a = 0 by simp [cum]]
    exact ⟨k.1.le,k.2.le⟩
  obtain ⟨x,_,e⟩ := intermediate_value_Icc hab c.continuousOn s
  exact Function.invFun_eq ⟨x,e⟩

theorem Density.quant_pos (hf : Density f) (hab : a ≤ b) (h : cum f a b = mass f)
    (k : u ∈ Ioo 0 (mass f)) : 0 < f (inv f a u) := by
  apply hf.inner (a:=a) (b:=b)
  · rw [hf.cdf hab h k];simpa [cum] using k.1
  · rw [hf.cdf hab h k,h];exact k.2


theorem Density.inv_der (hf : Density f) (hab : a ≤ b) (h : cum f a b = mass f)
    (k : u ∈ Ioo 0 (mass f)) : HasDerivAt (inv f a) (f (inv f a u))⁻¹ u := by
  have p := hf.quant_pos hab h k
  have c : ∀ᶠ v in 𝓝 u, cum f a (inv f a v) = v :=
    (isOpen_Ioo.eventually_mem k).mono (fun _ kv => hf.cdf hab h kv)
  refine HasDerivAt.of_local_left_inverse ?_ (hf.der a _) p.ne' c
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have r := hf.strict a hx (Or.inr p)
    rw [hf.cdf hab h k] at r
    filter_upwards [c,lt_mem_nhds r] with v e w
    exact lt_of_not_ge fun z => (not_lt_of_ge (hf.mono a z))
      (by rw [e];exact w)
  · intro x hx
    have r := hf.strict a hx (Or.inl p)
    rw [hf.cdf hab h k] at r
    filter_upwards [c,gt_mem_nhds r] with v e w
    exact lt_of_not_ge fun z => (hf.mono a z).not_gt (by rw [e];exact w)

def takeAt (f : ℝ → ℝ) (a t : ℝ) := inv f a (t * mass f)

theorem Density.quant (hf : Density f) (p : 0 < mass f) (hab : a ≤ b)
    (h : cum f a b = mass f) {t : ℝ} (k : t ∈ Ioo (0:ℝ) 1) :
    0 < f (takeAt f a t) ∧ HasDerivAt (takeAt f a) (mass f / f (takeAt f a t)) t := by
  have q : t * mass f ∈ Ioo 0 (mass f) :=
    ⟨mul_pos k.1 p,mul_lt_of_lt_one_left p k.2⟩
  refine ⟨hf.quant_pos hab h q,?_⟩
  have e := (hf.inv_der hab h q).comp t ((hasDerivAt_id' t).mul_const (mass f))
  rw [one_mul,mul_comm,← div_eq_mul_inv] at e
  exact e


theorem Density.mass_nn (hf : Density f) : 0 ≤ mass f := integral_nonneg hf.nn

theorem Density.osc (hf : Density f) (a x y : ℝ) :
    cum f a y - cum f a x ≤ mass f := by
  rcases le_total x y with h|h
  · rw [hf.jump,intervalIntegral.integral_of_le h]
    exact setIntegral_le_integral (hf.cont.integrable_of_hasCompactSupport hf.compact)
      (ae_of_all _ hf.nn)
  · exact (sub_nonpos.mpr (hf.mono a h)).trans hf.mass_nn

end PureHeat.PL
