module

public import Heat.LagIntegral
public import Heat.BulkDC
public import Heat.Susceptibility

/-! A uniform endpoint estimate for the full ordered tensor. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply

open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

def weight (x : Fin d → ℝ) := ∑ j, |x j|

theorem read_cont {Z : Type*} [TopologicalSpace Z] {a : Z → Sites d → ℝ} {t : Z → ℝ}
    (ha : Continuous a) (ht : Continuous t) (x h : Fin d → ℝ) (n : ℕ) :
    Continuous (fun z => readKernel x h (t z) n (a z)) :=
  continuous_finsetSum _ fun _ _ => local_continuous ha ht _ x h n _

theorem read_estimate {α : Sites d → ℝ} {R : ℕ} (hd : dimensions d)
    (ha : short (axes d) α) (hh : ∀ j, |h j| ≤ H) (hR : 0 < R)
    (hr : 4*(R:ℝ)^2+2 ≤ M) (x : Fin d → ℝ) (n : ℕ) :
    |(∫ t in (0:ℝ)..M, readKernel x h t (depthAt R n) α) -
      coefficient x h| ≤ weight x * (H/(2*R)) := by
  unfold readKernel coefficient weight
  rw [intervalIntegral.integral_finsetSum
    (f:=fun p t => localKernel (axes d) x h t (depthAt R n) (0,p) α) (fun p _ =>
    (local_continuous continuous_const continuous_id _ x h _ _).intervalIntegrable _ _),
    Fintype.sum_prod_type,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_bool]
  have z (t) : localKernel (axes d) x h t (depthAt R n) (0,j,false) α = 0 := by
    simp [localKernel,kernel,drive]
  simp only [z,intervalIntegral.integral_zero,add_zero]
  exact integrated_bound hd ha hh hR hr x _ _ n

open PL
variable {R : ℕ}

def valueAt (x h : Fin d → ℝ) (n : ℕ) (l : Size d)
    (t : ℝ) (a : Heights (geometry l)) := readKernel x h t n (environment l a).1

def avAt (x h : Fin d → ℝ) (n : ℕ) (l : Size d) (t : ℝ) :=
  ∫ a, valueAt x h n l t a ∂angles l

theorem lifted_bound (x h : Fin d → ℝ) (n : ℕ) (M : ℝ) :
    ∃ B, ∀ l : Size d, ∀ t ∈ Set.Icc 0 M, ∀ a, ‖valueAt x h n l t a‖ ≤ B := by
  have z : Continuous (fun z : ℝ × Relative d => readKernel x h z.1 n z.2.1) :=
    read_cont (continuous_subtype_val.comp continuous_snd) continuous_fst _ _ _
  obtain ⟨B,p⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (z.continuousOn (s:=Set.Icc 0 M ×ˢ Set.univ))
  exact ⟨B,fun l t ht a => p (t,environment l a) ⟨ht,Set.mem_univ _⟩⟩

theorem value_int (x h : Fin d → ℝ) (n : ℕ) (M : ℝ) (l : Size d) :
    Integrable (Function.uncurry (valueAt x h n l))
      ((volume.restrict (Set.Ioc 0 M)).prod (angles l)) := by
  have z : Continuous (Function.uncurry (valueAt x h n l)) :=
    read_cont (continuous_subtype_val.comp ((environment_cont l).comp continuous_snd))
      continuous_fst _ _ _
  obtain ⟨B,p⟩ := lifted_bound x h n M
  apply Integrable.of_bound z.aestronglyMeasurable B
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem
    (μ:=volume) (measurableSet_Ioc (a:=0) (b:=M)))] with z hz
  exact p l z.1 (Set.Ioc_subset_Icc_self hz) z.2

theorem averaged_estimate {R : ℕ} (hd : dimensions d)
    (hh : ∀ j, |h j| ≤ H) (hR : 0 < R)
    (hr : 4*(R:ℝ)^2+2 ≤ M) (x : Fin d → ℝ) (n : ℕ) (l : Size d) :
    |(∫ t in Set.Ioc 0 M, avAt x h (depthAt R n) l t) -
      coefficient x h| ≤ weight x * (H/(2*R)) := by
  have p : 0 ≤ M := by nlinarith [sq_nonneg (R:ℝ)]
  have z := value_int x h (depthAt R n) M l
  unfold avAt
  rw [integral_integral_swap z]
  apply Response.close_avg z.integral_prod_right
  intro a
  rw [← intervalIntegral.integral_of_le p]
  have q := (covers l).short a.2
  have m : short (axes d) (environment l a).1 := by
    intro j i
    change |a.1 (reduce l (axes d j i)) - a.1 (reduce l 0) -
      (a.1 (reduce l i) - a.1 (reduce l 0))| < _
    rw [sub_sub_sub_cancel_right]
    exact q j i
  exact read_estimate hd m hh hR hr x n

end PureHeat.Reply
