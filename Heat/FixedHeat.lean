module

public import Heat.Pointwise
public import Heat.StructureFactor

/-! Unique thermodynamic limit at each nonnegative microscopic lag and fixed spatial scale. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply

open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {p : Bool} {j : Port X} {L D : ℤ}

open PL

omit [NeZero d] in
theorem exact_profile (ψ : Temperature d) (R : ℝ) :
    Exact (fun l => pull (reduce l) (data l ψ R)) (fun i => sampled ψ R i.2) := by
  rintro ⟨p,i⟩
  let B := ∑ j, |(i j:ℝ)|
  have y : Boxed B i := fun j =>
    single_le_sum (f:=fun j => |(i j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)
  filter_upwards [eventually_wide d B] with l h
  exact h.profile_eq y _ _

theorem spin_limit (hd : dimensions d) (ht : 0 < T)
    (hy : 0 ≤ t) (ψ : Temperature d) (R : ℝ) (s : Bool) :
    ∃ y, Tendsto (fun l : Size d => ∫ a, spinSum l T R t ψ s a ∂angles l) (volumes d) (𝓝 y) := by
  obtain ⟨n,q⟩ := exists_nat_gt ((t+2*eps)/step)
  have k := ((div_lt_iff₀ step_pos).mp q).le
  obtain ⟨y,p⟩ := absolute_limit _ (read_continuous (axes d) (fun i => sampled ψ R i.2) t n (s,0))
  refine ⟨y,p.congr' ?_⟩
  filter_upwards [(exact_profile ψ R).read t n (s,0)] with l w
  apply integral_congr_ae
  filter_upwards [root_range l] with a ha
  rw [← w _,read_project (covers l),spinSum,marked hd a.2 ht hy _ k _ ha]
  simp [projectPort,root_site]

theorem fixed_trial (hd : dimensions d) (ht : 0 < T)
    (hy : 0 ≤ t) (ψ : Temperature d) (R : ℝ) :
    ∃ y, Tendsto (fun l : Size d => against l T R t ψ) (volumes d) (𝓝 y) := by
  choose y p using spin_limit hd ht hy ψ R
  refine ⟨∑ s, y s,?_⟩
  simp_rw [spin_eq hd ht]
  exact tendsto_finsetSum _ fun s _ => p s

theorem spectrum_at (hd : dimensions d) (ht : 0 < T)
    (hy : 0 ≤ t) (R : ℝ) (k : Space d) :
    Tendsto (fun l => spectrum l T R t k) (volumes d) (𝓝 (bulkHeat T R t k)) := by
  obtain ⟨x,p⟩ := fixed_trial hd ht hy (cosine k) R
  obtain ⟨y,q⟩ := fixed_trial hd ht hy (sine k) R
  have u : Tendsto (fun l => spectrum l T R t k) (volumes d) (𝓝 ((x:ℂ)+(-y:ℝ)*Complex.I)) := by
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp p).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp q.neg).mul_const Complex.I)).congr'
      (Eventually.of_forall fun l => ?_)
    simp only [Function.comp_apply,← (spectrum_parts ..).1,← (spectrum_parts ..).2,
      Complex.re_add_im]
  rwa [bulkHeat,u.limUnder_eq]

theorem iterated_diffusion (hd : dimensions d) (ht : 0 < T)
    {τ : ℝ} (hy : 0 ≤ τ) (k : Space d) :
    Tendsto (fun R => bulkHeat T R (R^2*τ) k) atTop (𝓝 (↑(2*Real.exp (-(‖k‖^2*τ/4))):ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [heat_kernel hd ht hy k (half_pos he)] with R hr
  rw [dist_eq_norm]
  exact (le_of_tendsto
    ((spectrum_at hd ht (mul_nonneg (sq_nonneg R) hy) R k).sub_const _).norm hr).trans_lt
      (half_lt_self he)

end PureHeat.Reply
