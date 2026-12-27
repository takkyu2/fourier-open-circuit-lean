module

public import Heat.Modulus

/-! Volume before transform: existence of local-in-lag thermodynamic clusters and a unique DC on all of them. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Band Process

theorem compact_lags (F : ℕ → ℝ → ℝ) (M L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ n x, |F n x| ≤ M)
    (hc : ∀ n x y, |x-y| ≤ eps → |F n x - F n y| ≤ L * |x-y|) :
    ∃ C : ℝ → ℝ, ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ x, Tendsto (fun n => F (p n) x) atTop (𝓝 (C x)) := by
  let s := {f : ℚ → ℝ | ∀ i, f i ∈ Set.Icc (-M) M}
  have k : IsCompact s := isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨g,_,p,hp,h⟩ := k.tendsto_subseq (x := fun n (q : ℚ) => F n q)
    (fun n i => abs_le.mp (hb n i))
  have e (x : ℝ) : ∃ z, Tendsto (fun n => F (p n) x) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro δ hd
    have a : 0 < min eps (δ/(4*(L+1))) := lt_min eps_pos (by positivity)
    obtain ⟨q,hq⟩ := exists_rat_near x a
    have b (n) : |F n x - F n q| ≤ δ/4 := by
      refine (hc n x q (hq.le.trans (min_le_left _ _))).trans ?_
      have hq' := (lt_div_iff₀ (by positivity : 0 < 4*(L+1))).mp (hq.trans_le (min_le_right _ _))
      linarith [abs_nonneg (x-(q:ℝ))]
    have ht := tendsto_pi_nhds.mp h q
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (δ/4) (by positivity))
    have l (n) (hn : N ≤ n) : |F (p n) q - g q| < δ/4 := by
      rw [← Real.dist_eq]; exact hN n hn
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [abs_le.mp (b (p n)),abs_le.mp (b (p m)),
      abs_lt.mp (l n hn),abs_lt.mp (l m hm)]
  choose C hC using e
  exact ⟨C,p,hp,hC⟩

theorem transform_limit {F : ℕ → ℝ → ℝ} {C : ℝ → ℝ} {M s : ℝ} (hs : 0 < s)
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n x, |F n x| ≤ M)
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (C x))) :
    Tendsto (fun n => lap s (F n)) atTop (𝓝 (lap s C)) := by
  unfold lap
  refine tendsto_integral_filter_of_dominated_convergence (fun x => damp s x * M)
    (Eventually.of_forall fun n => (show Measurable (fun x => damp s x * F n x)
      by unfold damp;fun_prop).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun x => ?_)
    ((damp_int hs).mul_const _) (ae_of_all _ fun x => tendsto_const_nhds.mul (h x))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _)]
  exact mul_le_mul_of_nonneg_left (hb n x) (damp_pos _ _).le

namespace Lattice

variable {d : ℕ} {T : ℝ} {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  (b : ∀ n, Moves (X n) d) (ν : ∀ n, Measure (Heights (b n))) [∀ n, IsProbabilityMeasure (ν n)]

def cluster (F : ℕ → ℝ → ℝ) (C : ℝ → ℝ) (p : ℕ → ℕ) : Prop :=
  StrictMono p ∧ ∀ x, Tendsto (fun n => F (p n) x) atTop (𝓝 (C x))

theorem volume_exists (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) :
    ∃ C p, cluster (fun n => averaged T (b n) (ν n) h) C p := by
  obtain ⟨B,bp,hb⟩ := g_bound
  obtain ⟨L,hl,hc⟩ := smoothBound
  exact compact_lags _ (B^2*normSq h) (B*L*normSq h)
    (mul_nonneg (by positivity) (normSq_pos _))
    (fun n => av_bound (ν n) hd ht h hb)
    (fun n _ _ => av_modulus (ν n) hd ht hl hc bp hb h)

theorem volume_transform (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    {C : ℝ → ℝ} {p : ℕ → ℕ} (hc : cluster (fun n => averaged T (b n) (ν n) h) C p)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => ∫ a, openK T (b (p n)) a.1 h s ∂ν (p n)) atTop (𝓝 (lap s C)) := by
  obtain ⟨B,_,hb⟩ := g_bound
  have q := transform_limit hs (fun n => av_meas (ν (p n)) hd ht h)
    (fun n => av_bound (ν (p n)) hd ht h hb) hc.2
  simp_rw [fun n => (av_lap (ν (p n)) hd ht h hs).2] at q
  exact q

theorem volume_rate (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    {C : ℝ → ℝ} {p : ℕ → ℕ} (hc : cluster (fun n => averaged T (b n) (ν n) h) C p)
    {s : ℝ} (hs : 0 < s) (hk : s ≤ 1) :
    |lap s C - normSq h / 2| ≤ 35 * Real.sqrt s * normSq h / 2 := by
  obtain ⟨B,_,hb⟩ := g_bound
  have q := transform_limit hs (fun n => av_meas (ν (p n)) hd ht h)
    (fun n => av_bound (ν (p n)) hd ht h hb) hc.2
  exact le_of_tendsto ((q.sub_const (normSq h / 2)).abs)
    (Eventually.of_forall fun n => av_rate (ν (p n)) hd ht h hs hk)

theorem volume_dc (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    {C : ℝ → ℝ} {p : ℕ → ℕ} (hc : cluster (fun n => averaged T (b n) (ν n) h) C p) :
    Tendsto (fun s => lap s C) (𝓝[>] 0) (𝓝 (normSq h/2)) ∧
    Tendsto (fun s => s * lap s C) (𝓝[>] 0) (𝓝 0) :=
  dc_of_rate h (fun _ => volume_rate b ν hd ht h hc)

end Lattice

end PureHeat
