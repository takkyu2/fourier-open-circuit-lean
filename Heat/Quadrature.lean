module

public import Heat.Tiles

/-! Convergence of the spatial Riemann sum with the Euclidean Lebesgue normalization. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Classical
variable {d : ℕ} {D R B ε : ℝ} {x : Space d} {i j : Sites d}

variable {f : Space d → ℝ}

theorem tile_formula (r : 1 ≤ R) (hD : 0 ≤ D) (h : SupportedIn f D) (hf : Integrable f) :
    (∫ x, f x) = ∑ i ∈ windowSites d (D*R), ∫ x in tile R i, f x := by
  rw [← integral_biUnion_finset _ (fun i _ => tile_meas R i)
    (tile_disjoint (by linarith : 0 < R)) (fun _ _ => hf.integrableOn)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hn
  by_contra hx
  exact hn (Set.mem_iUnion.mpr ⟨floorSite R x,Set.mem_iUnion.mpr
    ⟨floor_window r hD (h x hx),(tile_exact (by linarith : 0 < R)).mpr rfl⟩⟩)

theorem tile_error (r : 0 < R) (hf : Integrable f)
    (h : ∀ x ∈ tile R i, |f (position R i)-f x| ≤ ε) :
    |(1/R)^d*f (position R i) - ∫ x in tile R i, f x| ≤ ε*(1/R)^d := by
  have g : (∫ _ in tile R i, f (position R i)) = (1/R)^d*f (position R i) := by
    rw [setIntegral_const,tile_real r,smul_eq_mul]
  have a : IntegrableOn (fun _ => f (position R i)) (tile R i) :=
    integrableOn_const (tile_finite R i).ne
  rw [← g,← integral_sub a hf.integrableOn,← Real.norm_eq_abs]
  have z := norm_setIntegral_le_of_norm_le_const (f:=fun x => f (position R i)-f x)
    (C:=ε) (tile_finite R i) (fun x hx => by rw [Real.norm_eq_abs];exact h x hx)
  rwa [tile_real r] at z

theorem scaled_count (d : ℕ) (h : 0 ≤ D) (r : 1 ≤ R) :
    ((windowSites d (D*R)).card:ℝ) * (1/R)^d ≤ countBound d D := by
  have s : 0 < R := by linarith
  refine (mul_le_mul_of_nonneg_right (count_sites d h r) (by positivity : 0 ≤ (1/R)^d)).trans_eq ?_
  rw [mul_assoc,← mul_pow,mul_one_div_cancel s.ne',one_pow,mul_one]

def riemann (D R : ℝ) (f : Space d → ℝ) :=
  (1/R)^d * ∑ i ∈ windowSites d (D*R), f (position R i)

theorem space_sum (hf : Continuous f) (hc : HasCompactSupport f)
    (hD : 0 ≤ D) (h : SupportedIn f D) :
    Tendsto (fun R => riemann D R f) atTop (𝓝 (∫ x, f x)) := by
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hc
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have p := countBound_pos d hD
  let η := (ε/2)/countBound d D
  have z : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,g⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hf) η z
  have a : Tendsto (fun R : ℝ => Real.sqrt d/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [a.eventually (gt_mem_nhds hδ),eventually_ge_atTop 1] with R hr r
  have r' : 0 < R := by linarith
  have b (i : Sites d) (x : Space d) (hx : x ∈ tile R i) :
      |f (position R i) - f x| ≤ η := by
    rw [← Real.dist_eq];exact (g ((tile_dist r' hx).trans_lt hr)).le
  rw [Real.dist_eq,riemann,tile_formula r hD h hi,mul_sum,← sum_sub_distrib]
  apply lt_of_le_of_lt ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
    tile_error r' hi (b i)))
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (scaled_count d hD r) z.le)
  unfold η; rw [div_mul_cancel₀ _ p.ne'];linarith

end PureHeat.Lattice
