module

public import Heat.Uniform

/-! Exact volumes of half-open Euclidean tiles and lattice point counts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Classical
variable {d : ℕ} {D R B ε : ℝ} {x : Space d} {i j : Sites d}

def windowSites (d : ℕ) (B : ℝ) : Finset (Sites d) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(⌊B⌋₊:ℤ)) (⌊B⌋₊:ℤ))

theorem window_iff (h : 0 ≤ B) : i ∈ windowSites d B ↔ Boxed B i := by
  simp only [windowSites,Fintype.mem_piFinset,mem_Icc,Boxed]
  refine forall_congr' fun k => ?_
  rw [← abs_le]
  have e : |(i k:ℝ)| = ((i k).natAbs:ℝ) := by simp
  rw [e,← Nat.le_floor_iff h]
  rw [← Int.natCast_natAbs,Int.ofNat_le]

def countBound (d : ℕ) (D : ℝ) := (2*D+1)^d

theorem countBound_pos (d : ℕ) (h : 0 ≤ D) : 0 < countBound d D := by
  unfold countBound;positivity

theorem count_sites (d : ℕ) (h : 0 ≤ D) (r : 1 ≤ R) :
    ((windowSites d (D*R)).card:ℝ) ≤ countBound d D * R^d := by
  have l : 0 ≤ D*R := mul_nonneg h (by linarith)
  have q (n : ℕ) : ((n:ℤ)+1-(-n:ℤ)).toNat = 2*n+1 := by omega
  rw [windowSites,Fintype.card_piFinset]
  simp only [prod_const,card_univ,Fintype.card_fin,Int.card_Icc,q,Nat.cast_pow,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,countBound,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le l]) d

def tile (R : ℝ) (i : Sites d) : Set (Space d) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun j => Set.Ico ((i j:ℝ)/R) ((i j + 1:ℝ)/R))

theorem tile_meas (R : ℝ) (i : Sites d) : MeasurableSet (tile R i) :=
  (PiLp.volume_preserving_ofLp (Fin d)).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

theorem tile_volume (R : ℝ) (i : Sites d) :
    volume (tile R i) = ENNReal.ofReal (1/R)^d := by
  let S := fun j => Set.Ico ((i j:ℝ)/R) ((i j + 1:ℝ)/R)
  have hs : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  refine ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hs.nullMeasurableSet).trans ?_
  rw [volume_pi,Measure.pi_pi]
  simp only [S,Real.volume_Ico,show ∀ x : ℝ, (x+1)/R-x/R = 1/R by intro;ring,prod_const,
    card_univ,Fintype.card_fin]

theorem tile_finite (R : ℝ) (i : Sites d) : volume (tile R i) < ⊤ := by
  rw [tile_volume]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem tile_real (r : 0 < R) (i : Sites d) :
    volume.real (tile R i) = (1/R)^d := by
  rw [measureReal_def,tile_volume,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]

theorem tile_mem : x ∈ tile R i ↔ ∀ j, (i j:ℝ)/R ≤ x j ∧ x j < ((i j:ℝ)+1)/R := by
  simp only [tile,Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Ico]

def floorSite (R : ℝ) (x : Space d) : Sites d := fun j => ⌊x j*R⌋

theorem tile_exact (r : 0 < R) : x ∈ tile R i ↔ floorSite R x = i := by
  simp only [tile_mem,funext_iff,floorSite,Int.floor_eq_iff,div_le_iff₀ r,lt_div_iff₀ r]

theorem tile_disjoint (r : 0 < R) {S : Set (Sites d)} : S.PairwiseDisjoint (tile R) := by
  intro i _ j _ h
  exact Set.disjoint_left.mpr fun _ a b => h (((tile_exact r).mp a).symm.trans ((tile_exact r).mp b))


theorem tile_dist (r : 0 < R) (h : x ∈ tile R i) :
    dist (position R i) x ≤ Real.sqrt d / R := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq]
  have k : Real.sqrt d / R = Real.sqrt (∑ _ : Fin d, (1/R)^2) := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ 1/R)]
    ring
  rw [k]
  refine Real.sqrt_le_sqrt (sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  change ‖(i j:ℝ)/R - x j‖ ≤ 1/R
  have q := (tile_mem.mp h) j
  rw [add_div] at q
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [show 0 < 1/R by positivity]

def SupportedIn (f : Space d → ℝ) (D : ℝ) :=
  ∀ x, f x ≠ 0 → ‖x‖ ≤ D-1

theorem floor_window (r : 1 ≤ R) (hD : 0 ≤ D) (h : ‖x‖ ≤ D-1) :
    floorSite R x ∈ windowSites d (D*R) := by
  have a : 0 < R := by linarith
  apply (window_iff (mul_nonneg hD a.le)).mpr
  intro j
  have k := (PiLp.norm_apply_le x j).trans h
  rw [Real.norm_eq_abs,abs_le] at k
  unfold floorSite
  rw [abs_le]
  have y := Int.floor_le (x j*R)
  have z := Int.lt_floor_add_one (x j*R)
  constructor <;> linarith [mul_le_mul_of_nonneg_right k.1 a.le,mul_le_mul_of_nonneg_right k.2 a.le]

theorem test_bounds {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ D M, 0 < D ∧ 0 < M ∧ SupportedIn f D ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨D,hD⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Space d)
  refine ⟨|D|+1,|M|+1,by positivity,by positivity,?_,fun x => ?_⟩
  · intro x hx
    have e := hD (subset_tsupport f hx)
    rw [Metric.mem_closedBall,dist_zero_right] at e
    linarith [le_abs_self D]
  · rw [← Real.norm_eq_abs];linarith [hM x,le_abs_self M]

end PureHeat.Lattice
