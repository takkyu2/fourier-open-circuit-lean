module

public import Heat.Laplace

/-! Thermal Green–Kubo coefficients: quantitative estimates uniform before any volume limit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Process Classical

variable {X : Type*} [Fintype X] {d : ℕ} {b : Moves X d} {a : X → ℝ} {t s T : ℝ}

abbrev sample (X : Type*) (d : ℕ) := ℝ × PhaseSpace X d

theorem density_pos [Nonempty X] (ht : 0 < T) : 0 < density X T := by
  unfold density; positivity

theorem powers (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ) :
    ∃ B, Power (eqLaw X (Links X d) T) (path b a h) B := by
  obtain ⟨B,_,hb⟩ := Band.g_bound
  exact ⟨_,path_joint hd ha h,fun z => Band.flux_cont (ha.spacing hd) _ 0 z,path_L2 hd ha ht h,
    path_ms hd ha ht h hb⟩

theorem steady (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ) :
    Steady (base X d T) (stationary b a h) ∧ ∃ B, Power (base X d T) (stationary b a h) B := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,p⟩ := powers hd ha ht h
  exact ⟨p.steady (path_cov hd ha ht h),B,p.shifted⟩

theorem variance_bound (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (hu : 0 ≤ t) {c : ℝ} (hc : 0 < c) :
    |variance (base X d T) (stationary b a h) t - t*scale X T h| ≤
      (c*t + error c) * scale X T h := by
  have := prob_eq X (Links X d) ht
  obtain ⟨_,B,p⟩ := steady hd ha ht h
  let μ := eqLaw X (Links X d) T
  let f := fun (r : ℝ) (z : PhaseSpace X d) => area (stationary b a h) t (r,z)
  have l : MemLp (Function.uncurry f) 2 (angle.prod μ) := (p.area_lp hu).1
  have i : Integrable (fun r => ms μ (f r)) angle := l.integrable_sq.integral_prod_left
  have e (r) : |ms μ (f r) - t*scale X T h| ≤ (c*t + error c) * scale X T h := by
    have k : r ≤ r+t := by linarith
    have eq : f r = fun z => Q b a h r (r+t) (route (wiring b) (phase d a) 0 r z) :=
      funext (path_integral hd ha h r t)
    rw [eq,ms_push ((ha.spacing hd).mp ht 0 r) (Q_meas hd ha h k)]
    simpa only [add_sub_cancel_left] using Q_slope hd ha ht h k hc
  change |ms (angle.prod μ) (Function.uncurry f) - _| ≤ _
  rw [ms_disintegrate l,abs_le]
  constructor
  · have a := integral_mono (integrable_const (t*scale X T h - (c*t + error c)*scale X T h))
      i (fun r => by dsimp; linarith [(abs_le.mp (e r)).1])
    simp at a
    linarith
  · have a := integral_mono i
      (integrable_const (t*scale X T h + (c*t + error c)*scale X T h))
      (fun r => by dsimp; linarith [(abs_le.mp (e r)).2])
    simp at a
    linarith

/- `Lattice.green` is defined in Heat.Specification.
Test any direction. The common phase is integrated before taking the transform. -/

theorem green_bound [Nonempty X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (hs : 0 < s) {c : ℝ} (hc : 0 < c) :
    |green T b a h s - normSq h / 2| ≤ (c + s * error c) * normSq h / 2 := by
  have := prob_eq X (Links X d) ht
  obtain ⟨k,B,p⟩ := steady hd ha ht h
  obtain ⟨i,e⟩ := p.einstein k hs
  let A := scale X T h
  have hi := lap_affine hs ((1+c)*A) (error c*A)
  have lo := lap_affine hs ((1-c)*A) (-error c*A)
  have u := lap_mono i hi.1 (fun t ht' => by
    dsimp [A]; linarith [(abs_le.mp (variance_bound hd ha ht h ht' hc)).2])
  have l := lap_mono lo.1 i (fun t ht' => by
    dsimp [A]; linarith [(abs_le.mp (variance_bound hd ha ht h ht' hc)).1])
  rw [e,hi.2] at u
  rw [e,lo.2] at l
  have r : A = density X T * normSq h := rfl
  rw [r] at l u
  have H : 0 < density X T := density_pos ht
  rw [green,abs_le]
  field_simp at l u
  constructor <;> field_simp <;> linarith

theorem green_nonneg [Nonempty X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (hs : 0 < s) : 0 ≤ green T b a h s := by
  have := prob_eq X (Links X d) ht
  obtain ⟨k,B,p⟩ := steady hd ha ht h
  exact div_nonneg (p.passivity k hs) (density_pos ht).le

theorem error_sqrt (hs : 0 < s) (hs' : s ≤ 1) :
    Real.sqrt s + s * error (Real.sqrt s) ≤ 35 * Real.sqrt s := by
  have hc := Real.sqrt_pos.mpr hs
  have le : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs'
  have e : s / Real.sqrt s = Real.sqrt s :=
    (div_eq_iff hc.ne').mpr (by rw [← sq,Real.sq_sqrt hs.le])
  have p : s ≤ Real.sqrt s := by nlinarith [Real.sq_sqrt hs.le]
  have q : s * (1 / Real.sqrt s) = Real.sqrt s := by rw [← mul_div_assoc,mul_one,e]
  unfold error
  linarith [mul_le_mul_of_nonneg_left le hs.le]

theorem green_rate [Nonempty X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    |green T b a h s - normSq h / 2| ≤ 35 * Real.sqrt s * normSq h / 2 :=
  (green_bound hd ha ht h hs (Real.sqrt_pos.mpr hs)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (error_sqrt hs hs') (normSq_pos _))
      (by norm_num))

theorem rate_limit (h : Fin d → ℝ) :
    Tendsto (fun s => 35 * Real.sqrt s * normSq h / 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H : Continuous (fun s => 35 * Real.sqrt s * normSq h / 2) := by fun_prop
  simpa using H.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem dc_of_rate (h : Fin d → ℝ) {F : ℝ → ℝ}
    (hf : ∀ s, 0 < s → s ≤ 1 → |F s - normSq h / 2| ≤ 35 * Real.sqrt s * normSq h / 2) :
    Tendsto F (𝓝[>] 0) (𝓝 (normSq h / 2)) ∧
    Tendsto (fun s => s * F s) (𝓝[>] 0) (𝓝 0) := by
  have p : Tendsto F (𝓝[>] 0) (𝓝 (normSq h / 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (rate_limit h)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs h'
    rw [Real.dist_eq]
    exact hf s hs (le_of_lt h')
  exact ⟨p,by simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul p⟩

end PureHeat.Lattice
