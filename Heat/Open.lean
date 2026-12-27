module

public import Heat.Rotation

/-! Invariant-field subtraction and the open stretch-current infimum for the autonomous model. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Process Band Classical Real

variable {X : Type*} [Fintype X] {d : ℕ} {b : Moves X d} {a : X → ℝ} {T t u s : ℝ}

def forget (z : ℝ × StateX X d) := (z.1,z.2.1)

omit [Fintype X] in
theorem forget_mp (ht : 0 < T) : MeasurePreserving forget (lawAll X d T) (base X d T) := by
  have := prob_eq X (Links X d) ht
  exact (MeasurePreserving.id _).prod measurePreserving_fst

theorem separate (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ)
    (c : X → ℝ) : Separate (lawAll X d T) (thermal b a h) (stretch b a c) := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,p⟩ := heat_power hd ha ht h
  obtain ⟨C,q⟩ := moving_power hd ha ht c
  intro t u
  have e := cov_disintegrate (f := fun x => heat b a h (x+t)) (g := fun x => moving b a c (x+u))
    (p.shifted.lp t) (q.shifted.lp u)
  simp only [decouple hd ha ht h c _ _,integral_zero] at e
  exact e

theorem heat_orthogonal (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ) :
    NoFixed (lawAll X d T) (thermal b a h) := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,p⟩ := (steady hd ha ht h).2
  obtain ⟨C,H⟩ := heat_power hd ha ht h
  have q : Power (lawAll X d T) (thermal b a h) C := H.shifted
  refine q.noFixed (36*scale X T h) ?_
  intro t ht'
  have v := variance_bound hd ha ht h (show 0 ≤ t by linarith) zero_lt_one
  have e : area (thermal b a h) t = fun z => area (stationary b a h) t (forget z) := rfl
  rw [e,ms_push (forget_mp ht) (p.area_meas t)]
  have le := mul_le_mul_of_nonneg_right ht' (scale_nonneg X T h)
  unfold variance at v
  norm_num [error] at v
  linarith [(abs_le.mp v).2]

theorem area_move (hd : dimensions d) (ha : short b a) (c : X → ℝ) (t r : ℝ)
    (z : StateX X d) (hz : safe z.1) : area (stretch b a c) t (r,z) =
    ∑ i, c i * (displ b a i (r+t) z - displ b a i r z) := by
  have k (i) : Continuous (fun u => c i * vel b a i (r+u) z) :=
    continuous_const.mul ((vel_cont hd ha i z).comp (continuous_const.add continuous_id))
  change (∫ u in 0..t, ∑ i, c i * vel b a i (r+u) z) = _
  rw [intervalIntegral.integral_finsetSum (f := fun i u => c i * vel b a i (r+u) z)
    (fun i _ => (k i).intervalIntegrable _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun u => vel b a i u z) r,add_zero]
  simp only [vel,hz,ite_true,accumulated_speed hd ha hz,displ]

theorem stretch_orthogonal (hd : dimensions d) (ha : short b a) (ht : 0 < T) (c : X → ℝ) :
    NoFixed (lawAll X d T) (stretch b a c) := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,p⟩ := moving_power hd ha ht c
  let C : ℝ := ((univ : Finset X).card : ℝ) * ∑ i, (c i)^2 * (4*((1/π)*(2*T)))
  have hc : 0 ≤ C := by unfold C; positivity
  refine p.shifted.noFixed C ?_
  intro t hu
  let f := fun (r : ℝ) (z : StateX X d) => area (stretch b a c) t (r,z)
  have l : MemLp (Function.uncurry f) 2 (lawAll X d T) :=
    (p.shifted.area_lp (show 0 ≤ t by linarith)).1
  let μ := lawX X d T
  have g (r) : ms μ (f r) ≤ C := by
    let D := fun i z => displ b a i (r+t) z - displ b a i r z
    have h (i) (_ : i ∈ (univ : Finset X)) : MemLp (fun z => c i * D i z) 2 μ :=
      ((displ_L2 hd ha ht i (r+t)).1.sub (displ_L2 hd ha ht i r).1).const_mul _
    have e : ms μ (f r) = ms μ (fun z => ∑ i, c i * D i z) := by
      exact integral_congr_ae ((sae ht).mono (fun z hz => congrArg (· ^ 2) (area_move hd ha c t r z hz)))
    rw [e]
    unfold C
    refine (ms_sum_le univ h).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
    rw [ms_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    obtain ⟨m,g⟩ := displ_L2 hd ha ht i (r+t)
    obtain ⟨n,f⟩ := displ_L2 hd ha ht i r
    exact (ms_sub_bound m n).trans (by linarith)
  have i : Integrable (fun r => ms μ (f r)) angle := l.integrable_sq.integral_prod_left
  change ms (angle.prod μ) (Function.uncurry f) ≤ _
  rw [ms_disintegrate l]
  refine le_trans ?_ (le_mul_of_one_le_left hc hu)
  simpa using integral_mono i (integrable_const C) g

/- `Lattice.openK` is defined in Heat.Specification.
Green–Kubo quadratic form with all independent real stretch velocities allowed
as compensators. Static representatives and centered common angular velocities give zero. -/

theorem open_eq (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ)
    (hs : 0 < s) : openK T b a h s = green T b a h s := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,p⟩ := (steady hd ha ht h).2
  obtain ⟨C,H⟩ := heat_power hd ha ht h
  have q : Power (lawAll X d T) (thermal b a h) C := H.shifted
  have w (c : X → ℝ) : ∃ C, Power (lawAll X d T) (stretch b a c) C := by
    obtain ⟨C,g⟩ := moving_power hd ha ht c
    exact ⟨C,g.shifted⟩
  have z : ∀ t z, stretch b a (fun _ => 0) t z = 0 := by simp [stretch,shift,moving]
  have e : K (lawAll X d T) (thermal b a h) = K (base X d T) (stationary b a h) :=
    funext fun t => cov_push (forget_mp ht) (slice_meas p.meas 0) (slice_meas p.meas t)
  rw [openK,constrained q w (moving_steady hd ha ht) z (separate hd ha ht h) hs,e,green]

theorem open_rate [Nonempty X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (hs : 0 < s) (hk : s ≤ 1) :
    |openK T b a h s - normSq h / 2| ≤ 35 * √s * normSq h / 2 := by
  rw [open_eq hd ha ht _ hs]
  exact green_rate hd ha ht h hs hk

theorem open_dc [Nonempty X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) :
    Tendsto (openK T b a h) (𝓝[>] 0) (𝓝 (normSq h/2)) ∧
    Tendsto (fun s => s * openK T b a h s) (𝓝[>] 0) (𝓝 0) :=
  dc_of_rate h (fun _ => open_rate hd ha ht h)

end PureHeat.Lattice
