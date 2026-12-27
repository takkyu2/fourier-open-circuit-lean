module

public import Heat.Amplitude

/-! Real displacement and its kinematic current at arbitrary times. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Band Classical Real

theorem spin_energy {x : ℝ} (h : 0 ≤ x) (θ : ℝ) :
    π*(spinX x θ ^2 + spinP x θ ^2) = x := by
  simp only [spinX,spinP,mul_pow,neg_sq,radius,sq_sqrt (div_nonneg h pi_pos.le)]
  rw [← mul_add,cos_sq_add_sin_sq,mul_one,mul_div_cancel₀ _ pi_pos.ne']

theorem amp_sq {x : ℝ} (h : 0 ≤ x) (θ : ℝ) : spinX x θ ^2 ≤ x/π := by
  have p := spin_energy h θ
  rw [le_div_iff₀ pi_pos]; nlinarith [mul_nonneg pi_pos.le (sq_nonneg (spinP x θ))]

def speedConst (L : ℝ) := 2*L/π + 8*π

theorem spin_speed {x v L B : ℝ} (hx : 0 < x) (_hl : 0 < L) (hb : x ≤ B)
    (h : v^2 ≤ 4*L*B*x) (θ : ℝ) : spinV x v θ ^2 ≤ speedConst L * B := by
  have p := pi_pos
  have r : radial x v ^2 ≤ L * B / π := by
    unfold radial radius
    rw [div_pow,div_pow,mul_pow,sq_sqrt (by positivity)]
    field_simp
    linarith
  have u : omega x ^2 ≤ 4*π*B := by
    unfold omega radius
    rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
    nlinarith
  have a (y z : ℝ) (h : |z| ≤ 1) : (y*z)^2 ≤ y^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_abs z,abs_nonneg z])
  let m := 2*π*θ
  have f := a (radial x v) (cos m) (abs_cos_le_one _)
  have g := a (omega x) (sin m) (abs_sin_le_one _)
  unfold spinV speedConst
  change (radial x v * cos m - omega x * sin m)^2 ≤ _
  rw [show (2*L/π + 8*π)*B = 2*(L*B/π)+2*(4*π*B) by ring]
  linarith [sq_nonneg (radial x v * cos m + omega x * sin m)]

theorem spin_deriv {f : ℝ → ℝ} {x v : ℝ} (h : HasDerivAt f v x) (hp : 0 < f x) (θ : ℝ) :
    HasDerivAt (fun t => spinX (f t) (θ+t)) (spinV (f x) v (θ+x)) x := by
  have r : HasDerivAt (fun t => radius (f t)) (radial (f x) v) x :=
    (h.div_const π).sqrt (div_pos hp pi_pos).ne'
  have c : HasDerivAt (fun t => 2*π*(θ+t)) (2*π) x := by
    simpa using (((hasDerivAt_id' x).const_add θ).const_mul (2*π))
  convert r.mul c.cos using 1
  · rfl
  · unfold spinV omega; ring

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {z : PhaseSpace X d}

theorem displacement_deriv (hd : dimensions d) (ha : short b a) (hz : safe z)
    (i : X) (θ r t : ℝ) : HasDerivAt (fun u => oscillatorX b a i θ u (mesh b a r u z))
      (speed b a i θ t (mesh b a r t z)) t :=
  spin_deriv (energy_deriv hd ha true i r t z)
    (component_pos hd ha (mesh_safe hd ha r t hz) _ _ _) _

theorem component_le (hd : dimensions d) (ha : short b a) (hz : safe z)
    (side : Bool) (i : X) (t : ℝ) : component b a side i t z ≤
    port side i (front b a t z) + port side i (back b a t z) := by
  obtain ⟨r,⟨hr,h'⟩,e⟩ := interpolate hd ha side i t
  rw [e]
  have f : 0 < port side i (front b a t z) := port_pos (mesh_safe hd ha _ _ hz) ..
  have g : 0 < port side i (back b a t z) := port_pos (mesh_safe hd ha _ _ hz) ..
  nlinarith

theorem speed_bound (hd : dimensions d) (ha : short b a) (hz : safe z)
    {L : ℝ} (hl : 0 < L) (h : SmoothBound L) (i : X) (θ t : ℝ) :
    speed b a i θ t z ^ 2 ≤ speedConst L *
      (port true i (front b a t z) + port true i (back b a t z)) :=
  spin_speed (component_pos hd ha hz true i t) hl (component_le hd ha hz true i t)
    (rate_sq hd ha hz hl h true i t) (θ+t)

theorem speed_cont (hd : dimensions d) (ha : short b a) (hz : safe z)
    (i : X) (θ r : ℝ) :
    Continuous (fun t => speed b a i θ t (mesh b a r t z)) := by
  have c : Continuous (fun t => component b a true i t (mesh b a r t z)) :=
    continuous_iff_continuousAt.mpr fun t => (energy_deriv hd ha true i r t z).continuousAt
  have v := rate_cont hd ha true i r z
  have hn (t) : 2 * radius (component b a true i t (mesh b a r t z)) ≠ 0 := by
    have p := component_pos hd ha (mesh_safe hd ha r t hz) true i t
    unfold radius; positivity
  have k : Continuous (fun t => radial (component b a true i t (mesh b a r t z))
      (rate b a true i t (mesh b a r t z))) :=
    (v.div_const _).div (continuous_const.mul (c.div_const _).sqrt) hn
  unfold speed spinV
  exact (k.mul (by fun_prop)).sub ((((c.div_const _).sqrt.mul continuous_const)).mul (by fun_prop))

theorem accumulated_speed (hd : dimensions d) (ha : short b a) (hz : safe z)
    (i : X) (θ r t u : ℝ) :
    (∫ v in t..u, speed b a i θ v (mesh b a r v z)) =
      oscillatorX b a i θ u (mesh b a r u z) - oscillatorX b a i θ t (mesh b a r t z) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => displacement_deriv hd ha hz i θ r v)
    ((speed_cont hd ha hz i θ r).intervalIntegrable _ _)

end PureHeat.Lattice
