module

public import Heat.Oscillatory

/-! A finite oscillatory lag integral of the backward recurrence. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

open Stats

theorem accumulated (ω θ v M L s : ℝ) :
    (∫ t in M..L, cos (θ+ω*t) * g (t+v-s)) =
    front ω (θ-ω*v) (L+v) (0-s) - front ω (θ-ω*v) (M+v) (0-s) := by
  rw [← front_difference,← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [zero_sub,← sub_eq_add_neg,show θ-ω*v+ω*(t+v) = θ+ω*t by ring]

theorem forecast_time (a : Sites d → ℝ) (h : Fin d → ℝ)
    (ω θ v : ℝ) (n : ℕ) (k : ℤ) (q : Port (Sites d)) :
    Continuous (fun t => cos (θ+ω*t) * forecast (axes d) a h 0 g (t+v) n k q) :=
  Continuous.mul (by fun_prop) (forecast_cont (a:=fun _ => a) continuous_const
    (c:=fun _ => 0) (fun _ => continuous_const) (t:=fun t : ℝ => t+v)
    (by fun_prop) g_cont _ _ _ _ _)

theorem modulate_forecast (a : Sites d → ℝ) (h : Fin d → ℝ)
    (ω θ v M L : ℝ) (n : ℕ) (k : ℤ) (q : Port (Sites d)) :
    (∫ t in M..L, cos (θ+ω*t) * forecast (axes d) a h 0 g (t+v) n k q) =
      forecast (axes d) a h 0 (front ω (θ-ω*v) (L+v)) 0 n k q -
      forecast (axes d) a h 0 (front ω (θ-ω*v) (M+v)) 0 n k q := by
  induction n generalizing k q with
  | zero => simp [forecast]
  | succ n ih =>
    let e := visit (axes d) k q
    let u := tick (axes d) a k q
    let F := fun (i : Port (Sites d)) (t : ℝ) =>
      cos (θ+ω*t) * forecast (axes d) a h 0 g (t+v) n (k+1) i
    have p (i) : IntervalIntegrable (F i) volume M L := (forecast_time ..).intervalIntegrable _ _
    have y (t : ℝ) : cos (θ+ω*t) * forecast (axes d) a h 0 g (t+v) (n+1) k q =
        (1/2:ℝ) * (F (A (wiring (axes d)) e) t + F (B (wiring (axes d)) e) t)
        + (dir q.1 * drive h e / 2) * (cos (θ+ω*t) * g (t+v-u)) := by
      unfold F e u;rw [grow_zero];ring
    simp_rw [y]
    have hc : Continuous (fun t => cos (θ+ω*t) * g (t+v-u)) := by fun_prop
    rw [intervalIntegral.integral_add (((p _).add (p _)).const_mul _)
      ((hc.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (p _) (p _),accumulated]
    unfold F e u
    rw [ih,ih,grow_zero,grow_zero]
    ring


theorem modulate_jump (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (hL : 4*(R:ℝ)^2+2 ≤ L)
    {y : ℝ} (hy : -(1/2:ℝ) ≤ y) (θ : ℝ) (i : Sites d) (j : Fin d) (n : ℕ) :
    let e := (i,j,true)
    |∫ t in M..L, cos (θ+ω*t) * jump (axes d) a h g e 0
      (phase d a e + (t+y)) (depthAt R n)| ≤ 5604*H/R := by
  let e := (i,j,true)
  let v := phase d a e + y
  let F (q : Port (Sites d)) (t : ℝ) := cos (θ+ω*t) *
    forecast (axes d) a h 0 g (t+v) (depthAt R n) (index e 0+1) q
  have p (q) : IntervalIntegrable (F q) volume M L := (forecast_time ..).intervalIntegrable _ _
  have z (t) : cos (θ+ω*t) * jump (axes d) a h g e 0
      (phase d a e + (t+y)) (depthAt R n) =
      (F (B (wiring (axes d)) e) t - F (A (wiring (axes d)) e) t) / 2 := by
    rw [show phase d a e+(t+y) = t+v by unfold v;ring]
    unfold Reply.jump F;ring
  change |∫ t in M..L, cos (θ+ω*t) * Reply.jump (axes d) a h g e 0
    (phase d a e + (t+y)) (depthAt R n)| ≤ _
  simp_rw [z]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (p _) (p _)]
  unfold F
  rw [modulate_forecast,modulate_forecast]
  have w : index e 0 + 1 = 2*(label j 0+1) := by simp [e,index];ring
  simp only [w,depthAt,e,A,B,wiring,↓reduceIte,cell_pair]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (delta_gradient hd ha hh hw hu hR hM hL hy
    (θ-ω*v) i j n) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end PureHeat.Frequency
