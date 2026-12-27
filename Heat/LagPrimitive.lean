module

public import Heat.KernelContinuity

/-! An exact primitive in the physical lag variable. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

theorem grow_zero (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ)
    (W : ℝ → ℝ) (t : ℝ) (n : ℕ) (k : ℤ) (i : Port X) :
    forecast b a h 0 W t (n+1) k i =
      (1/2:ℝ)*(forecast b a h 0 W t n (k+1) (A (wiring b) (visit b k i)) +
        forecast b a h 0 W t n (k+1) (B (wiring b) (visit b k i))) +
      dir i.1 * drive h (visit b k i) * W (t-tick b a k i) / 2 := by
  simp [advance,Stats.average]

theorem forecast_deriv (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ)
    (n : ℕ) (k : ℤ) (i : Port X) (t : ℝ) :
    HasDerivAt (fun r => forecast b a h 0 G r n k i)
      (forecast b a h 0 g t n k i) t := by
  induction n generalizing k i with
  | zero => exact hasDerivAt_const t (0:ℝ)
  | succ n ih =>
    have q : HasDerivAt (fun r => G (r-tick b a k i)) (g (t-tick b a k i)) t := by
      simpa [Function.comp_def] using (G_deriv (t-tick b a k i)).comp t
        ((hasDerivAt_id' t).sub_const (tick b a k i))
    simp only [grow_zero]
    exact (((ih _ _).add (ih _ _)).const_mul _).add ((q.const_mul _).div_const _)

theorem jump_deriv (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (e : Links X d)
    (m : ℤ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => jump b a h G e m r n) (jump b a h g e m t n) t :=
  ((forecast_deriv b a h n (index e m + 1) (B (wiring b) e) t).sub
    (forecast_deriv b a h n (index e m + 1) (A (wiring b) e) t)).div_const 2

def primitive (b : Moves X d) (a : X → ℝ) (x h : Fin d → ℝ)
    (t : ℝ) (n : ℕ) (e : Links X d) (y : ℝ) :=
  drive x e * g y * (drive h e * G (t+y) + jump b a h G e 0 (phase d a e+(t+y)) n)

theorem kernel_deriv (b : Moves X d) (a : X → ℝ) (x h : Fin d → ℝ)
    (t : ℝ) (n : ℕ) (e : Links X d) (y : ℝ) :
    HasDerivAt (fun r => primitive b a x h r n e y) (kernel b a x h t n e y) t := by
  have q := (hasDerivAt_id' t).add_const y
  have p := jump_deriv b a h e 0 n (phase d a e+(t+y))
  simpa [primitive,kernel,after,Function.comp_def] using
    ((((G_deriv (t+y)).scomp t q).const_mul (drive h e)).add
      (p.scomp t (q.const_add (phase d a e)))).const_mul (drive x e*g y)


theorem time_kernel (b : Moves X d) (a : X → ℝ) (x h : Fin d → ℝ)
    (M : ℝ) (n : ℕ) (e : Links X d) (y : ℝ) :
    (∫ t in (0:ℝ)..M, kernel b a x h t n e y) =
      primitive b a x h M n e y - primitive b a x h 0 n e y :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => kernel_deriv b a x h t n e y)
    ((kernel_cont continuous_const continuous_id continuous_const b x h n e).intervalIntegrable _ _)

theorem primitive_diff (hd : dimensions d) (ha : short b a) (hM : 1 ≤ M)
    (x h : Fin d → ℝ) (n : ℕ) (e : Links X d) (y : ℝ) :
    primitive b a x h M n e y - primitive b a x h 0 n e y =
      drive x e * drive h e * (g y * (1-G y)) +
        drive x e * g y * jump b a h G e 0 (phase d a e+(M+y)) n := by
  by_cases l : |y| < eps
  · have l' := abs_lt.mp l
    have p : phase d a e + y + eps ≤ center a e 0 + step := by
      simp only [Lattice.center,Int.cast_zero,add_zero]
      unfold eps step at *
      linarith
    have q : eps ≤ M+y := by unfold eps at *;linarith
    rw [primitive,primitive,zero_add,G_right q,
      jump_early hd ha h (fun _ => G_left) p n]
    ring
  · have z : g y = 0 := g_off (by
      rcases le_abs.mp (not_lt.mp l) with q|q
      · exact .inr q
      · exact .inl (by linarith))
    simp [primitive,z]


theorem cell_g : (∫ y, g y ∂cellMeasure) = 1 := by
  rw [cellMeasure,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),integral_g,
    G_right (by norm_num [eps]),G_left (by norm_num [eps]),sub_zero]

theorem cell_diagonal : (∫ y, g y * (1-G y) ∂cellMeasure) = 1/2 := by
  have p (y : ℝ) : HasDerivAt (fun t => G t - G t * G t / 2) (g y*(1-G y)) y := by
    convert (G_deriv y).sub (((G_deriv y).mul (G_deriv y)).div_const 2) using 1
    ring
  rw [cellMeasure,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => p y)
      ((g_cont.mul (continuous_const.sub G_cont)).intervalIntegrable _ _),
    G_right (by norm_num [eps]),G_left (by norm_num [eps])]
  norm_num

end PureHeat.Reply
