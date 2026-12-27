module

public import Heat.PortSamples
public import Heat.EqualPairing
public import Heat.LaplaceUnique

/-! A final Laplace factor can be moved to arbitrarily many unused ports. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

variable [Countable X] [Countable E]

omit [Countable X] [Countable E] in
theorem Exchange.equal_one (b : Exchange T F) (r : Ray H) (a : Avoid i j H) (u : 0 ≤ s) :
    read T F (fun z => H z * wave s (z i)) = read T F (fun z => H z * wave s (z j)) := by
  have p := b.swaps i j _ (r.place j u)
  have q (z : Coeff X) : H (z ∘ Equiv.swap i j) = H z :=
    a _ _ fun k f g => by rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne f g]
  simpa only [q,Function.comp_apply,Equiv.swap_apply_right] using p

theorem Exchange.squeeze [Infinite (Port X)] (b : Exchange T F) (l : MemLp F 2 (eqLaw X E T))
    (h : ∀ k ∈ J, 0 ≤ r k) (a : i ∉ J) (u : 0 ≤ s) (z : read T F (cyl J r) = 0) :
    read T F (fun x => cyl J r x * wave s (x i)) = 0 := by
  have := prob_eq X E b.temp
  let μ := eqLaw X E T
  let U := fun x => F x * cyl J r (flat x)
  have q := cyl_ray h
  have k : MemLp U 2 μ := by
    refine l.mono (b.meas.mul (q.cont.measurable.comp flat_meas)).aestronglyMeasurable ?_
    filter_upwards [ae_safe (fun _ => b.temp)] with x hx
    unfold U
    rw [norm_mul,Real.norm_eq_abs (cyl _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (q.size hx)
  have p := sample_lp (X:=X) (E:=E) b.temp u
  refine weak_zero J.finite_toSet.infinite_compl (centered_lp k)
    (fun j => centered_lp (p j)) (sample_var b.temp u)
    (fun _ _ v => sample_orth b.temp u v) ?_
  intro j g
  change cc μ U (sample s j) = _
  have m : avg μ U = 0 := z
  rw [cc_eq k (p j),m,zero_mul,sub_zero,b.equal_one q (cyl_avoid a (show j ∉ J from g) r) u]
  simp only [cov,U,sample,read,flat,mul_assoc,μ]

end PureHeat.Ergodic
