module

public import Heat.InstantHeat

/-! Measurability of the physical energy as a function of unrestricted local data. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ}
  {K J : Finset (Sites d)}

open Band
variable {X : Type} {c : Moves X d} {p : Sites d → X} {e : Edge d}
  {P : Sites d → ℝ} {D : Finset (Sites d)}

theorem instant_meas : Measurable (Function.uncurry instant) := by
  let k (z : ℝ × Gate.State) := (⌊0-eps-z.1⌋,⌊0+eps-z.1⌋)
  have m : Measurable k := by unfold k;fun_prop
  apply PureHeat.Env.select k (fun p => m (measurableSet_singleton p))
    (f:=fun p z => ∑ n ∈ Finset.Ioc p.1 p.2, dG (0-(z.1+n)) *
      Circuit.delta (if z.1 + (n:ℝ) ≤ 0 then backward z.2 else z.2))
  intro p
  refine Finset.measurable_fun_sum _ fun n _ => Measurable.mul
    (dG_meas.comp (by fun_prop)) ?_
  have u : Measurable (Circuit.delta) :=
    measurable_fst.fst.sub measurable_scatter.fst.fst
  exact u.comp (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (Gate.equiv.measurable_invFun.comp measurable_snd) measurable_snd)

theorem pulse_meas (e : Edge d) : Measurable (pulse e) := by
  let h (y : Sheet d) := ((y e.1).1 + (slot e:ℝ)/(2*d),
    (((y e.1).2.1,(y (endAt (axes d) true e)).2.2.1),(y e.1).2.2.2 e.2))
  have p (v : Sites d) : Measurable (fun y : Sheet d => y v) := measurable_pi_apply v
  have m : Measurable h := ((p e.1).fst.add_const _).prodMk
    (((p e.1).snd.fst.prodMk (p (endAt (axes d) true e)).snd.snd.fst).prodMk
      ((measurable_pi_apply e.2).comp (p e.1).snd.snd.snd))
  change Measurable (fun y => pulse e y)
  simpa only [Function.comp_def,Function.uncurry,pulse,h] using instant_meas.comp m

theorem heat_meas (v : Sites d) : Measurable (heat v) := by
  have k (s : Bool) : Measurable fun y => ∑ a, pulse (localWire (axes d) s v a) y :=
    Finset.measurable_fun_sum _ fun _ _ => pulse_meas _
  exact (((measurable_pi_apply v).snd.fst).add (measurable_const.mul (k false))).add
    (((measurable_pi_apply v).snd.snd.fst).add (measurable_const.mul (k true)))

end PureHeat.Bulk
