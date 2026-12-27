module

public import Heat.LocalVariance

/-! Continuous readings of all physical section coordinates in a fixed finite window. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

@[fun_prop] theorem fenced_cont : Continuous fenced := by
  unfold fenced PL.Probe.clip;fun_prop

@[fun_prop] theorem fenced_meas : Measurable fenced := fenced_cont.measurable

theorem meas_view (J : Finset (Sites d)) (i : SitesOf l) :
    Measurable (view J i) := by
  have a (v : SitesOf l) : Measurable (fun x : Box l => x.1.1.1 v) :=
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_fst))
  apply Measurable.of_eval
  rintro (_ | (⟨v,j⟩ | (⟨v,j⟩ | (a | b))))
  · simp only [view]; exact fenced_meas.comp ((mod_meas.comp (a i)).div_const 2)
  · simp only [view,PL.gap,PL.relativeTo,PL.centered,Function.comp_apply]
    exact fenced_meas.comp (((a _).sub (a _)).sub ((a _).sub (a _)))
  · simp only [view]; fun_prop
  · simp only [view]
    exact fenced_cont.measurable.comp (Real.measurable_exp.comp
      ((value_meas _).comp measurable_snd).neg)
  · simp only [view]; fun_prop

theorem cell_reads (F : C(Reading J, ℝ)) (i : SitesOf l) (z : Env l) :
    Reads (front J i) (fiber (cellRead J F l i) z) := by
  intro x y p q
  apply congrArg F
  funext w
  rcases w with (a | (⟨v,j⟩ | (⟨v,j⟩ | (⟨a,r⟩ | ⟨b,r⟩))))
  · rfl
  · rfl
  · rfl
  · have k := p (loc a l i).2 ⟨a.2,(mem_product.mp r).2,rfl⟩
    simp only [view,value,Stats.pick,k.1,k.2]
  · have k := q (line b.2 l i) ⟨b.2.1,(mem_product.mp (mem_product.mp r).2).1,rfl⟩
    simp only [view,seed,face]
    split <;> simp only [turn,Prod.swap,k.1,k.2]

end PureHeat.Charges
