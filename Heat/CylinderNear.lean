module

public import Heat.Realized

/-! The regular test span is dense for arbitrary continuous finite-window observables. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {F G : C(Reading J, ℝ)}

theorem Monomial.realized (ht : 0 < T) (p : Monomial F) :
    Realized T 𝒜 (cylinder T J F) := by
  obtain ⟨p,h⟩ := p
  obtain ⟨D,R,m,k,e⟩ := p.assemble (𝒜:=𝒜) ht J (ports J) (slots J)
  refine ⟨total D,m,?_⟩
  filter_upwards [k] with l r
  have := prob_eq (SitesOf l) (Wire l) ht
  intro x hx
  refine sum_congr rfl fun i _ => ?_
  have a : (∫ y, cellRead J F l i (x.1,y) ∂law T l) =
      ∫ y, D l i (x.1,y) + R l i x.1 ∂law T l :=
    integral_congr_ae ((gas_safe ht l).mono fun y hy =>
      (h l i (x.1,y) hy).trans (e l i (x.1,y)))
  obtain ⟨b,c⟩ := r i x.1
  unfold fiber at b
  rw [integral_add b (integrable_const _),c,zero_add,integral_const] at a
  rw [fluct,a,h _ _ _ hx,Term.sample,e]
  simp

theorem polynomial_realized (ht : 0 < T) (m : F ∈ monSpan J) :
    Realized T 𝒜 (cylinder T J F) := by
  change Realized T 𝒜 (windowMap ht J F)
  unfold monSpan at m
  induction m using Submodule.span_induction with
  | mem f h => exact Monomial.realized ht h
  | zero => rw [map_zero];exact ⟨0,Submodule.zero_mem _,Eventually.of_forall fun _ _ _ => rfl⟩
  | add _ _ _ _ a b => rw [map_add];exact a.plus b
  | smul c _ _ a => rw [map_smul];exact a.scale c

theorem cylinder_near (ht : 0 < T) (𝒜 : Set (Family d)) (F : C(Reading J, ℝ)) :
    Near T (cylinder T J F) (testSpan T 𝒜 : Set (Family d)) := by
  intro δ h
  let B := (↑(J.card * J.card:ℕ):ℝ)
  have k : Tendsto (fun ε => B*(2*ε)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((show Continuous (fun ε : ℝ => B*(2*ε)^2) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi 0)).tendsto
  have z : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,g,p⟩ := (z.and (k.eventually (gt_mem_nhds h))).exists
  obtain ⟨G,m,r⟩ := uniform_readings F g
  obtain ⟨Y,n,q⟩ := polynomial_realized (𝒜:=𝒜) ht m
  refine ⟨Y,n,?_⟩
  filter_upwards [q] with l e
  refine le_trans (le_of_eq ?_) ((read_error ht r l).trans p.le)
  unfold sqV ms
  congr 1
  exact integral_congr_ae ((box_safe ht l).mono fun x hx => by simp only [e x hx])

end PureHeat.Charges
