module

public import Heat.Expansions

/-! A centered letter suffices for vanishing conditional mean on large tori. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {D H : Panel d} {P Q : Finset (Idx d)} {U : Finset (Tape d)}
  {a c : Idx d} {R S : Weights d} {φ : Alphabet d} {b : Bool} {e : Wire l}

theorem script_assembled (ht : 0 < T) (m : Minor M R) (ha : a ∈ P)
    (c : Centered T (φ a)) (k : word R P φ ∈ testSpan T 𝒜) :
    Assembled T 𝒜 (script R P φ) := by
  refine ⟨script R P φ,0,k,?_,by simp⟩
  filter_upwards [eventually_distinct P] with l r
  intro i z
  have := prob_eq (SitesOf l) (Wire l) ht
  constructor
  · exact (bounded_lp (m.script_fiber P φ i z) (C:=M) ((gas_safe ht l).mono fun x hx =>
      m.script_bound P φ i (z,x) hx)).integrable (by norm_num)
  · have e : loc a l i ∉ supportAt (P.erase a) l i := by
      intro h
      obtain ⟨b,hb,g⟩ := mem_image.mp h
      exact (mem_erase.mp hb).1 (r i (mem_erase.mp hb).2 ha g)
    have q := port_factor ht (loc a l i) (φ a).cont.measurable
      (m.script_fiber (P.erase a) φ i z)
      (fun x y => by simp only [fiber,script_off _ _ _ e])
    rw [c,zero_mul] at q
    refine Eq.trans (integral_congr_ae ?_) q
    exact ae_of_all _ fun x => script_decompose R φ ha i (z,x)

theorem Assembled.sum {ι : Type} (A : ι → Panel d) (s : Finset ι)
    (h : ∀ i, Assembled T 𝒜 (A i)) : Assembled T 𝒜 (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact Assembled.env (0:Weights d)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a).plus ih

end PureHeat.Charges
