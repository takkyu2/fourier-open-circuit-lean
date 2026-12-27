module

public import Heat.ReplicaGrid

/-! Connectivity from the anchored sites for separate and joined rectangles. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice Classical
variable {d : ℕ} {k l : Size d} {j : Fin d}
    {b : Moves (Blocks k l) d} {S : Finset (Blocks k l)}

def Based {X : Type*} (b : Moves X d) (S : Finset X) :=
  ∀ P : X → Prop, (∀ i ∈ S, P i) → (∀ i, P i → ∀ j, P (b j i)) → ∀ i, P i

theorem walk_all (l : Size d) {P : SitesOf l → Prop}
    (p : P 0) (s : ∀ i, P i → ∀ j, P (geometry l j i)) (i : SitesOf l) : P i := by
  let A (v : SitesOf l) := ∀ x, P x → P (x+v)
  have add (a b) (x : A a) (y : A b) : A (a+b) :=
    fun v hv => by rw [← add_assoc];exact y _ (x _ hv)
  have z : A 0 := by intro x h;simpa
  have t (j : Fin d) (n : ℕ) : A (n • Pi.single j (1 : ZMod (l.L j))) := by
    induction n with
    | zero => simpa using z
    | succ n ih =>
      rw [succ_nsmul]
      exact add _ _ ih (fun x hx => s x hx j)
  have y : A i := by
    rw [← Finset.univ_sum_single i]
    refine sum_induction _ _ add z fun j _ => ?_
    have r := t j (i j).val
    rwa [← Pi.single_smul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at r
  simpa using y 0 p

def bases (k l : Size d) : Finset (Blocks k l) := univ ×ˢ {0}

theorem sep_based (k l : Size d) : Based (separate k l) (bases k l) := by
  rintro P h s ⟨a,i⟩
  exact walk_all l (P:=fun x => P (a,x)) (h _ (by simp [bases]))
    (fun x hx j => s (a,x) hx j) i

theorem con_based (k l : Size d) : Based (connected k l) {0} := by
  intro P h s i
  have a : P ((pack k l).symm 0) := by
    rw [(pack k l).symm_apply_eq.mpr (pack_zero k l).symm]
    exact h 0 (mem_singleton_self _)
  have z := walk_all (multiple k l) (P:=fun x => P ((pack k l).symm x)) a
    (fun x hx j => by
      have y := s ((pack k l).symm x) hx j
      simpa only [connected,Equiv.trans_apply,Equiv.apply_symm_apply] using y) (pack k l i)
  simpa only [Equiv.symm_apply_apply] using z

structure Joined (b : Moves (Blocks k l) d) (S : Finset (Blocks k l)) : Prop where
  based : Based b S
  anchor : ∀ a ∈ S, a.2 = 0
  comm : ∀ i j, Function.Commute (b i) (b j)
  next : ∀ i a, (b i a).2 = geometry l i a.2

theorem periodic_comm (l : Size d) (i j : Fin d) :
    Function.Commute (geometry l i) (geometry l j) := by
  intro a
  simp only [geometry,periodic,Equiv.coe_addRight]
  abel

theorem sep_joined (k l : Size d) : Joined (separate k l) (bases k l) := by
  refine ⟨sep_based k l,fun a h => (mem_singleton.mp (mem_product.mp h).2),
    fun i j a => Prod.ext rfl (periodic_comm l i j a.2),fun _ _ => rfl⟩

theorem con_joined (k l : Size d) : Joined (connected k l) {0} := by
  refine ⟨con_based k l,by simp,?_,?_⟩
  · intro i j a
    apply (pack k l).injective
    simp only [step_pack]
    exact periodic_comm _ _ _ _
  · rintro i ⟨a,x⟩;rw [step_block]

end PureHeat.PL
