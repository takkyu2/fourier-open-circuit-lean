module

public import Heat.Join

/-! Wiring disjoint replicas into a single periodic rectangle. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice Classical
variable {d : ℕ} {k l : Size d} {j : Fin d}

abbrev Blocks (k l : Size d) := SitesOf k × SitesOf l

abbrev multiple (k l : Size d) : Size d where
  L j := k.L j * l.L j
  large j := (k.large j).trans (Nat.le_mul_of_pos_right _ (NeZero.pos _))

theorem multiple_comm (k l : Size d) : multiple k l = multiple l k := by
  unfold multiple
  congr 1
  ext j
  exact Nat.mul_comm ..

def pack (k l : Size d) : Blocks k l ≃ SitesOf (multiple k l) :=
  (Equiv.arrowProdEquivProdArrow (Fin d) (fun j => ZMod (k.L j))
    (fun j => ZMod (l.L j))).symm.trans (Equiv.piCongrRight (fun j => join (k.L j) (l.L j)))

theorem pack_apply (a : Blocks k l) (j : Fin d) :
    pack k l a j = join (k.L j) (l.L j) (a.1 j,a.2 j) := rfl

theorem pack_zero (k l : Size d) : pack k l 0 = 0 := by
  ext1 j
  rw [pack_apply,join_eq]
  simp

def separate (k l : Size d) : Moves (Blocks k l) d :=
  fun j => Equiv.prodCongr (Equiv.refl _) (geometry l j)
def connected (k l : Size d) : Moves (Blocks k l) d :=
  fun j => ((pack k l).trans (geometry (multiple k l) j)).trans (pack k l).symm

theorem step_pack (j : Fin d) (a : Blocks k l) :
    pack k l (connected k l j a) = geometry (multiple k l) j (pack k l a) :=
  (pack k l).apply_symm_apply _

theorem step_block (j : Fin d) (a : SitesOf k) (b : SitesOf l) :
    connected k l j (a,b) =
      (if b j + 1 = 0 then geometry k j a else a,geometry l j b) := by
  apply (pack k l).injective
  rw [step_pack]
  ext1 i
  by_cases q : i = j
  · subst i
    simp only [geometry,periodic,Equiv.coe_addRight,Pi.add_apply,Pi.single_eq_same,pack_apply]
    rw [apply_ite (fun z : SitesOf k => z j)]
    simp only [Pi.add_apply,Pi.single_eq_same]
    exact (join_next (a j) (b j)).symm
  · simp only [geometry,periodic,Equiv.coe_addRight,Pi.add_apply,
      Pi.single_eq_of_ne q,add_zero,pack_apply]
    split <;> first | rfl | simp [Pi.single_eq_of_ne q]

def rim (k l : Size d) (j : Fin d) :=
  univ.filter fun i : Blocks k l => i.2 j = 0 ∨ i.2 j + 1 = 0

@[simp] theorem mem_rim {a : SitesOf k} {b : SitesOf l} :
    (a,b) ∈ rim k l j ↔ b j = 0 ∨ b j + 1 = 0 := by simp [rim]

theorem rewire (k l : Size d) :
    Rewire (separate k l) (connected k l) (rim k l) := by
  rintro j ⟨a,b⟩ h
  rw [step_block] at h ⊢
  by_cases z : b j + 1 = 0
  · have p : geometry l j b j = 0 := by simpa [geometry,periodic] using z
    exact ⟨mem_rim.mpr (.inr z),mem_rim.mpr (.inl p),mem_rim.mpr (.inl p)⟩
  · rw [ite_eq_right z] at h;exact False.elim (h rfl)

end PureHeat.PL
