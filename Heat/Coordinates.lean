module

public import Heat.Looking

/-! Arbitrary integer offsets are represented by fixed probes. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL.Probe


open PureHeat.Lattice
variable {d : ℕ}

theorem steps {P : Sites d → Prop} (z : P 0)
    (u : ∀ i j, P i → P (axes d j i)) (v : ∀ i j, P i → P ((axes d j).symm i)) (x : Sites d) :
    P x := by
  let Q := fun y : Sites d => ∀ i, P i → P (i+y)
  have a (s t) (p : Q s) (q : Q t) : Q (s+t) := fun i h => add_assoc i s t ▸ q _ (p i h)
  have b : Q 0 := by simp [Q]
  have c (j : Fin d) (n : ℤ) : Q (Pi.single j n) := by
    have r (m : ℕ) : Q (Pi.single j (m:ℤ)) := by
      induction m with
      | zero => simpa using b
      | succ m ih =>
        rw [Nat.cast_succ,Pi.single_add]
        exact a _ _ ih (fun i hi => u i j hi)
    have t (m : ℕ) : Q (Pi.single j (-(m:ℤ))) := by
      induction m with
      | zero => simpa using b
      | succ m ih =>
        rw [Nat.cast_succ,neg_add,Pi.single_add]
        exact a _ _ ih (fun i hi => by simpa [axes,sub_eq_add_neg,Pi.single_neg] using v i j hi)
    convert a _ _ (r n.toNat) (t (-n).toNat) using 1
    rw [← Pi.single_add,show (n.toNat:ℤ)+ -↑(-n).toNat = n by omega]
  have k : Q x := by
    rw [← Finset.univ_sum_single x]
    exact sum_induction _ _ a b (fun j _ => c j (x j))
  simpa using k 0 z

theorem coordinate (v : Sites d) :
    ∃ f : Probe d, ∀ (x : Sites d → ℝ), short (axes d) x →
      ∀ i, f.read (axes d) i x = x (i+v)-x i := by
  induction v using steps with
  | z => exact ⟨scalar d 0, fun x _ i => by simp [scalar]⟩
  | u v j ih =>
    obtain ⟨f,p⟩ := ih
    refine ⟨(f.look j true).plus (coord j),fun x hx i => ?_⟩
    change f.read (axes d) (axes d j i) x + (coord j).read (axes d) i x = _
    rw [p x hx,coord_eq j i hx,gap,sub_add_sub_cancel]
    rw [show axes d j i + v = i + axes d j v by simp [axes];abel]
  | v v j ih =>
    obtain ⟨f,p⟩ := ih
    let k := ((axes d) j).symm
    refine ⟨(f.plus ((scalar d (-1)).times (coord j))).look j false,fun x hx i => ?_⟩
    change f.read (axes d) (k i) x + (-1)*(coord j).read (axes d) (k i) x = _
    rw [p x hx,coord_eq j _ hx,gap,show axes d j (k i) = i from Equiv.apply_symm_apply ..]
    rw [show k i + v = i + ((axes d) j).symm v by simp [k,axes];abel]
    ring

end PureHeat.PL.Probe
