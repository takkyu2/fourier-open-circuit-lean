module

public import Heat.Observables
public import Heat.Bulk

/-! Unrestricted rectangular thermodynamic filter and centered reduction. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K : ℝ}
  {l : Size d} {x y : Sites d}

theorem volumes_iff {L : ℕ → Size d} : Tendsto L atTop (volumes d) ↔ thermo L := by
  simp only [volumes,tendsto_iInf,tendsto_comap_iff,thermo,Function.comp_def]
  exact forall_congr' fun j => tendsto_natCast_atTop_iff

instance (d : ℕ) : (volumes d).NeBot := by
  obtain ⟨L,h⟩ := cubical d
  exact (volumes_iff.mpr h).neBot

def Wide (l : Size d) (B : ℝ) := ∀ j, 2*B < l.L j

theorem eventually_wide (d : ℕ) (B : ℝ) : ∀ᶠ l in volumes d, Wide l B := by
  rw [show (fun l : Size d => Wide l B) = fun l => ∀ j, 2*B < l.L j by rfl, eventually_all]
  intro j
  have h : Tendsto (fun l : Size d => (l.L j : ℝ)) (volumes d) atTop :=
    tendsto_comap.mono_left (iInf_le _ j)
  exact h.eventually (eventually_gt_atTop _)

theorem Wide.mono (h : Wide l B) (g : D ≤ B) : Wide l D :=
  fun j => lt_of_le_of_lt (by linarith : 2*D ≤ 2*B) (h j)

@[simp] theorem reduce_repr (l : Size d) (x : SitesOf l) : reduce l (reprSite l x) = x :=
  funext fun j => ZMod.coe_valMinAbs (x j)

theorem Wide.exact (h : Wide l B) (hx : Boxed B x) : reprSite l (reduce l x) = x := by
  ext j
  apply (ZMod.valMinAbs_spec (reduce l x j) (x j)).mpr
  refine ⟨rfl,?_⟩
  have r := h j
  have e := abs_le.mp (hx j)
  exact ⟨by exact_mod_cast (by linarith : -(l.L j : ℝ) < (x j:ℝ)*2),
    by exact_mod_cast (by linarith : (x j:ℝ)*2 ≤ (l.L j:ℝ))⟩

theorem Wide.inj (h : Wide l B) (hx : Boxed B x) (hy : Boxed B y)
    (e : reduce l x = reduce l y) : x = y :=
  (h.exact hx).symm.trans ((congrArg (reprSite l) e).trans (h.exact hy))

theorem covers (l : Size d) : Cover (geometry l) (reduce l) := by
  intro j x
  ext1 k
  by_cases h : k = j
  · subst k; simp [reduce,geometry,periodic,axes]
  · simp [reduce,geometry,periodic,axes,Pi.single_eq_of_ne h]

theorem Adj.lift {p : Sites d → X} {v : X} (hp : Cover b p) (h : Adj b (p x) v) :
    ∃ y, Adj (axes d) x y ∧ p y = v := by
  rcases h with rfl|⟨j,rfl|rfl⟩
  · exact ⟨x,.inl rfl,rfl⟩
  · exact ⟨_,.inr ⟨j,.inl rfl⟩,hp j x⟩
  · exact ⟨_,.inr ⟨j,.inr rfl⟩,hp.inverse j x⟩

theorem block_adj {S : Set (Links X d)} {i j : Port X} {L : Finset (Port X)}
    (h : Block (wiring b) S L) (hi : i ∈ L) (hj : j ∈ L) : Adj b i.2 j.2 := by
  cases h with
  | one =>
    rw [mem_singleton] at hi hj; rw [hi,hj]; exact .inl rfl
  | @two e =>
    obtain ⟨p,rfl⟩ := dual_node hi
    obtain ⟨s,rfl⟩ := dual_node hj
    rw [node_eq,node_eq];exact edge_adj b e p s

end PureHeat.Lattice
