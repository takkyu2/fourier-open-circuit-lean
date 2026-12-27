module

public import Heat.Address

/-! Open branch domains and their exceptional walls. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

open Row Grid Set

deriving instance Countable for Code

def clean (z : State) : Prop :=
  fuel z.1 ∧ z.2.1 ∈ unit ∧ z.2.2 ∈ unit ∧ Irrational z.2.1 ∧ Irrational z.2.2
def address (p : Pair) (r k : ℕ) : Code :=
  let h := mesh r (p.1+p.2)
  ⟨Int.log 2 (p.1+p.2),r,count p.1 p.2 h,cell p.1 h,k⟩

variable {c c' : Code} {p : Pair} {s x h : ℝ} {j : ℕ} {z : State}

theorem tile_open (c : Code) : IsOpen (tile c) := by
  refine IsOpen.prod ?_ (isOpen_Ioo.prod isOpen_Ioo)
  simp only [patch, ofPred_and]
  exact (isOpen_const).inter (isOpen_const.inter
    ((isOpen_Ioo.preimage (continuous_fst.add continuous_snd)).inter
      ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd))))

theorem Code.hpos (c : Code) : 0 < c.h := by unfold Code.h; positivity

theorem in_strip (hh : 0 < h) (hx : x ∈ strip h j) : 0 < x ∧ cell x h = j := by
  have hp := lt_of_le_of_lt (by positivity : 0 ≤ (j:ℝ) * h) hx.1
  refine ⟨hp,(Nat.floor_eq_iff (by positivity : 0 ≤ x / h)).2 ⟨?_,?_⟩⟩
  · exact (le_div_iff₀ hh).mpr hx.1.le
  · rw [div_lt_iff₀ hh, add_mul, one_mul]; exact hx.2

theorem patch.cells (hp : patch c p) :
    0 < p.1 ∧ 0 < p.2 ∧ cell p.1 c.h = c.j ∧ count p.1 p.2 c.h = c.N := by
  obtain ⟨hx,jx⟩ := in_strip c.hpos hp.2.2.2.1
  obtain ⟨hy,ky⟩ := in_strip c.hpos hp.2.2.2.2
  refine ⟨hx,hy,jx,?_⟩
  rw [count,jx,ky]
  have := hp.1
  omega

theorem patch.b_eq (hp : patch c p) : Int.log 2 (p.1+p.2) = c.b := by
  have h := hp.2.2.1
  have hs := add_pos hp.cells.1 hp.cells.2.1
  apply le_antisymm
  · apply Int.le_of_lt_add_one
    apply (Int.lt_zpow_iff_log_lt (by decide : 1 < (2:ℕ)) hs).mp
    simpa [zpow_add₀, mul_comm] using h.2
  · apply (Int.zpow_le_iff_le_log (by decide : 1 < (2:ℕ)) hs).mp
    simpa using h.1.le

theorem patch.mesh_eq (hp : patch c p) : mesh c.r (p.1+p.2) = c.h := by
  rw [mesh, scale, hp.b_eq]
  rfl

theorem patch.index (hp : patch c p) : address p c.r c.k = c := by
  unfold address
  simp only [hp.b_eq, hp.mesh_eq, hp.cells.2.2.1, hp.cells.2.2.2]

theorem patch.row (hp : patch c p) : GoodRow c.r c.N c.j := by
  have a := row_of_pos hp.cells.1 hp.cells.2.1 c.r
  rwa [hp.mesh_eq,hp.cells.2.2.1,hp.cells.2.2.2] at a

theorem patch.width (hp : patch c p) : 0 < c.len ∧ c.len < 1/2 :=
  good_length hp.row.1 hp.row.2.1 hp.1 hp.2.1

theorem tile_unique (h : z ∈ tile c) (h' : z ∈ tile c') : c = c' := by
  have p1 : patch c z.1 := h.1
  have p2 : patch c' z.1 := h'.1
  have a := p1.row.bounds p1.2.1 h.2.1
  have b := p2.row.bounds p2.2.1 h'.2.1
  have er := level_unique a b
  have eh := p1.mesh_eq.symm.trans ((congrArg (fun t => mesh t (z.1.1+z.1.2)) er).trans p2.mesh_eq)
  have ej := p1.cells.2.2.1.symm.trans ((congrArg (cell z.1.1) eh).trans p2.cells.2.2.1)
  have eN := p1.cells.2.2.2.symm.trans ((congrArg (count z.1.1 z.1.2) eh).trans p2.cells.2.2.2)
  have ek := p2.row.unique (eN ▸ p1.2.1 : c.k < c'.N) p2.2.1
    (u := z.2.1) (by rw [← er, ← ej, ← eN]; exact h.2.1) h'.2.1
  exact p1.index.symm.trans (by rw [er,ek,p2.index])

theorem fuel.address_patch (hp : fuel p) (r k : ℕ)
    (hk : k < count p.1 p.2 (mesh r (p.1+p.2))) : patch (address p r k) p := by
  let h := mesh r (p.1+p.2)
  have hh : 0 < h := mesh_pos _ _
  have inside {x : ℝ} (hx : 0 < x) (hi : Irrational x) : x ∈ strip h (cell x h) := by
    obtain ⟨lo,up⟩ := cell_spec hx.le hh
    exact ⟨lt_of_le_of_ne lo (ne_rat hi (rationals.mul_mem
      (natCast_mem rationals _) (mesh_rat _ _))).symm,up⟩
  have sc := scale_bounds (add_pos hp.1 hp.2.1)
  refine ⟨show cell p.1 h < count p.1 p.2 h by unfold count; omega,hk,
    ⟨lt_of_le_of_ne sc.1 (ne_rat hp.2.2.2.2
      (rationals.zpow_mem (ofNat_in 2) _)).symm,sc.2⟩,inside hp.1 hp.2.2.1,?_⟩
  change p.2 ∈ strip h (count p.1 p.2 h - 1 - cell p.1 h)
  rw [show count p.1 p.2 h - 1 - cell p.1 h = cell p.2 h by unfold count; omega]
  exact inside hp.2.1 hp.2.2.2.1

theorem clean.regular (hz : clean z) : regular z := by
  obtain ⟨r,lo,up⟩ := level_exists hz.2.1 hz.2.2.2.1
  obtain ⟨k,hk,hu⟩ := (row_of_pos hz.1.1 hz.1.2.1 r).cover hz.2.2.2.1 ⟨lo,up⟩
  exact ⟨address z.1 r k,hz.1.address_patch _ _ hk,hu,hz.2.2.1⟩

end PureHeat.Gate
