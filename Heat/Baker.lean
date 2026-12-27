module

public import Heat.Tile

/-! Realization on one canonical pair. Reversal exchanges the two seed
coordinates. The value on a missing wall is only a measurable extension. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

open Row Grid Set Classical

variable {c : Code} {p : Pair} {z : State}

theorem Code.rev_rev (c : Code) : c.rev.rev = c := rfl
theorem Code.rev_d (c : Code) : c.rev.d = - c.d := by
  unfold Code.d delta Code.h Code.rev; dsimp; ring
theorem Code.rev_len (c : Code) : c.rev.len = c.len := length_symm _ _ _ _
theorem Code.total (c : Code) (p : Pair) : (c.hit p).1 + (c.hit p).2 = p.1 + p.2 := by
  dsimp [Code.hit]; ring

theorem patch.rev (hp : patch c p) : patch c.rev (c.hit p) := by
  refine ⟨hp.2.1,hp.1,?_,?_,?_⟩
  · rw [Code.total]; exact hp.2.2.1
  · have ⟨a,b⟩ := hp.2.2.2.1
    change (c.k : ℝ)*c.h < p.1 - c.d ∧ p.1 - c.d < (c.k : ℝ)*c.h + c.h
    unfold Code.d delta
    constructor <;> linarith
  · have e {i : ℕ} (hi : i < c.N) : ((c.N - 1 - i : ℕ) : ℝ) = c.N - 1 - (i:ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    have a := hp.2.2.2.2
    change p.2 + c.d ∈ strip c.h (c.N - 1 - c.k)
    simp only [strip, Set.mem_Ioo, e hp.1, e hp.2.1, Code.d, delta] at a ⊢
    constructor <;> linarith

theorem Code.segment_eq (c : Code) :
    segment c.r c.N c.j c.k = Ioo c.a (c.a+c.len) := by
  rw [segment, start_succ]; rfl

theorem Code.tape_ok (hc : 0 < c.len) (q : Pair) (hu : q.1 ∈ segment c.r c.N c.j c.k)
    (hv : q.2 ∈ unit) :
    (c.tape q).2 ∈ segment c.rev.r c.rev.N c.rev.j c.rev.k ∧ (c.tape q).1 ∈ unit := by
  rw [c.segment_eq,Set.mem_Ioo] at hu
  rw [c.rev.segment_eq, c.rev_len]
  change 0 < q.2 ∧ q.2 < 1 at hv
  refine ⟨⟨?_,?_⟩,div_pos (sub_pos.mpr hu.1) hc,(div_lt_iff₀ hc).2 (by linarith)⟩ <;>
    dsimp [Code.tape] <;> nlinarith

theorem flip_tile (ht : z ∈ tile c) : flip (c.act z) ∈ tile c.rev :=
  ⟨patch.rev ht.1,Code.tape_ok (patch.width ht.1).1 _ ht.2.1 ht.2.2⟩

theorem Code.inverse (h : 0 < c.len) (z : State) :
    flip (c.rev.act (flip (c.act z))) = z := by
  simp [flip, Code.act, Code.tape, Code.hit, rev_d, rev_len, rev_rev, h.ne', mul_div_cancel₀]

theorem scatter_tile (ht : z ∈ tile c) : scatter z = c.act z := by
  have h : regular z := ⟨c,ht⟩
  rw [scatter, dite_eq_left h, tile_unique h.choose_spec ht]

theorem flip_flip (z : State) : flip (flip z) = z := rfl

theorem undo (z : State) : backward (scatter z) = z := by
  by_cases hr : regular z
  · obtain ⟨c,h⟩ := hr
    rw [backward,scatter_tile h,scatter_tile (flip_tile h)]
    exact Code.inverse (patch.width h.1).1 _
  · simp only [backward,scatter,dite_eq_right hr,flip_flip]

theorem redo (z : State) : scatter (backward z) = z := by
  have h := congrArg flip (undo (flip z))
  exact h

theorem total (z : State) : (scatter z).1.1 + (scatter z).1.2 = z.1.1 + z.1.2 := by
  by_cases hr : regular z
  · obtain ⟨c,h⟩ := hr
    rw [scatter_tile h]; exact c.total _
  · rw [scatter,dite_eq_right hr]; rfl

theorem Code.delta_rat (c : Code) : c.d ∈ rationals :=
  rationals.mul_mem (rationals.sub_mem (natCast_mem rationals _) (natCast_mem rationals _))
    (rationals.div_mem (rationals.zpow_mem (ofNat_in 2) _)
      (rationals.mul_mem (ofNat_in 4096) (rationals.pow_mem (ofNat_in 2) _)))

theorem shift_irr {a x : ℝ} (hx : Irrational x) (ha : a ∈ rationals) : Irrational (x + a) := by
  obtain ⟨q,rfl⟩ := mem_rat.mp ha
  exact hx.add_ratCast q

theorem Code.fuel_out (hp : patch c p) (hf : fuel p) : fuel (c.hit p) := by
  refine ⟨hp.rev.cells.1,hp.rev.cells.2.1,?_,shift_irr hf.2.2.2.1 c.delta_rat,?_⟩
  · simp only [hit,sub_eq_add_neg]
    exact shift_irr hf.2.2.1 (rationals.neg_mem c.delta_rat)
  · rw [Code.total]; exact hf.2.2.2.2

theorem clean.scatter_clean (hz : clean z) : clean (scatter z) := by
  obtain ⟨c,ht⟩ := hz.regular
  have hp : patch c z.1 := ht.1
  have h := flip_tile ht
  rw [scatter_tile ht]
  refine ⟨Code.fuel_out hp hz.1,h.2.2,hp.rev.row.inside hp.rev.2.1 h.2.1,?_,?_⟩
  · change Irrational ((z.2.1 - c.a)/c.len)
    obtain ⟨q,hq⟩ := mem_rat.mp (show c.len ∈ rationals from length_rat _ _ _ _)
    have h0 : q ≠ 0 := by intro e; rw [e, Rat.cast_zero] at hq; exact hp.width.1.ne hq
    rw [← hq, sub_eq_add_neg]
    exact (shift_irr hz.2.2.2.1 (rationals.neg_mem (start_rat _ _ _ _))).div_ratCast h0
  · change Irrational (c.rev.a + c.len*z.2.2)
    obtain ⟨q,hq⟩ := mem_rat.mp (show c.len ∈ rationals from length_rat _ _ _ _)
    have h0 : q ≠ 0 := by intro e; rw [e, Rat.cast_zero] at hq; exact hp.width.1.ne hq
    rw [← hq, add_comm]
    exact shift_irr (hz.2.2.2.2.ratCast_mul h0) (start_rat _ _ _ _)

theorem clean.flip_clean (hz : clean z) : clean (flip z) :=
  ⟨hz.1,hz.2.2.1,hz.2.1,hz.2.2.2.2,hz.2.2.2.1⟩

theorem clean.backward_clean (hz : clean z) : clean (backward z) :=
  hz.flip_clean.scatter_clean.flip_clean

theorem scatter_shift (z : State) :
    (scatter z).1.1 - z.1.1 ∈ rationals ∧ (scatter z).1.2 - z.1.2 ∈ rationals := by
  by_cases hr : regular z
  · obtain ⟨c,h⟩ := hr
    rw [scatter_tile h]
    simpa [Code.act,Code.hit] using And.intro (rationals.neg_mem c.delta_rat) c.delta_rat
  · rw [scatter,dite_eq_right hr]; simp only [flip,sub_self]; exact ⟨rationals.zero_mem,rationals.zero_mem⟩

end PureHeat.Gate
