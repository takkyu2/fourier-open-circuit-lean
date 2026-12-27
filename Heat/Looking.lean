module

public import Heat.EdgeProbe

/-! Composition with forward and inverse lattice steps. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL.Probe


open PureHeat.Lattice
variable {d : ℕ} {X Y : Type} {b c : Moves X d} {m : Moves Y d}
    {F : Fin d → Finset X}

def hop (j : Fin d) (r : Bool) (b : Moves X d) := if r then b j else (b j).symm

theorem hop_map (p : X → Y) (h : ∀ j i, p (b j i) = m j (p i)) (j : Fin d)
    (r : Bool) (i : X) : p (hop j r b i) = hop j r m (p i) := by
  cases r
  · apply (m j).injective
    simp only [hop,Bool.false_eq_true,↓reduceIte,← h,Equiv.apply_symm_apply]
  · exact h j i

theorem hop_same (h : Rewire b c F) (j : Fin d) (r : Bool) (i : X) (hi : i ∉ F j) :
    hop j r b i = hop j r c i := by
  cases r
  · apply (c j).injective
    have e : b j ((b j).symm i) = c j ((b j).symm i) := by
      by_contra he
      exact hi (by simpa using (h j _ he).2.1)
    simp only [hop,Bool.false_eq_true,↓reduceIte,← e,Equiv.apply_symm_apply]
  · exact Classical.byContradiction (fun he => hi (h j i he).1)

def look (f : Probe d) (j : Fin d) (r : Bool) : Probe d where
  read b i := f.read b (hop j r b i)
  cont _ _ := f.cont ..
  bound := 3*f.bound
  pos := mul_nonneg (by norm_num) f.pos
  small _ _ _ := (f.small ..).trans (le_mul_of_one_le_left f.pos (by norm_num))
  covariant p e i y := by rw [f.covariant p e,hop_map p e]
  variation b x y := by
    rw [Equiv.sum_comp (hop j r b) (fun i => |f.read b i x-f.read b i y|)]
    exact (f.variation b x y).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left f.pos (by norm_num)) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => abs_nonneg _))
  defect {X} _ {b c F} h x := by
    have e := localized (F:=F) (u:=fun i => f.read c (hop j r b i) x)
      (v:=fun i => f.read c (hop j r c i) x) f.pos (fun _ => f.small ..)
      (fun _ => f.small ..) j (fun i hi => by rw [hop_same h j r i hi])
    refine (sum_le_sum fun i _ => abs_sub_le _ (f.read c (hop j r b i) x) _).trans ?_
    rw [sum_add_distrib,Equiv.sum_comp (hop j r b) (fun i => |f.read b i x-f.read c i x|)]
    linarith [f.defect h x]

end PureHeat.PL.Probe
