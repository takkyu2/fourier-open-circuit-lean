module

public import Heat.TapeAssemble

/-! Exact cancellation of one label on an internal canonical square. -/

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

namespace Term
variable {a : Tape d}

def offset (p : Term d) (a : Tape d) := (p.internal a).toSampleFn.avg coin

def remove (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) (a : Tape d) : Panel d :=
  p.term J P (insert a U) - p.offset a • p.term J P U

theorem remove_meas (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) (a : Tape d) (i : SitesOf l) :
    Measurable (p.remove J P U a l i) :=
  (p.term_meas J P _ i).sub (measurable_const.mul (p.term_meas J P _ i))

theorem erase_one (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (u : a ∉ U) (i : SitesOf l) (r : Set.InjOn (fun w : Tape d => (w.1,line w.2 l i))
      (↑(insert a U) : Set (Tape d))) (z : Env l) (x : Gas l) (q : ℝ) :
    p.term J P U l i (z,put a.1 (line a.2 l i) x q) = p.term J P U l i (z,x) := by
  simp only [term,script,jot,value,put_first,reread]
  refine congrArg (script (p.env J) P p.letters l i (z,x) * ·) (prod_congr rfl fun w hw => ?_)
  have h : (w.1,line w.2 l i) ≠ (a.1,line a.2 l i) :=
    fun e => u ((r (mem_insert_of_mem hw) (mem_insert_self _ _) e) ▸ hw)
  rw [other_seed h]

theorem remove_residue (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (u : a ∉ U) :
    ∀ᶠ l in volumes d, ∀ i z, Residue a.1 (1+1) (fiber (p.remove J P U a l i) z) := by
  filter_upwards [inject_tapes (insert a U)] with l r
  intro i z
  refine ⟨(p.remove_meas J P U a i).comp (measurable_const.prodMk measurable_id),?_,
    line a.2 l i,fun x _ => ?_⟩
  · intro x hx
    exact (abs_sub _ _).trans (add_le_add (p.term_bd _ _ _ i (z,x) hx)
      (prod_small ((p.internal a).toSampleFn.average_bound coin) (p.term_bd _ _ _ i (z,x) hx)))

  · simp only [fiber,remove,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p.term_insert J P u,
      p.erase_one J P u i (r i),reread,same_seed]
    have k : Integrable (p.internal a).ev coin :=
      Integrable.of_bound (p.internal a).meas.aestronglyMeasurable 1 (ae_of_all _ fun q =>
        (Real.norm_eq_abs _).trans_le ((p.internal a).bd q))
    rw [integral_sub (k.const_mul _) (integrable_const _),integral_const_mul]
    simp [offset,SampleFn.avg,mul_comm]

end Term

end PureHeat.Charges
