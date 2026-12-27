module

public import Heat.ReadVariance
public import Heat.ReadingMap

/-! A square-integrable test inherits the finite support of the observation map. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}

def sampledAt (J : Finset (Sites d)) (F : Reading J → ℝ) : Panel d :=
  fun _ i x => F (view J i x)

def localSum (T : ℝ) (J : Finset (Sites d)) (F : Reading J → ℝ) : Family d :=
  total (fluct T (sampledAt J F))

def LocalL2 (T : ℝ) (l : Size d) (J : Finset (Sites d)) (F : Reading J → ℝ) :=
  ∀ i, Square T (sampledAt J F l i)

theorem any_reads (F : Reading J → ℝ) (i : SitesOf l) (z : Env l) :
    Reads (front J i) (fiber (sampledAt J F l i) z) := by
  intro x y p q
  apply congrArg F
  ext1 j
  apply Subtype.ext
  let g : C(Reading J, ℝ) := ⟨fun r => (r j).1,continuous_subtype_val.comp (continuous_apply _)⟩
  exact cell_reads g i z x y p q

theorem LocalL2.fluctuate (p : LocalL2 T l J F) (ht : 0 < T) (i : SitesOf l) :
    Square T (fluct T (sampledAt J F) l i) :=
  (p i).fluctuation ht

theorem LocalL2.square (p : LocalL2 T l J F) (ht : 0 < T) :
    Square T (localSum T J F l) := by
  refine ⟨?_,memLp_finsetSum univ (fun i _ => (p.fluctuate ht i).lp)⟩
  exact Finset.measurable_fun_sum univ fun i _ => (p.fluctuate ht i).meas

def cellError (T : ℝ) (J : Finset (Sites d)) (F G : Reading J → ℝ) : Panel d :=
  fun l i x => fluct T (sampledAt J F) l i x - fluct T (sampledAt J G) l i x

theorem cellError_reads (F G : Reading J → ℝ) (i : SitesOf l) (z : Env l) :
    Reads (front J i) (fiber (cellError T J F G l i) z) := by
  intro x y p q
  exact congrArg₂ (· - ·) (congrArg (· - _) (any_reads F i z x y p q))
    (congrArg (· - _) (any_reads G i z x y p q))

end PureHeat.Charges
