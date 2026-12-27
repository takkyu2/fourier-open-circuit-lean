module

public import Heat.LocalWeight

/-! The local Boltzmann factor is bounded even when the perturbation changes sign. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

open Charges (Sector actualLaw Actual)


variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

open Stats
variable {f h : Notice d}

open Gibbs
variable {P : Temperature d} {c : ℝ}

def filled (S : Finset (SitesOf l)) (x : Gas l) : Gas l :=
  ((fun i => if i ∈ S then x.1.1 i else 0,fun i => if i ∈ S then x.1.2 i else 0),x.2)

theorem plus.fill {S : Finset (SitesOf l)} {x : Gas l} (p : plus x) : plus (filled S x) := by
  constructor
  · intro i
    exact ite_nonneg (p.1 _) le_rfl
  intro i
  exact ite_nonneg (p.2 _) le_rfl

theorem rest_empty (S : Finset (SitesOf l)) (x : Gas l) :
    rest c S (filled S x) = 0 := by
  unfold rest
  rw [sum_eq_zero (fun i h => by simp [filled,mem_compl.mp h]),mul_zero]

theorem patch_origin (D : Finset (Sites d)) (a : Lift l) :
    patchAt ⟨l,0,a⟩ D = ↑(D.image (reduce l)) := by
  simp only [patchAt,siteMap,home_reduce]

theorem copy (a : Lift l) (x : Gas l) (p : DependentOn D f) :
    f l 0 (a,filled (D.image (reduce l)) x) = f l 0 (a,x) := by
  have k := p.reads ⟨l,0,a⟩
  rw [patch_origin] at k
  exact k _ _ (fun i h => ⟨ite_eq_left (mem_coe.mp h),ite_eq_left (mem_coe.mp h)⟩)
    (fun e _ => ⟨rfl,rfl⟩)

theorem book_nonpos (hd : dimensions d) (g : Range P m U) (a : Lift l) {x : Gas l}
    (p : plus x) : book P U R l (a,x) ≤ 0 :=
  sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((profile_range g l R).beta_nonneg i)) (p.at_zero hd a i)

theorem Split.local_le (s : Split P U R c D f l) (hd : dimensions d)
    (g : Range P m U) (p : DependentOn D f) (a : Lift l) (x : Gas l) (b : plus x) :
    f l 0 (a,x) ≤ 0 := by
  have j := book_nonpos (R:=R) hd g a (b.fill (S:=D.image (reduce l)))
  rw [s _,copy _ _ p,rest_empty,add_zero] at j
  exact j

theorem rest_le (k : 0 ≤ c) (S : Finset (SitesOf l)) (x : Gas l) (b : plus x) :
    rest c S x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k)
    (sum_nonneg fun i _ => add_nonneg (b.1 i) (b.2 i))

theorem plus_base (ht : 0 < U) (l : Size d) :
    ∀ᵐ z ∂baseLaw U l, plus z.2 := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Wire l) ht
  have g : MeasurePreserving Prod.snd (baseLaw U l) (Charges.law U l) :=
    measurePreserving_snd
  filter_upwards [g.quasiMeasurePreserving.ae (Charges.gas_safe ht l)] with z p
  exact ⟨fun i => (p.1 i i).1.le,fun i => (p.1 i i).2.1.le⟩

end PureHeat.Spatial
