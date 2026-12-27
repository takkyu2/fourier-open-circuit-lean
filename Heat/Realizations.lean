module

public import Heat.FixedScale
public import Heat.Distributed
public import Heat.FourierTwo

/-! The tested empirical fields and the actual bond and cut currents at each fixed macroscopic scale. -/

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

variable {ψ : Space d → ℝ} {τ : ℝ}

theorem realizes_heat (hd : dimensions d) (ht : 0 < U) (r : 0 < R) (τ : ℝ)
    (w : Continuous ψ) (m : HasCompactSupport ψ) : Realized U (heatTest ψ τ R) := by
  obtain ⟨B,_,b,_,q,_⟩ := test_bounds w m
  let I := windowSites d (B*R)
  have p := near_sum ht I (F:=fun v l i z =>
    ψ (position R v) * cellRead (R^2*τ) v l i z)
      (fun v _ => (near_cell hd ht (R^2*τ) v).scale _)
  refine ⟨_,p.scale ((1/R)^d),?_⟩
  filter_upwards [eventually_wide d (B*R)] with l h
  funext z
  rw [heatTest,torus_sum b.le r h q (fun i => Lattice.energy (geometry l) i (R^2*τ) z)]
  simp only [cellRead,home_reduce]
  rfl

theorem realizes_current (hd : dimensions d) (ht : 0 < U) (r : 0 < R) (τ : ℝ)
    (w : Continuous ψ) (m : HasCompactSupport ψ) (j : Fin d) :
    Realized U (currentTest ψ j τ R) := by
  obtain ⟨B,_,b,_,q,_⟩ := test_bounds w m
  let I := windowSites d (B*R)
  have p := near_sum ht I (F:=fun v l i z =>
    ψ (position R v) * ((1/R)*crossing (v,j,true) (R^2*τ) l i z))
      (fun v _ => ((near_crossing hd ht _ _).scale _).scale _)
  refine ⟨_,p.scale ((1/R)^d),?_⟩
  filter_upwards [eventually_wide d (B*R)] with l h
  funext z
  rw [currentTest,torus_sum b.le r h q
    (fun i => (1/R)*amountAt (geometry l) (i,j,true) (R^2*τ) z)]
  simp only [crossing,home_reduce]
  rfl

theorem realizes_bond (ht : 0 < U) (p : ℝ → Sites 1) (τ R : ℝ) :
    Realized U (physicalBond τ p R) := by
  refine ⟨_,(near_crossing (Or.inl rfl) ht (p R,0,true) (R^2*τ)).scale (1/R),?_⟩
  filter_upwards with l
  funext z
  simp only [crossing,home_reduce]
  rfl

open Cut

def sideAt (a : Segment) (τ R : ℝ) (j : Fin 2) : Notice 2 := fun l i z =>
  if a.normal j = 0 then 0 else (1/R)*∑ n ∈ range (number a R j),
    (hand (a.normal j):ℝ)*((1/R)*crossing (edgeStart a R j n,j,true) (R^2*τ) l i z)

theorem realizes_side (ht : 0 < U) (a : Segment) (τ R : ℝ) (j : Fin 2) :
    Nearby U (sideAt a τ R j) := by
  by_cases h : a.normal j = 0
  · unfold sideAt
    simp only [h,ite_true]
    exact near_const ht _
  unfold sideAt
  simp only [ite_eq_right h]
  exact (near_sum ht _ (F:=fun n l i z =>
    (hand (a.normal j):ℝ)*((1/R)*crossing (edgeStart a R j n,j,true) (R^2*τ) l i z))
      (fun _ _ => ((near_crossing (Or.inr rfl) ht _ _).scale _).scale _)).scale _

theorem realizes_cut (ht : 0 < U) (a : Segment) (τ R : ℝ) :
    Realized U (crossingHeat a τ R) := by
  refine ⟨_,near_sum ht univ (F:=sideAt a τ R) (fun _ _ => realizes_side ht _ _ _ _),?_⟩
  filter_upwards with l
  funext z
  simp only [crossingHeat,sideTotal,sideAt,crossing,home_reduce]
  rfl

end PureHeat.Spatial
