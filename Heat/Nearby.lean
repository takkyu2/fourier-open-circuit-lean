module

public import Heat.ConeData
public import Heat.Specific

/-! Local observables at fixed times. Finite dependence and convergence of mixed moments. -/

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

abbrev Notice (d : ℕ) := (l : Size d) → SitesOf l → Sample (geometry l) → ℝ

def see (f : Notice d) : Observable d := fun l i z => f l i (z.1,z.2.1)

def DependentOn (D : Finset (Sites d)) (f : Notice d) :=
  ∀ (o : Place d) (y w : Row d), shared o D y w →
    f o.size o.site (o.clock,y o) = f o.size o.site (o.clock,w o)

def baseLaw (T : ℝ) (l : Size d) := productLaw T (geometry l) (angles l)

structure Nearby (T : ℝ) (f : Notice d) : Prop where
  meas : ∀ l i, Measurable (f l i)
  lp : ∀ l i, MemLp (f l i) 2 (baseLaw T l)
  bound : ∀ x, Tame x T (prepare (see f))
  converges : ∀ x : Relative d, ∀ᵐ r ∂uniformTime, ∀ z : Input d, safe z.1 →
    Converges x (fun o => prepare (see f) o r z)
  near : ∀ᶠ D in atTop, DependentOn D f

theorem base_prob (ht : 0 < T) (l : Size d) : IsProbabilityMeasure (baseLaw T l) := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  unfold baseLaw productLaw
  infer_instance

variable {f h : Notice d}

theorem see_mp (ht : 0 < T) (l : Size d) :
    MeasurePreserving (Prod.map id Prod.fst) (actualLaw T l) (baseLaw T l) := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have m : MeasurePreserving Prod.fst (lawX (SitesOf l) d T) (Charges.law T l) :=
    measurePreserving_fst
  exact (MeasurePreserving.id _).prod m

theorem Nearby.reg (p : Nearby T f) (ht : 0 < T) : Regular T (see f) :=
  ⟨fun l i => (p.meas l i).comp (see_mp ht l).measurable,
   fun l i => (p.lp l i).comp_measurePreserving (see_mp ht l),p.bound,p.converges⟩

theorem Nearby.limit [NeZero d] (p : Nearby T f) (q : Nearby T h) (ht : 0 < T) :
    ∃ c, Tendsto (fun l => cov (baseLaw T l) (f l 0) (h l 0)) (volumes d) (𝓝 c) := by
  obtain ⟨c,k⟩ := (p.reg ht).limit (q.reg ht) ht
  refine ⟨c,Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  filter_upwards [k ε e] with l hl
  rw [Real.dist_eq,← cov_push (see_mp ht l) (p.meas l 0) (q.meas l 0)]
  exact hl 0

theorem DependentOn.reads (p : DependentOn D f) (o : Place d) :
    Reads (patchAt o D) (Gibbs.slice (f o.size o.site) o.clock) := by
  let row (x : Gas o.size) := Function.update (fun j : Place d => (0 : Gas j.size)) o x
  have h (x : Gas o.size) : row x o = x := Function.update_self ..
  intro x y a b
  have u := p o (row x) (row y) (by simpa only [shared,h] using And.intro a b)
  rw [h,h] at u
  exact u


theorem Nearby.plus (p : Nearby T f) (q : Nearby T h) :
    Nearby T (fun l i z => f l i z + h l i z) := by
  refine ⟨fun l i => (p.meas l i).add (q.meas l i),
    fun l i => (p.lp l i).add (q.lp l i),fun x => (p.bound x).plus (q.bound x),?_,?_⟩
  · intro x
    filter_upwards [p.converges x,q.converges x] with r a b z hz
    obtain ⟨_,k⟩ := a z hz
    obtain ⟨_,g⟩ := b z hz
    exact ⟨_,k.add g⟩
  filter_upwards [p.near,q.near] with D a b o y w k
  dsimp only
  rw [a o y w k,b o y w k]

theorem Nearby.scale (p : Nearby T f) (c : ℝ) :
    Nearby T (fun l i z => c * f l i z) := by
  refine ⟨fun l i => measurable_const.mul (p.meas l i),
    fun l i => (p.lp l i).const_mul _,fun x => (p.bound x).scale _,?_,?_⟩
  · intro x
    filter_upwards [p.converges x] with r a z hz
    obtain ⟨_,k⟩ := a z hz
    exact ⟨_,k.const_mul c⟩
  filter_upwards [p.near] with D a o y w k
  dsimp only
  rw [a o y w k]

theorem near_const (ht : 0 < T) (c : ℝ) :
    Nearby T (d:=d) (fun _ _ _ => c) :=
  ⟨fun _ _ => measurable_const,fun l _ => by have := base_prob ht l;exact memLp_const _,
    fun x => tame_const ht x c,
    fun _ => ae_of_all _ fun _ _ _ => ⟨c,tendsto_const_nhds⟩,
    Eventually.of_forall fun _ _ _ _ _ => rfl⟩

theorem near_sum {A : Type*} (ht : 0 < T) (I : Finset A) {F : A → Notice d}
    (p : ∀ j ∈ I, Nearby T (F j)) :
    Nearby T (fun l i z => ∑ j ∈ I, F j l i z) := by
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty];exact near_const ht _
  | @insert j S h ih =>
    simp_rw [sum_insert h]
    exact (p j (mem_insert_self ..)).plus (ih fun k hk => p k (mem_insert_of_mem hk))

theorem Nearby.mean [NeZero d] (p : Nearby T f) (ht : 0 < T) :
    ∃ c, Tendsto (fun l => avg (baseLaw T l) (f l 0)) (volumes d) (𝓝 c) := by
  simpa only [cov,avg,mul_one] using p.limit (near_const ht 1) ht

end PureHeat.Spatial
