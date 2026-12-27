module

public import Heat.PhysicalSampling

/-! All local velocity pairs possess site-uniform thermodynamic limits. -/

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
variable {f g : Observable d}

structure Regular (T : ℝ) (f : Observable d) : Prop where
  meas : ∀ l i, Measurable (f l i)
  lp : ∀ l i, MemLp (f l i) 2 (actualLaw T l)
  bound : ∀ x, Tame x T (prepare f)
  converges : ∀ x : Relative d, ∀ᵐ r ∂uniformTime, ∀ z : Input d, safe z.1 →
    Converges x (fun o => prepare f o r z)

theorem Regular.local_mul (a : Regular T f) (b : Regular T g) (ht : 0 < T) :
    LocalTest T (prepare (f*g)) := by
  refine ⟨prepare_meas ht (fun l i => (a.meas l i).mul (b.meas l i)),?_,?_⟩
  · intro x
    obtain ⟨M,m,h⟩ := a.bound x
    obtain ⟨N,n,k⟩ := b.bound x
    refine ⟨_,m.integrable_mul n,?_⟩
    filter_upwards [h,k] with o s u r z q
    change |prepare f o r z * prepare g o r z| ≤ _
    rw [abs_mul]
    exact mul_le_mul (s r z q) (u r z q) (abs_nonneg _) ((abs_nonneg _).trans (s r z q))
  intro x
  filter_upwards [a.converges x,b.converges x] with r u v z h
  obtain ⟨_,p⟩ := u z h
  obtain ⟨_,k⟩ := v z h
  exact ⟨_,p.mul k⟩

theorem Regular.limit [NeZero d] (a : Regular T f) (b : Regular T g) (ht : 0 < T) :
    ∃ c, ∀ ε > 0, ∀ᶠ l in volumes d, ∀ i : SitesOf l,
      |cov (actualLaw T l) (f l i) (g l i)-c| < ε :=
  observable_limit (f:=f*g) ht (fun l i => (a.meas l i).mul (b.meas l i))
    (fun l i => (a.lp l i).integrable_mul (b.lp l i)) (a.local_mul b ht)

def speedObs (v : Sites d) (t : ℝ) : Observable d :=
  fun l i y => vel (geometry l) y.1.1 (recenter l i v) t y.2

theorem regular_spin (hd : dimensions d) (ht : 0 < T) (t : ℝ) (v : Sites d) :
    Regular T (speedObs v t) := by
  obtain ⟨L,k,p⟩ := smoothBound
  refine ⟨fun l i => Charges.vel_joint hd _ t,?_,fun x => tame_spin hd ht x t v,
    fun x => speed_limit hd x t v⟩
  intro l i
  exact Charges.unlift (F:=fun a => vel (geometry l) a.1 (recenter l i v) t) ht
    (Charges.vel_joint hd _ t) (Charges.vel_sq hd ht k p _ t).1

end PureHeat.Spatial
