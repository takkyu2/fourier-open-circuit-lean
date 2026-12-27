module

public import Heat.Tame
public import Heat.LocalCap

/-! Two-sided propagation of envelopes independent of all the angular data. -/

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

def Guarded (x : Relative d) (T t : ℝ) :=
  ∀ b v, Tame x T (fun o r z => rawAt z r t b v o)

theorem guarded_start (hd : dimensions d) (ht : 0 < T) (x : Relative d) :
    Guarded x T 0 := by
  have := prob_eq (Sites d) (Edge d) ht
  intro b v
  refine ⟨fun z => |port b v z.1|,
    ((port_L2 (E:=Edge d) (t:=fun _ => T) (fun _ => ht) b v).comp_measurePreserving
      measurePreserving_fst).abs,?_⟩
  filter_upwards [index_eventually v x] with o h r z _
  rw [rawAt,portAt,moveBy,Lattice.mesh,((dial o r).2.spacing hd).route_self]
  cases b <;> simp [port,startAt,noise,restrictGas,h]

theorem guarded_step (hd : dimensions d) (h : Guarded x T t) (k : Acceptable F)
    {D : ℝ → Events d} (m : ∀ r, Stage (D r))
    (e : ∀ r (y : Row d), moveBy r t u y = advanceRow (D r) F y) :
    Guarded x T u := by
  intro b v
  have p (j : Kind d) :
      Tame x T (fun o r z => bill (moveBy r 0 t (startAt z)) (through b v j) o) :=
    (h false _).plus (h true _)
  have g : Tame x T (fun o r z => allowance (moveBy r 0 t (startAt z)) b v o) :=
    (h b v).plus (tame_sum univ (u:=fun j o r z =>
      bill (moveBy r 0 t (startAt z)) (through b v j) o) (fun j _ => p j))
  apply g.controls
  intro o r z hz
  rw [rawAt,← via hd r 0 t,e]
  have a : safe (moveBy r 0 t (startAt z) o) :=
    mesh_safe hd (dial o r).2 0 _ (restrict_safe o hz)
  exact (charge_cap k (m r) a b v).trans (le_abs_self _)

theorem guarded_iff (hd : dimensions d) (h : t ≤ u) (x : Relative d) (T : ℝ) :
    Guarded x T t ↔ Guarded x T u := by
  refine byIntervals (fun t u => Guarded x T t ↔ Guarded x T u) ?_
    (fun _ _ _ _ _ a b => a.trans b) h
  intro t u p q
  exact ⟨fun g => guarded_step hd g accept.1 (D:=fun r => scheduleAt r t u)
    (is_stage hd q) (forward hd p q),
    fun g => guarded_step hd g accept.2 (D:=fun r => scheduleAt r t u)
      (is_stage hd q) (reverse hd p q)⟩

theorem guarded (hd : dimensions d) (ht : 0 < T) (x : Relative d) (t : ℝ) :
    Guarded x T t := by
  rcases le_total 0 t with h|h
  · exact (guarded_iff hd h x T).mp (guarded_start hd ht x)
  exact (guarded_iff hd h x T).mpr (guarded_start hd ht x)

end PureHeat.Spatial
