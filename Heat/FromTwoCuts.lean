module

public import Heat.BandRatio

/-! A local physical energy and its speed use the same two neighboring sections. -/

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

def rawAt (z : Input d) (r t : ℝ) (b : Bool) (v : Sites d) :=
  portAt (moveBy r 0 t (startAt z)) b v

def componentAt (z : Input d) (r t : ℝ) (b : Bool) (v : Sites d) (o : Place d) :=
  component (geometry o.size) (dial o r).1 b (siteMap o v) t (moveBy r 0 t (startAt z) o)

def slopeAt (z : Input d) (r t : ℝ) (b : Bool) (v : Sites d) (o : Place d) :=
  Lattice.rate (geometry o.size) (dial o r).1 b (siteMap o v) t (moveBy r 0 t (startAt z) o)

def spinAt (z : Input d) (r t : ℝ) (v : Sites d) (o : Place d) :=
  vel (geometry o.size) (dial o r).1 (siteMap o v) t (noise o z)

theorem raw_pos (hd : dimensions d) (hz : safe z.1) (r t : ℝ) (b : Bool)
    (v : Sites d) (o : Place d) : 0 < rawAt z r t b v o :=
  port_pos (mesh_safe hd (dial o r).2 0 t (restrict_safe o hz)) b (siteMap o v)

theorem raw_limit (hd : dimensions d) (x : Relative d) (t : ℝ) :
    ∀ᵐ r ∂uniformTime, ∀ z : Input d, ∀ b v, Settles x (rawAt z r t b v) := by
  filter_upwards [move_agrees hd x 0 t] with r h z b v
  exact (h _ (starts x z)).port b v

theorem smoothed (hd : dimensions d) (z : Input d) (r t : ℝ)
    (b : Bool) (v : Sites d) (o : Place d) :
    let c := pulseAt r t b v G o
    let w := pulseAt r t b v g o
    let p := rawAt z r (t-eps) b v o
    let q := rawAt z r (t+eps) b v o
    c ∈ Set.Icc (0:ℝ) 1 ∧ componentAt z r t b v o = (1-c)*p + c*q ∧
      slopeAt z r t b v o = w*(q-p) := by
  have k := wave_formula hd (dial o r).2 t b (siteMap o v) (moveBy r 0 t (startAt z) o)
  unfold front back moveBy Lattice.mesh at k
  dsimp only at k
  rw [((dial o r).2.spacing hd).via,((dial o r).2.spacing hd).via] at k
  exact k

end PureHeat.Spatial
