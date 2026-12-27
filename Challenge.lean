module

public import Mathlib

/-!
# Volume-first open heat transport on an autonomous lattice

The integer labels below describe a trajectory in canonical sections. The
two port energies are positive momenta. Each edge keeps its own real pair.
No random resampling occurs in the equations of motion. At a collision
the state on the positive side of the cut is used. `RegularAt` removes the
singular walls on the incoming and outgoing sides of every open chart.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology MeasureTheory
namespace PureHeat

/- Scattering rectangles and the canonical chart transition. -/
namespace Row
def D (N k : ℕ) : ℝ := 2 * k + 1 - (N : ℝ)
def Q (N k : ℕ) : ℝ := 3 * D N k ^ 2 - ((N : ℝ) ^ 2 - 1)
def alt (k : ℕ) : ℝ := (-1 : ℝ) ^ k
def bias (N : ℕ) : ℝ := if N % 2 = 0 then 0 else 1
def v (N k : ℕ) : ℝ := alt k - bias N / N
def size (N : ℕ) : ℝ := N - bias N / N
def z (N k : ℕ) : ℝ :=
  if N % 2 = 0 then -3 * D N k / ((N : ℝ)^2 - 1)
  else 5 * Q N k / (2 * N * ((N : ℝ)^2 - 4))
def w (r : ℕ) : ℝ := (1/2 : ℝ)^r / 2
def C (N j k : ℕ) : ℝ := (z N j * z N k - v N j * z N k - z N j * v N k) / size N
def length (r N j k : ℕ) : ℝ := w r / N + (1 - 2 * w r) * C N j k
end Row
namespace Grid
def delta (j k : ℕ) (h : ℝ) : ℝ := ((j : ℝ) - k) * h
end Grid
namespace Gate
open Row Grid
def base (r : ℕ) : ℝ := 1 - 2*w r
def start (r N j k : ℕ) : ℝ := base r + ∑ a ∈ range k, Row.length r N j a
def segment (r N j k : ℕ) : Set ℝ := Set.Ioo (start r N j k) (start r N j (k+1))
def unit : Set ℝ := Set.Ioo 0 1
abbrev Pair := ℝ × ℝ
abbrev State := Pair × Pair
structure Code where
  b : ℤ
  r : ℕ
  N : ℕ
  j : ℕ
  k : ℕ
def Code.rev (c : Code) : Code := ⟨c.b,c.r,c.N,c.k,c.j⟩
def Code.h (c : Code) : ℝ := (2 : ℝ)^c.b / (4096 * (2 : ℝ)^c.r)
def Code.d (c : Code) : ℝ := delta c.j c.k c.h
def Code.len (c : Code) : ℝ := Row.length c.r c.N c.j c.k
def Code.a (c : Code) : ℝ := start c.r c.N c.j c.k
def strip (h : ℝ) (j : ℕ) : Set ℝ := Set.Ioo (j*h) (j*h+h)
def patch (c : Code) (p : Pair) : Prop := c.j < c.N ∧ c.k < c.N ∧
  p.1 + p.2 ∈ Set.Ioo ((2:ℝ)^c.b) (2 * (2:ℝ)^c.b) ∧ p.1 ∈ strip c.h c.j ∧ p.2 ∈ strip c.h (c.N-1-c.j)
def tile (c : Code) : Set State := {p | patch c p} ×ˢ (segment c.r c.N c.j c.k ×ˢ unit)
def regular (z : State) : Prop := ∃ c, z ∈ tile c
def fuel (p : Pair) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ Irrational p.1 ∧ Irrational p.2 ∧ Irrational (p.1+p.2)
def Code.hit (c : Code) (p : Pair) : Pair := (p.1 - c.d,p.2 + c.d)
def Code.tape (c : Code) (q : Pair) : Pair := ((q.1 - c.a)/c.len, c.rev.a + c.len*q.2)
def Code.act (c : Code) (z : State) : State := (c.hit z.1,c.tape z.2)
def flip (z : State) : State := (z.1,z.2.swap)
def scatter (z : State) : State := if hz : regular z then hz.choose.act z else flip z
def backward (z : State) : State := flip (scatter (flip z))
abbrev Chart := Pair × State
def lift (a : Chart) : Chart := (a.1,scatter a.2)
def linear (c : Code) (v : Chart) : Chart := (v.1,v.2.1,v.2.2.1/c.len,c.len*v.2.2.2)
def omega (v w : Chart) : ℝ := v.1.1 * w.2.1.1 - w.1.1 * v.2.1.1 + (v.1.2 * w.2.1.2 - w.1.2 * v.2.1.2) +
    (v.2.2.1 * w.2.2.2 - w.2.2.1 * v.2.2.2)
open ProbabilityTheory
def coin : Measure ℝ := volume.restrict unit
def law (T : ℝ) : Measure ℝ := expMeasure T⁻¹
def joint (T : ℝ) : Measure State := ((law T).prod (law T)).prod (coin.prod coin)
end Gate
/- Disjoint simultaneous collisions and the autonomous clock. -/
structure Wiring (X E : Type*) where
  src : E → X
  dst : E → X
abbrev Field (X : Type*) := (X → ℝ) × (X → ℝ)
abbrev Config (X E : Type*) := Field X × Field E
namespace Wiring
variable {X E : Type*} (w : Wiring X E)
def get (s : Config X E) (e : E) : Gate.State := ((s.1.1 (w.src e),s.1.2 (w.dst e)),s.2.1 e,s.2.2 e)
def Matching (w : Wiring X E) (S : Set E) : Prop := S.InjOn w.src ∧ S.InjOn w.dst
def onPort (v : E → X) (S : Set E) (i : X) : Prop := ∃ e ∈ S, v e = i
def write (v : E → X) (S : Set E) (f : E → ℝ) (p : X → ℝ) (i : X) : ℝ :=
  if h : onPort v S i then f h.choose else p i
def update (S : Set E) (F : Gate.State → Gate.State) (s : Config X E) : Config X E :=
  let g := fun e => F (w.get s e)
  ((write w.src S (fun e => (g e).1.1) s.1.1,write w.dst S (fun e => (g e).1.2) s.1.2),
   (fun e => if e ∈ S then (g e).2.1 else s.2.1 e, fun e => if e ∈ S then (g e).2.2 else s.2.2 e))
end Wiring
namespace Clock
open Gate
variable {X E : Type*}
def step : ℝ := 1/8
def block (t : ℝ) : ℤ := ⌊8*t⌋
def tail (t : ℝ) := t - block t * step
def hit (a : E → ℝ) (t u : ℝ) : Set E := {e | ∃ m : ℤ, a e + m ∈ Set.Ioc t (t+u)}
def Spaced (w : Wiring X E) (a : E → ℝ) : Prop := ∀ e f, w.src e = w.src f ∨ w.dst e = w.dst f → ∀ m n : ℤ,
    |a e + m - (a f + n)| ≤ step → e = f ∧ m = n
abbrev World (X E : Type*) := ℝ × Config X E
def next (w : Wiring X E) (a : E → ℝ) (u : ℝ) (z : World X E) : World X E := (z.1+u,w.update (hit a z.1 u) scatter z.2)
def prev (w : Wiring X E) (a : E → ℝ) (u : ℝ) (z : World X E) : World X E :=
  (z.1-u,w.update (hit a (z.1-u) u) backward z.2)
def flow (w : Wiring X E) (a : E → ℝ) (u : ℝ) (z : World X E) : World X E :=
  let advance := if block u < 0 then prev w a step else next w a step
  next w a (tail u) (advance^[Int.natAbs (block u)] z)
def sectionAt (w : Wiring X E) (a : E → ℝ) (t u : ℝ) (s : Config X E) : Config X E := (flow w a u (t,s)).2
def route (w : Wiring X E) (a : E → ℝ) (t u : ℝ) := sectionAt w a t (u-t)
def returns (a : E → ℝ) (e : E) (t u : ℝ) : Finset ℤ := Ioc ⌊t - a e⌋ ⌊u - a e⌋
def input (w : Wiring X E) (a : E → ℝ) (t : ℝ) (e : E) (m : ℤ) (s : Config X E) :=
  w.get (route w a t (a e + m - step) s) e
end Clock
section
open Gate
variable {X E : Type*}
def ready (u : ℝ) : Prop := u ∈ Gate.unit ∧ Irrational u
def dry (p : Field X) : Prop := ∀ i j, fuel (p.1 i,p.2 j)
def safe (s : Config X E) : Prop := dry s.1 ∧ (∀ e, ready (s.2.1 e)) ∧ (∀ e, ready (s.2.2 e))
def stream (E : Type*) := Measure.infinitePi (fun _ : E => coin)
def momenta {X : Type*} (T : X → ℝ) : Measure (Field X) :=
  let p := Measure.infinitePi (fun i => law (T i))
  p.prod p
def sectionLaw {X : Type*} (E : Type*) (T : X → ℝ) : Measure (Config X E) := (momenta T).prod ((stream E).prod (stream E))
end
/- Periodic boxes and the infinite lattice. Each chart has two ports per cell. -/
namespace Lattice
open Clock Gate
variable {X : Type*} {d : ℕ}
abbrev Sites (d : ℕ) := Fin d → ℤ
abbrev Torus {d : ℕ} (L : Fin d → ℕ) := (i : Fin d) → ZMod (L i)
abbrev Links (X : Type*) (d : ℕ) := X × Fin d × Bool
abbrev Moves (X : Type*) (d : ℕ) := Fin d → Equiv.Perm X
def axes (d : ℕ) : Moves (Sites d) d := fun i => Equiv.addRight (Pi.single i 1)
def periodic {d : ℕ} (L : Fin d → ℕ) : Moves (Torus L) d := fun i => Equiv.addRight (Pi.single i 1)
def wiring (b : Moves X d) : Wiring X (Links X d) := ⟨Prod.fst,fun e => if e.2.2 then b e.2.1 e.1 else e.1⟩
def slot (e : Links X d) : ℕ := 2 * e.2.1.val + if e.2.2 then 1 else 0
def phase (d : ℕ) (a : X → ℝ) (e : Links X d) : ℝ := a e.1 + (slot e : ℝ) / (2 * d)
def short (b : Moves X d) (a : X → ℝ) : Prop := ∀ i x, |a (b i x) - a x| < 1/64
def dimensions (d : ℕ) : Prop := d = 1 ∨ d = 2
abbrev PhaseSpace (X : Type*) (d : ℕ) := Config X (Links X d)
def orbit (b : Moves X d) (a : X → ℝ) (t u : ℝ) (s : PhaseSpace X d) := sectionAt (wiring b) (phase d a) t u s
def RegularAt (b : Moves X d) (a : X → ℝ) (t : ℝ) (s : PhaseSpace X d) : Prop := ∀ (e : Links X d) (m : ℤ),
    let q := t - (phase d a e + m)
    (-1/32 ≤ q ∧ q < 0 → regular ((wiring b).get s e)) ∧ (0 ≤ q ∧ q ≤ 1/32 → regular (flip ((wiring b).get s e)))
def Complete (b : Moves X d) (a : X → ℝ) (s : PhaseSpace X d) : Prop := orbit b a 0 0 s = s ∧
  ∀ t : ℝ, RegularAt b a t (orbit b a 0 t s) ∧ (∀ u : ℝ, orbit b a t u (orbit b a 0 t s) = orbit b a 0 (t+u) s) ∧
    (∀ u ∈ Set.Icc 0 step, orbit b a 0 (t+u) s = (wiring b).update (hit (phase d a) t u) scatter (orbit b a 0 t s))
end Lattice
namespace Circuit
open Gate
variable {X E : Type*}
abbrev eqLaw (X E : Type*) (T : ℝ) := sectionLaw E (fun _ : X => T)
def port (b : Bool) (i : X) (z : Config X E) : ℝ := if b then z.1.2 i else z.1.1 i
def delta (q : Gate.State) := q.1.1 - (scatter q).1.1
variable [Fintype X]
def energy (s : Config X E) : ℝ := ∑ i, (s.1.1 i + s.1.2 i)
end Circuit
/- Smooth physical pulses across the change of chart. -/
namespace Band
open Clock Circuit
variable {X E : Type*}
def eps : ℝ := 1/32
def raw (x : ℝ) := expNegInvGlue (1-(x/eps)^2)
def mass := ∫ x in -eps..eps, raw x
def g (x : ℝ) := raw x / mass
def G (x : ℝ) := ∫ y in -eps..x, g y
def dG (x : ℝ) := G x - if 0 ≤ x then 1 else 0
def train (w : Wiring X E) (a : E → ℝ) (f : ℝ → ℝ) (e : E) (t u : ℝ) (s : Config X E) : ℝ :=
  ∑ m ∈ returns a e (u-eps) (u+eps), f (u - (a e + m)) * delta (input w a t e m s)
def current (w : Wiring X E) (a : E → ℝ) (e : E) (t : ℝ) := train w a g e t t
def partialFlow (w : Wiring X E) (a : E → ℝ) (e : E) (t : ℝ) := train w a dG e t t
variable [Fintype E]
def flux (w : Wiring X E) (a x : E → ℝ) (t : ℝ) (s : Config X E) : ℝ := ∑ e, x e * current w a e t s
end Band
/- Equilibrium response and the orthogonality criterion for invariant fields. -/
section
variable {Ω : Type*} [MeasurableSpace Ω]
def ms (μ : Measure Ω) (f : Ω → ℝ) := ∫ z, f z^2 ∂μ
def cov (μ : Measure Ω) (f g : Ω → ℝ) := ∫ z, f z * g z ∂μ
namespace Process
def angle : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
def shift (j : ℝ → Ω → ℝ) (t : ℝ) (p : ℝ × Ω) := j (p.1 + t) p.2
def K (μ : Measure Ω) (j : ℝ → Ω → ℝ) (r : ℝ) := cov μ (j 0) (j r)
abbrev half : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ))
def damp (s t : ℝ) := Real.exp (-s*t)
def lap (s : ℝ) (f : ℝ → ℝ) := ∫ t, damp s t * f t ∂half
def NoFixed (μ : Measure Ω) (j : ℝ → Ω → ℝ) : Prop := ∀ f : Ω → ℝ, Measurable f → MemLp f 2 μ →
    (∀ t, cov μ (j t) f = cov μ (j 0) f) → cov μ (j 0) f = 0
def Separate (μ : Measure Ω) (j k : ℝ → Ω → ℝ) := ∀ t u, cov μ (j t) (k u) = 0
end Process
namespace Stats
def avg (μ : Measure Ω) (f : Ω → ℝ) := ∫ z, f z ∂μ
def center (μ : Measure Ω) (f : Ω → ℝ) (z : Ω) := f z - avg μ f
def var (μ : Measure Ω) (f : Ω → ℝ) := ms μ (center μ f)
def cc (μ : Measure Ω) (f g : Ω → ℝ) := cov μ (center μ f) (center μ g)
structure Accuracy (μ : Measure Ω) (f : Ω → ℝ) (m ε : ℝ) : Prop where
  lp : MemLp f 2 μ
  bound : ms μ (fun z => f z - m) ≤ ε
end Stats
namespace Gibbs
open Stats
def tilt (μ : Measure Ω) (w : Ω → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (w x / avg μ w))
variable {X : Type*}
structure Range (T : X → ℝ) (m U : ℝ) : Prop where
  positive : 0 < m
  ordered : m ≤ U
  low : ∀ i, m ≤ T i
  high : ∀ i, T i ≤ U
def beta (U t : ℝ) := 1/t - 1/U
end Gibbs
end
namespace Lattice
open Clock Circuit Band Process
variable {X : Type*} {d : ℕ}
def wire (b : Moves X d) (side : Bool) (i : X) (j : Fin d) (k : Bool) : Links X d :=
  (if side && k then (b j).symm i else i,j,k)
abbrev mesh (b : Moves X d) (a : X → ℝ) := route (wiring b) (phase d a)
abbrev localWire (b : Moves X d) (side : Bool) (i : X) (p : Fin d × Bool) := wire b side i p.1 p.2
def orientation (side : Bool) : ℝ := if side then 1 else -1
def sumAt (b : Moves X d) (F : Links X d → ℝ) (side : Bool) (i : X) := ∑ p : Fin d × Bool, F (localWire b side i p)
def component (b : Moves X d) (a : X → ℝ) (side : Bool) (i : X) (t : ℝ) (z : PhaseSpace X d) : ℝ :=
  port side i z + orientation side * sumAt b (fun e => partialFlow (wiring b) (phase d a) e t z) side i
def rate (b : Moves X d) (a : X → ℝ) (side : Bool) (i : X) (t : ℝ) (z : PhaseSpace X d) : ℝ :=
  orientation side * sumAt b (fun e => current (wiring b) (phase d a) e t z) side i
def cell (b : Moves X d) (a : X → ℝ) (i : X) (t : ℝ) (z : PhaseSpace X d) : ℝ :=
  component b a false i t z + component b a true i t z
def bond (b : Moves X d) (a : X → ℝ) (i : X) (j : Fin d) := current (wiring b) (phase d a) (i,j,true)
open Real
def radius (x : ℝ) := √(x / π)
def radial (x v : ℝ) := (v / π) / (2 * radius x)
def omega (x : ℝ) := radius x * (2*π)
def spinX (x θ : ℝ) := radius x * cos (2*π*θ)
def spinP (x θ : ℝ) := -radius x * sin (2*π*θ)
def spinV (x v θ : ℝ) := radial x v * cos (2*π*θ) - omega x * sin (2*π*θ)
def oscillatorX (b : Moves X d) (a : X → ℝ) (i : X) (θ t : ℝ) (s : PhaseSpace X d) :=
  spinX (component b a true i t s) (θ+t)
def speed (b : Moves X d) (a : X → ℝ) (i : X) (θ t : ℝ) (s : PhaseSpace X d) :=
  spinV (component b a true i t s) (rate b a true i t s) (θ+t)
end Lattice
/- Physical heat current and the finite-volume open variational response. -/
namespace Lattice
open Clock Circuit Band Process
section
variable {X : Type*} {d : ℕ}
def drive (h : Fin d → ℝ) (e : Links X d) := if e.2.2 then h e.2.1 else 0
def normSq (h : Fin d → ℝ) := ∑ j, h j ^ 2
abbrev StateX (X : Type*) (d : ℕ) := PhaseSpace X d × (X → ℝ)
abbrev lawX (X : Type*) (d : ℕ) (T : ℝ) := (eqLaw X (Links X d) T).prod (stream X)
abbrev lawAll (X : Type*) (d : ℕ) (T : ℝ) := Process.angle.prod (lawX X d T)
def vel (b : Moves X d) (a : X → ℝ) (i : X) (t : ℝ) (z : StateX X d) :=
  if safe z.1 then speed b a i (z.2 i) t (mesh b a 0 t z.1) else 0
def displ (b : Moves X d) (a : X → ℝ) (i : X) (t : ℝ) (z : StateX X d) := oscillatorX b a i (z.2 i) t (mesh b a 0 t z.1)
abbrev Heights {X : Type*} {d : ℕ} (b : Moves X d) := {a : X → ℝ // short b a}
abbrev Sample {X : Type*} {d : ℕ} (b : Moves X d) := Heights b × PhaseSpace X d
def energy (b : Moves X d) (i : X) (t : ℝ) (x : Sample b) := cell b x.1.1 i t (mesh b x.1.1 0 t x.2)
def amountAt (b : Moves X d) (e : Links X d) (t : ℝ) (x : Sample b) :=
  ∫ u in (0:ℝ)..t, current (wiring b) (phase d x.1.1) e u (mesh b x.1.1 0 u x.2)
end
section
variable {X : Type*} [Fintype X] {d : ℕ}
def J (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t : ℝ) : PhaseSpace X d → ℝ := flux (wiring b) (phase d a) (drive h) t
def path (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t : ℝ) (s : PhaseSpace X d) :=
  J b a h t (route (wiring b) (phase d a) 0 t s)
abbrev base (X : Type*) (d : ℕ) (T : ℝ) := angle.prod (eqLaw X (Links X d) T)
def density (X : Type*) [Fintype X] (T : ℝ) : ℝ := Fintype.card X * T^2
def stationary (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) := shift (path b a h)
def green (T : ℝ) (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (s : ℝ) : ℝ :=
  lap s (K (base X d T) (stationary b a h)) / density X T
def correlation (T : ℝ) (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t : ℝ) :=
  K (base X d T) (stationary b a h) t / density X T
def averaged (T : ℝ) (b : Moves X d) (ν : Measure (Heights b)) (h : Fin d → ℝ) (t : ℝ) := ∫ a, correlation T b a.1 h t ∂ν
end
section
variable {X : Type*} {d : ℕ} [Fintype X]
def moving (b : Moves X d) (a : X → ℝ) (c : X → ℝ) (t : ℝ) (z : StateX X d) := ∑ i, c i * vel b a i t z
def heat (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t : ℝ) (z : StateX X d) := path b a h t z.1
end
section
variable {X : Type*} [Fintype X] {d : ℕ}
def thermal (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) := shift (heat b a h)
def stretch (b : Moves X d) (a : X → ℝ) (c : X → ℝ) := shift (moving b a c)
def openK (T : ℝ) (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (s : ℝ) : ℝ :=
  sInf (Set.range fun c => lap s (K (lawAll X d T)
    (fun t z => thermal b a h t z - stretch b a c t z))) / density X T
end
end Lattice
/- Lifted heights with a single common period cell. Integrating out each
static (l,r) rectangle gives the factor exp(-wall) for that bond. -/
namespace Lattice
open Clock Circuit Process Gibbs
variable {X : Type*} {d : ℕ}
def box (b : Moves X d) (o : X) : Set (X → ℝ) := {a | a o ∈ Set.Ioo 0 2 ∧ short b a}
def wall (x : ℝ) := x^2 / ((1/64:ℝ)^2 - x^2)
section
variable [Fintype X]
def reference (b : Moves X d) (o : X) : Measure (Heights b) := (volume.restrict (box b o)).comap Subtype.val
def angularWeight (b : Moves X d) (a : Heights b) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, wall (a.1 (b j i) - a.1 i))))
def angularRaw (b : Moves X d) (o : X) := (reference b o).withDensity (angularWeight b)
def angular (b : Moves X d) (o : X) := (angularRaw b o Set.univ)⁻¹ • angularRaw b o
def productLaw (U : ℝ) (b : Moves X d) (ν : Measure (Heights b)) := ν.prod (eqLaw X (Links X d) U)
def densityRatio (U : ℝ) (P : X → ℝ) (b : Moves X d) (x : Sample b) := Real.exp (∑ i, -(beta U (P i)) * energy b i 0 x)
def gibbs (U : ℝ) (P : X → ℝ) (b : Moves X d) (ν : Measure (Heights b)) := tilt (productLaw U b ν) (densityRatio U P b)
end
structure Size (d : ℕ) where
  L : Fin d → ℕ
  large : ∀ j, 3 ≤ L j
instance (R : Size d) (j : Fin d) : NeZero (R.L j) := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (R.large j))⟩
abbrev SitesOf (R : Size d) := Torus R.L
abbrev geometry (R : Size d) := periodic R.L
abbrev angles (R : Size d) := angular (geometry R) 0
def C (R : Size d) (T : ℝ) (h : Fin d → ℝ) := averaged T (geometry R) (angles R) h
def response (R : Size d) (T : ℝ) (h : Fin d → ℝ) (s : ℝ) := ∫ a, openK T (geometry R) a.1 h s ∂angles R
def DC (h : Fin d → ℝ) (f : ℝ → ℝ) : Prop := Tendsto f (𝓝[>] 0) (𝓝 (normSq h / 2)) ∧
  Tendsto (fun s => s * f s) (𝓝[>] 0) (𝓝 0)
def volumes (d : ℕ) : Filter (Size d) := ⨅ j, comap (fun l : Size d => (l.L j : ℝ)) atTop
def reduce (l : Size d) (x : Sites d) : SitesOf l := fun j => (x j : ZMod (l.L j))
def reprSite (l : Size d) (x : SitesOf l) : Sites d := fun j => (x j).valMinAbs
def bulkC (T : ℝ) (h : Fin d → ℝ) (t : ℝ) := limUnder (volumes d) (fun l => C l T h t)
end Lattice
/- Diffusive scaling, true local Gibbs weights and the physical tests. -/
namespace Lattice
open Real ProbabilityTheory Stats Gibbs
variable {X : Type*} {d : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def position (R : ℝ) (i : Sites d) : Space d := WithLp.toLp 2 (fun j => (i j:ℝ)/R)
def gaussian (x : Space d) (τ : ℝ) : Measure (Space d) :=
  ((stdGaussian (Space d)).map (fun z => sqrt (τ/2) • z)).map (fun z => z+x)
def theta (T : Space d → ℝ) (x : Space d) (τ : ℝ) := ∫ y, T y ∂gaussian x τ
abbrev Temperature (d : ℕ) := BoundedContinuousFunction (Space d) ℝ
def SlopeBound (T : Temperature d) (K : ℝ) := ∀ x y, |T x - T y| ≤ K*‖x-y‖
def bumpAt (j : Fin d) (x : Space d) (s : ℝ) : Space d := x + EuclideanSpace.single j s
def partialAt (f : Space d → ℝ) (x : Space d) (j : Fin d) := deriv (fun r => f (bumpAt j x r)) 0
def gradT (T : Temperature d) (x : Space d) (τ : ℝ) (j : Fin d) := partialAt (fun z => theta T z τ) x j
def Vgrad (T : Temperature d) (τ : ℝ) (j : Fin d) (x : Space d) := ∫ s in (0:ℝ)..τ, gradT T x s j
def sampled (T : Temperature d) (R : ℝ) (i : Sites d) := T (position R i)
def profile (l : Size d) (T : Temperature d) (R : ℝ) (i : SitesOf l) := sampled T R (reprSite l i)
abbrev localGibbs (l : Size d) (U : ℝ) (T : Temperature d) (R : ℝ) := gibbs U (profile l T R) (geometry l) (angles l)
def heatTest (ψ : Space d → ℝ) (τ R : ℝ) (l : Size d) (z : Sample (geometry l)) :=
  (1/R)^d * ∑ i, ψ (position R (reprSite l i)) * energy (geometry l) i (R^2*τ) z
def heatIntegral (T : Temperature d) (ψ : Space d → ℝ) (τ : ℝ) := 2 * ∫ x, ψ x * theta T x τ
def link (i : X) : Links X 1 := (i,0,true)
def MeanSquare (U : ℝ) (T : Temperature d) (F : ℝ → (l : Size d) → Sample (geometry l) → ℝ) (y : ℝ) :=
  ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ l in volumes d, Accuracy (localGibbs l U T R) (F R l) y ε
def physicalBond (τ : ℝ) (p : ℝ → Sites 1) (R : ℝ) (l : Size 1) (z : Sample (geometry l)) :=
  (1/R)*amountAt (geometry l) (link (reduce l (p R))) (R^2*τ) z
def continuum (T : Temperature d) (τ : ℝ) (j : Fin d) (y : Space d) := -(Vgrad T τ j y / 2)
def currentTest (ψ : Space d → ℝ) (j : Fin d) (τ R : ℝ) (l : Size d) (z : Sample (geometry l)) :=
  (1/R)^d * ∑ i, ψ (position R (reprSite l i)) * ((1/R)*amountAt (geometry l) (i,j,true) (R^2*τ) z)
def currentIntegral (T : Temperature d) (ψ : Space d → ℝ) (j : Fin d) (τ : ℝ) := ∫ x, ψ x * continuum T τ j x
variable {Ω : Type*}
def shiftFlow (b : Moves X d) (Z : Ω → Sample b) (θ : Ω → X → ℝ) (i : X) (t u : ℝ) (w : Ω) :=
  ∫ v in t..u, vel b (Z w).1.1 i v ((Z w).2,θ w)
abbrev Rotating (l : Size d) := Sample (geometry l) × (SitesOf l → ℝ)
abbrev physicalGibbs (l : Size d) (U : ℝ) (T : Temperature d) (R : ℝ) := (localGibbs l U T R).prod (stream (SitesOf l))
def changeAt (l : Size d) (i : SitesOf l) (R τ σ : ℝ) : Rotating l → ℝ :=
  shiftFlow (geometry l) Prod.fst Prod.snd i (R^2*τ) (R^2*σ)
end Lattice
namespace Response
open PureHeat.Lattice Stats
open scoped InnerProductSpace
variable {d : ℕ}
def susceptibility (l : Size d) (T t : ℝ) (i : SitesOf l) := (1/T^2)*cc (productLaw T (geometry l) (angles l))
    (Lattice.energy (geometry l) 0 0) (Lattice.energy (geometry l) i t)
def spectrum (l : Size d) (T R t : ℝ) (k : Space d) :=
  ∑ i, Complex.exp (↑(-⟪position R (reprSite l i),k⟫_ℝ) * Complex.I) * (susceptibility l T t i : ℂ)
end Response
/- Oriented finite open segment. The transverse coordinate indexes each
intersection and the longitudinal half-open convention fixes all ties. -/
namespace Cut
open PureHeat.Lattice
def hand (v : ℝ) : ℤ := if 0 < v then 1 else -1
def offset (R a v : ℝ) : ℝ := ⌈(hand v:ℝ)*(R*a)⌉ - (hand v:ℝ)*(R*a)
def level (R a v : ℝ) (n : ℕ) : ℤ := hand v * (⌈(hand v:ℝ)*(R*a)⌉ + n)
def hitTime (R a v : ℝ) (n : ℕ) := ((n:ℝ)+offset R a v)/(R*|v|)
def count (R a v L : ℝ) := ⌈R*|v| * L-offset R a v⌉₊
structure Segment where
  start : Space 2
  normal : Space 2
  length : ℝ
  unit : ‖normal‖ = 1
  nonneg : 0 ≤ length
def other (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0
def tangent (l : Segment) : Space 2 := WithLp.toLp 2 fun j => if j = 0 then -l.normal 1 else l.normal 0
def arc (l : Segment) (s : ℝ) := l.start + s • tangent l
def base (v x : ℝ) : ℤ := if 0 < v then ⌊x⌋ else ⌈x⌉-1
def touches (v x : ℝ) (k : ℤ) := if 0 < v then (k:ℝ) ≤ x ∧ x < k+1 else (k:ℝ) < x ∧ x ≤ k+1
def crosses (l : Segment) (R : ℝ) (j : Fin 2) (i : Sites 2) :=
  l.normal j ≠ 0 ∧ ∃ s ∈ Set.Ico 0 l.length, R*arc l s (other j) = i (other j) ∧ touches (l.normal j) (R*arc l s j) (i j)
def times (l : Segment) (R : ℝ) (j : Fin 2) := hitTime R (l.start (other j)) (tangent l (other j))
def number (l : Segment) (R : ℝ) (j : Fin 2) := count R (l.start (other j)) (tangent l (other j)) l.length
def edgeStart (l : Segment) (R : ℝ) (j : Fin 2) (n : ℕ) : Sites 2 :=
  fun k => if k = j then base (l.normal j) (R*arc l (times l R j n) j)
    else level R (l.start (other j)) (tangent l (other j)) n
def gate (l : Segment) (R : ℝ) (B : Size 2) (j : Fin 2) (n : ℕ) := (reduce B (edgeStart l R j n),j,true)
def sideTotal (l : Segment) (τ : ℝ) (j : Fin 2) (R : ℝ) (B : Size 2) (z : Sample (geometry B)) :=
  if l.normal j = 0 then (0:ℝ)
  else (1/R)*∑ n ∈ range (number l R j),
    (hand (l.normal j):ℝ) * ((1/R)*amountAt (geometry B) (gate l R B j n) (R^2*τ) z)
def crossingHeat (l : Segment) (τ R : ℝ) (B : Size 2) (z : Sample (geometry B)) := ∑ j, sideTotal l τ j R B z
def surfaceFlux (l : Segment) (T : Temperature 2) (τ : ℝ) :=
  -(1/2:ℝ) * ∫ s in (0:ℝ)..l.length, ∑ j, l.normal j * Vgrad T τ j (arc l s)
def crossChange (l : Segment) (B : Size 2) (j : Fin 2) (R τ σ : ℝ) (x : Rotating B) :=
  if l.normal j = 0 then (0:ℝ)
  else ∑ n ∈ range (number l R j),
    ((hand (l.normal j):ℝ)*(1/R)*(1/R))*changeAt B (reduce B (edgeStart l R j n)) R τ σ x
end Cut
/- Mixed entries retain time order. A free phase selects either real or imaginary part. -/
namespace Reply
open PureHeat.Lattice
variable {X : Type*} {d : ℕ} [Fintype X]
def mixed (T : ℝ) (b : Moves X d) (a : X → ℝ) (x h : Fin d → ℝ) (t : ℝ) :=
  cov (base X d T) (stationary b a x 0) (stationary b a h t) / density X T
def entry (l : Size d) (T : ℝ) (x h : Fin d → ℝ) (t : ℝ) := ∫ a, mixed T (geometry l) a.1 x h t ∂angles l
def ordered (T : ℝ) (x h : Fin d → ℝ) (t : ℝ) := limUnder (volumes d) (fun l => entry l T x h t)
def coefficient (x h : Fin d → ℝ) := ∑ j, x j * h j / 2
def bulkHeat (T R t : ℝ) (k : Space d) := limUnder (volumes d) fun l => Response.spectrum l T R t k
end Reply
def Process.primitive (f : ℝ → ℝ) (t : ℝ) := ∫ r in 0..t, f r
namespace Frequency
open Reply Real
variable {d : ℕ}
def osc (T : ℝ) (x h : Fin d → ℝ) (θ ω t : ℝ) := cos (θ+ω*t)*ordered T x h t
def partialSum (T : ℝ) (x h : Fin d → ℝ) (θ ω : ℝ) := Process.primitive (osc T x h θ ω)
def harmonic (T : ℝ) (x h : Fin d → ℝ) (θ ω : ℝ) := limUnder atTop (partialSum T x h θ ω)
end Frequency
/- Physical fields and per-volume fluctuations, including the static marks. -/
namespace Stats
variable {X E : Type*}
abbrev Port (X : Type*) := Bool × X
def pick (p : Field X) (u : Port X) := if u.1 then p.2 u.2 else p.1 u.2
def value (u : Port X) (s : Config X E) := pick s.1 u
end Stats
section
open PureHeat.Lattice Stats
variable {X E : Type*} {d : ℕ}
namespace Lattice
def project (p : Sites d → X) (e : Links (Sites d) d) : Links X d := (p e.1,e.2)
end Lattice
namespace Reply
def projectPort (p : Sites d → X) (i : Port (Sites d)) : Port X := (i.1,p i.2)
end Reply
namespace PL
def move (i : X) (t : ℝ) (x : X → ℝ) := x + fun _ => t-x i
def gap (i j : X) (x : X → ℝ) := x j-x i
def centered (x : Sites d → ℝ) := fun v => x v - x 0
def recenter (l : Size d) (i : SitesOf l) := fun v => reduce l v + i
def relativeTo (l : Size d) (i : SitesOf l) (x : SitesOf l → ℝ) := centered (x ∘ recenter l i)
namespace Probe
def clip (x : ℝ) := max (-1) (min 1 x)
theorem clip_bd (x : ℝ) : |clip x| ≤ 1 := abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
end Probe
end PL
namespace Charges
open Clock Circuit PL
variable {l : Size d}
def turn (x : Config X E) : Config X E := (x.1,x.2.swap)
def face (b : Bool) (s : Config X E) := if b then s else turn s
def seed (b : Bool) (e : E) (s : Config X E) : ℝ := (face b s).2.2 e
abbrev Lift (l : Size d) := Heights (geometry l)
def uniformTime : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Set.Ioc 0 2)
def tickMod (x : ℝ) : ℝ := 2 * Int.fract (x/2)
def reset (a : Lift l) (t : ℝ) : Lift l := ⟨move 0 t a.1,by
    intro j i
    simpa only [move,Pi.add_apply,add_sub_add_right_eq_sub] using a.2 j i⟩
def rotate (t : ℝ) (a : Lift l) := reset a (tickMod (a.1 0-t))
abbrev Mark (d : ℕ) := Fin (2*d+1) → ℝ
abbrev Labels (l : Size d) := SitesOf l → Mark d
abbrev Env (l : Size d) := Lift l × Labels l
abbrev Gas (l : Size d) := PhaseSpace (SitesOf l) d
abbrev Box (l : Size d) := Env l × Gas l
def labelLaw (l : Size d) : Measure (Labels l) := Measure.infinitePi (fun _ : SitesOf l => stream (Fin (2*d+1)))
def base (l : Size d) := (angles l).prod (labelLaw l)
abbrev law (T : ℝ) (l : Size d) := eqLaw (SitesOf l) (Links (SitesOf l) d) T
def equilibrium (T : ℝ) (l : Size d) := (base l).prod (law T l)
def rename (t : ℝ) (z : Env l) : Env l := (rotate t z.1,z.2)
def path (t u : ℝ) (z : Env l) (x : Gas l) : Gas l := mesh (geometry l) z.1.1 t u x
def advance (t : ℝ) (x : Box l) : Box l := (rename t x.1,path 0 t x.1 x.2)
abbrev volumeOf (l : Size d) : ℝ := Fintype.card (SitesOf l)
abbrev Family (d : ℕ) := ∀ l : Size d, Box l → ℝ
abbrev Window (l : Size d) := SitesOf l → Box l → ℝ
def innerV (T : ℝ) (F G : Box l → ℝ) := cov (equilibrium T l) F G / volumeOf l
def sqV (T : ℝ) (F : Box l → ℝ) := ms (equilibrium T l) F / volumeOf l
structure Square (T : ℝ) (F : Box l → ℝ) : Prop where
  meas : Measurable F
  lp : MemLp F 2 (equilibrium T l)
abbrev Wire (l : Size d) := Links (SitesOf l) d
abbrev ColumnAt (l : Size d) := SitesOf l → Wire l
abbrev Panel (d : ℕ) := ∀ l : Size d, Window l
abbrev ColumnFamily (d : ℕ) := ∀ l : Size d, ColumnAt l
abbrev Idx (d : ℕ) := Port (Sites d)
abbrev Edge (d : ℕ) := Links (Sites d) d
def loc (a : Idx d) (l : Size d) (i : SitesOf l) := Reply.projectPort (PL.recenter l i) a
def line (j : Edge d) : ColumnFamily d := fun l i => project (PL.recenter l i) j
section
variable {I : Type*} [Fintype I]
def totalOf {Ω : Type*} (g : I → Ω → ℝ) (x : Ω) := ∑ i, g i x
end
def total (W : Panel d) : Family d := fun l => totalOf (W l)
def InL2 (T : ℝ) (X : Family d) := ∀ᶠ l in volumes d, Square T (X l)
structure Bounded (T : ℝ) (Y : Family d) : Prop where
  sq : InL2 T Y
  bound : ∃ C > 0, ∀ᶠ l in volumes d, sqV T (Y l) ≤ C
def Environmental (Y : Family d) := ∀ l z x y, Y l (z,x) = Y l (z,y)
def redraw (t : ℝ) (z : Env l) : Env l := (reset z.1 t,z.2)
def repaint (t : ℝ) (x : Box l) : Box l := (rename (-t) x.1,x.2)
def projectClock (F : Box l → ℝ) (x : Box l) := ∫ t, F (repaint t x) ∂uniformTime
def period (Y : Family d) : Family d := fun l => projectClock (Y l)
def Frozen (Y : Family d) := Environmental Y ∧ ∀ l t z x, Y l (redraw t z,x) = Y l (z,x)
def mass (T : ℝ) (d : ℕ) : Family d := fun l x =>
  Circuit.energy x.2 - 2*volumeOf l*T
def heatPair (T : ℝ) (X : Family d) (l : Size d) := innerV T (X l) (mass T d l)
def shift (s : ℝ) (X : Family d) : Family d := fun l x => X l (advance s x)
def Fixed (T : ℝ) (X : Family d) := ∀ s, Tendsto (fun l => sqV T (fun x => X l x - shift s X l x)) (volumes d) (𝓝 0)
def Near (T : ℝ) (X : Family d) (S : Set (Family d)) :=
  ∀ δ > 0, ∃ Y ∈ S, ∀ᶠ l in volumes d, sqV T (fun x => X l x-Y l x) ≤ δ
def envBasis (T : ℝ) (A : Set (Family d)) : Set (Family d) :=
  {Y | Y ∈ A ∧ Environmental Y ∧ (∀ l, Measurable (Y l)) ∧ Bounded T Y}
def stationarySpan (T : ℝ) (A : Set (Family d)) := Submodule.span ℝ (period '' envBasis T A)
abbrev Tape (d : ℕ) := Bool × Edge d
def ports (J : Finset (Sites d)) : Finset (Idx d) := univ ×ˢ J
def slots (J : Finset (Sites d)) : Finset (Tape d) := univ ×ˢ (J ×ˢ univ)
abbrev Sensor (J : Finset (Sites d)) := Unit ⊕ (↥J × Fin d) ⊕ (↥J × Fin (2*d+1)) ⊕ ↥(ports J) ⊕ ↥(slots J)
abbrev Reading (J : Finset (Sites d)) := Sensor J → Set.Icc (-1:ℝ) 1
def fenced (x : ℝ) : Set.Icc (-1:ℝ) 1 := ⟨PL.Probe.clip x,abs_le.mp (PL.Probe.clip_bd x)⟩
def view (J : Finset (Sites d)) (i : SitesOf l) (x : Box l) : Reading J
  | .inl _ => fenced (tickMod (x.1.1.1 i)/2)
  | .inr (.inl (v,j)) => fenced (PL.gap v.1 (axes d j v.1) (PL.relativeTo l i x.1.1.1))
  | .inr (.inr (.inl (v,j))) => fenced (x.1.2 (PL.recenter l i v.1) j)
  | .inr (.inr (.inr (.inl a))) => fenced (Real.exp (-value (loc a.1 l i) x.2))
  | .inr (.inr (.inr (.inr b))) => fenced (seed b.1.1 (line b.1.2 l i) x.2)
def cellRead (J : Finset (Sites d)) (F : C(Reading J, ℝ)) : Panel d := fun _ i x => F (view J i x)
def fluct (T : ℝ) (W : Panel d) : Panel d := fun l i x => W l i x - ∫ y, W l i (x.1,y) ∂law T l
def cylinder (T : ℝ) (J : Finset (Sites d)) (F : C(Reading J, ℝ)) : Family d := total (fluct T (cellRead J F))
def localSet (T : ℝ) (𝒜 : Set (Family d)) : Set (Family d) :=
  {Y | Y = mass T d ∨ Y ∈ envBasis T 𝒜 ∨ ∃ J F, Y = cylinder T J F}
def localSpan (T : ℝ) (𝒜 : Set (Family d)) := Submodule.span ℝ (localSet T 𝒜)
def LocalField (T : ℝ) (𝒜 : Set (Family d)) (X : Family d) := InL2 T X ∧ Near T X (localSpan T 𝒜 : Set (Family d))
end Charges
end
section
open PureHeat.Lattice Process
namespace Charges
variable {d : ℕ} {l : Size d}
def Invisible (T : ℝ) (X Y : Family d) := Tendsto (fun l => innerV T (X l) (Y l)) (volumes d) (𝓝 0)
def phi (z : Env l) (i : SitesOf l) := Int.fract (z.2 i 0 - z.1.1 i)
abbrev Actual (l : Size d) := StateX (SitesOf l) d
def state (x : Box l) : Actual l := (x.2,phi x.1)
def hot (h : Fin d → ℝ) (t : ℝ) : Family d := fun l x => heat (geometry l) x.1.1.1 h t (state x)
def velocity (i : SitesOf l) (t : ℝ) (x : Box l) := vel (geometry l) x.1.1.1 i t (state x)
def drift (c : SitesOf l → ℝ) (t : ℝ) (x : Box l) := ∑ i, c i * velocity i t x
abbrev Compensation (d : ℕ) := ∀ l : Size d, SitesOf l → ℝ
def FiniteStretch (c : Compensation d) := ∃ B : ℝ, ∀ᶠ l in volumes d, (∑ i, c l i ^ 2) ≤ volumeOf l * B
def extension (c : Compensation d) (t : ℝ) : Family d := fun l => drift (c l) t
def current (l : Size d) (h : Fin d → ℝ) (t : ℝ) := hot h t l
def adjusted (l : Size d) (h : Fin d → ℝ) (c : SitesOf l → ℝ) (t : ℝ) (x : Box l) := current l h t x - drift c t x
def lag (T : ℝ) (h : Fin d → ℝ) (l : Size d) (c : SitesOf l → ℝ) (t : ℝ) :=
  K (equilibrium T l) (adjusted l h c) t / density (SitesOf l) T
def boxInf (T : ℝ) (h : Fin d → ℝ) (l : Size d) (s : ℝ) := sInf (Set.range fun c => Process.lap s (lag T h l c))
def costs (T : ℝ) (h : Fin d → ℝ) (s : ℝ) : Set ℝ := {q | ∃ c : Compensation d, FiniteStretch c ∧ ∃ f : ℝ → ℝ,
    (∀ t, Tendsto (fun l => lag T h l (c l) t) (volumes d) (𝓝 (f t))) ∧ Process.lap s f = q}
def bulkOpen (T : ℝ) (h : Fin d → ℝ) (s : ℝ) := sInf (closure (costs T h s))
def vCorr (T : ℝ) (i : SitesOf l) (t : ℝ) := cov (equilibrium T l) (velocity i 0) (velocity i t)
def vLimit (d : ℕ) (T t : ℝ) := limUnder (volumes d) (fun l => vCorr T (0 : SitesOf l) t)
def strength (c : Compensation d) (l : Size d) := (∑ i, c l i ^ 2) / volumeOf l
def adjustedBulk (T : ℝ) (h : Fin d → ℝ) (B t : ℝ) := bulkC T h t + B * vLimit d T t / T^2
end Charges
end
namespace Spatial
open PureHeat.Lattice Stats
variable {d : ℕ}
def Iterated (U : ℝ) (P : Temperature d) (F : ℝ → (l : Size d) → Sample (geometry l) → ℝ) (a : ℝ) :=
  ∃ w : ℝ → ℝ, (∀ R > 0, Tendsto (fun l =>
    ms (localGibbs l U P R) (fun z => F R l z - a)) (volumes d) (𝓝 (w R))) ∧ Tendsto w atTop (𝓝 0)
end Spatial
namespace Clock
variable {E : Type*}
def active (a : E → ℝ) (t u : ℝ) : Set E := {e | ∃ m : ℤ, a e + m ∈ Set.Ioc t u}
end Clock
namespace Mechanics
open PureHeat.Lattice Clock Circuit Band
open Charges (Gas Wire)
variable {d : ℕ} {l : Size d}
abbrev MainEdge (l : Size d) := SitesOf l × Fin d
abbrev Frame (l : Size d) := Field (SitesOf l) × Gas l × Field (MainEdge l)
def skew (q p r s : ℝ) := q*s - r*p
def form (x y : Frame l) := (∑ i, (skew (-x.1.1 i) (x.2.1.1.1 i) (-y.1.1 i) (y.2.1.1.1 i)
       + skew (x.1.2 i) (x.2.1.1.2 i) (y.1.2 i) (y.2.1.1.2 i))) +
  (∑ e, skew (x.2.1.2.1 e) (x.2.1.2.2 e) (y.2.1.2.1 e) (y.2.1.2.2 e)) +
   ∑ b, skew (x.2.2.1 b) (x.2.2.2 b) (y.2.2.1 b) (y.2.2.2 b)
def H (x : Frame l) := Circuit.energy x.2.1
def wind (l : Size d) : Frame l := ((fun _ => -1,fun _ => 1),0,0)
def jumpDist (a : SitesOf l → ℝ) (b : MainEdge l) := a (geometry l b.2 b.1) - a b.1
def broad (a : SitesOf l → ℝ) (b : MainEdge l) := Real.exp (-wall (jumpDist a b))
def clearBox (l : Size d) : Set (Frame l) := {x | short (geometry l) x.1.1 ∧ ∀ b : MainEdge l,
    x.2.2.1 b ∈ Set.Ioo 0 (broad x.1.1 b) ∧ x.2.2.2 b ∈ Gate.unit}
def legal (ξ : Gas l) := (∀ i, 0 < ξ.1.1 i ∧ 0 < ξ.1.2 i) ∧ ∀ e, ξ.2.1 e ∈ Gate.unit ∧ ξ.2.2 e ∈ Gate.unit
def window (a : SitesOf l → ℝ) (w : ℝ) := active (phase d a) (-w) w
def clear (a : SitesOf l → ℝ) (t : ℝ) := ∀ e : Wire l, ∀ n : ℤ, t - phase d a e ≠ n
def width (n : ℕ) := eps + eps / (n+2)
def replaceGas (x : Frame l) (ξ : Gas l) : Frame l := (x.1,ξ,x.2.2)
def go (t u : ℝ) (x : Frame l) := replaceGas x (mesh (geometry l) x.1.1 t u x.2.1)
def fit (x : Frame l) := x ∈ clearBox l ∧ legal x.2.1
def sound (x : Frame l) := fit x ∧ RegularAt (geometry l) x.1.1 0 x.2.1
def loadGate (e : Wire l) (ξ : Gas l) := (wiring (geometry l)).get ξ e
open Gate (regular)
def domain (w : ℝ) (l : Size d) : Set (Frame l) := {x | fit x ∧ clear x.1.1 (-w) ∧ clear x.1.1 w ∧
    ∀ e ∈ window x.1.1 w, regular (loadGate e x.2.1)}
abbrev Turns (l : Size d) := Option (SitesOf l) → ℤ
abbrev Origin (l : Size d) := Option (SitesOf l) → ℚ
def readAngle (x : Frame l) : Option (SitesOf l) → ℝ
  | none => x.1.1 0 / 2
  | some i => x.1.2 i
def deck (k : Turns l) (x : Frame l) : Frame l := ((fun i => x.1.1 i - (k none : ℝ)*2,fun i => x.1.2 i - k (some i)),x.2)
def laps (b : Origin l) (x : Frame l) : Turns l := fun i => ⌊readAngle x i - b i⌋
def wrap (b : Origin l) (x : Frame l) := deck (laps b x) x
def sector (b : Origin l) := {x : Frame l | ∀ i, readAngle x i ∈ Set.Ioo (b i:ℝ) (b i+1)}
def moveClock (s : ℝ) (x : Frame l) : Frame l := x + s • wind l
structure State (l : Size d) where
  val : Frame l
  ok : sound val
  gauge : wrap 0 val = val
abbrev Index (l : Size d) := ℕ × Origin l
abbrev radius (a : Index l) := width a.1
def model (a : Index l) := domain (radius a) l ∩ sector a.2
def read (a : Index l) (p : State l) := wrap a.2 (go 0 (-(radius a)) p.val)
def evolve (x : Frame l) (t : ℝ) := moveClock t (go 0 t x)
def total (p : State l) := H p.val
open scoped Manifold
open TopologicalSpace
def partE (b : Bool) (i : SitesOf l) (p : State l) := component (geometry l) p.val.1.1 b i 0 p.val.2.1
def siteE (i : SitesOf l) (p : State l) := partE false i p + partE true i p
def edgeJ (i : SitesOf l) (j : Fin d) (p : State l) := bond (geometry l) p.val.1.1 i j 0 p.val.2.1
def posX (i : SitesOf l) (p : State l) := spinX (partE true i p) (p.val.1.2 i)
def momP (i : SitesOf l) (p : State l) := spinP (partE true i p) (p.val.1.2 i)
def Bracket (F G : Frame l → ℝ) (x : Frame l) (q : ℝ) := ∃! v, (∀ w, form v w = fderiv ℝ G x w) ∧ fderiv ℝ F x v = q
def Physical (U : Frame l → State l) (x : Frame l) := (∑ i, siteE i (U x)) = total (U x) ∧ ∀ i : SitesOf l,
    (∀ o, 0 < partE o i (U x) ∧ ContDiffAt ℝ (⊤ : ℕ∞) (partE o i ∘ U) x) ∧
    Real.pi * (posX i (U x)^2 + momP i (U x)^2) = partE true i (U x) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (posX i ∘ U) x ∧ ContDiffAt ℝ (⊤ : ℕ∞) (momP i ∘ U) x ∧
    (∀ j, Bracket (posX i ∘ U) (posX j ∘ U) x 0 ∧ Bracket (momP i ∘ U) (momP j ∘ U) x 0 ∧
      Bracket (posX i ∘ U) (momP j ∘ U) x (if i = j then 1 else 0)) ∧ ∀ j, ContDiffAt ℝ (⊤ : ℕ∞) (edgeJ i j ∘ U) x ∧
      Bracket (siteE (geometry l j i) ∘ U) (siteE i ∘ U) x (edgeJ i j (U x))
def Observed (x : Frame l) (t : ℝ) (p : State l) :=
  let z := mesh (geometry l) x.1.1 0 t x.2.1
  ∀ i, siteE i p = cell (geometry l) x.1.1 i t z ∧ posX i p = oscillatorX (geometry l) x.1.1 i (x.1.2 i) t z ∧
    ∀ j, edgeJ i j p = bond (geometry l) x.1.1 i j t z
def Canonical (l : Size d) := ∃ A : ChartedSpaceCore (Frame l) (State l),
    (letI := A.toTopologicalSpace
     letI := A.toChartedSpace
     T2Space (State l) ∧ SecondCountableTopology (State l) ∧ IsManifold 𝓘(ℝ,Frame l) ⊤ (State l)) ∧
    (∀ α, ∃ e ∈ A.atlas, e.toFun = read α ∧ e.target = model α) ∧
    (∀ e ∈ A.atlas, ∀ x ∈ e.target, total (e.symm x) = H x) ∧
    (∀ e ∈ A.atlas, ∀ f ∈ A.atlas, ∀ x ∈ (e.symm.trans f).source, ∀ v w,
      let D := fderiv ℝ (e.symm.trans f) x
      form (D v) (D w) = form v w) ∧ (∀ e ∈ A.atlas, ∀ x ∈ e.target, Physical e.symm x) ∧
    ∀ T > 0, ∀ W : Gas l → ENNReal, ∀ᵐ ξ ∂(Charges.law T l).withDensity W,
      ∀ x ∈ clearBox l, x.2.1 = ξ → ∃ z : ℝ → State l, ∀ t,
        (z t).val = wrap 0 (evolve x t) ∧ Observed x t (z t) ∧ ∀ e ∈ A.atlas, z t ∈ e.source →
        ∀ v, HasDerivAt (e ∘ z) v t ↔ ∀ w, form v w = fderiv ℝ (total ∘ e.symm) (e (z t)) w
end Mechanics
namespace Mechanics
open PureHeat.Lattice Clock Circuit
open Charges (Gas Labels Box Lift rotate)
variable {d : ℕ} {l : Size d} {I : Type}
def cube (I : Type) := {v : I → ℝ | ∀ i, v i ∈ Gate.unit}
def inside (l : Size d) := {x : Frame l | x.1.1 0 ∈ Set.Ioo 0 2 ∧ x.1.2 ∈ cube (SitesOf l) ∧ fit x}
def liouville (l : Size d) := volume.restrict (inside l)
def densityCell (P : SitesOf l → ℝ) (x : Frame l) :=
  ENNReal.ofReal (Real.exp (∑ i, -(cell (geometry l) x.1.1 i 0 x.2.1 / P i)))
def thermal (P : SitesOf l → ℝ) := (liouville l).withDensity (densityCell P)
def ensemble (P : SitesOf l → ℝ) := (thermal P Set.univ)⁻¹ • thermal P
def dilateCube (D : I → ℝ) (u : I → ℝ) := fun i => D i * u i
def halves (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2*d) := finSumFinEquiv.trans (finCongr (two_mul _).symm)
def leftIndex (j : Fin d) := (halves d (.inl j)).succ
def rightIndex (j : Fin d) := (halves d (.inr j)).succ
def splitLabels (z : Labels l) : (SitesOf l → ℝ) × Field (MainEdge l) :=
  (fun i => z i 0,fun b => z b.1 (leftIndex b.2),fun b => z b.1 (rightIndex b.2))
abbrev Drum (l : Size d) := Field (MainEdge l)
abbrev Circle (l : Size d) := SitesOf l → ℝ
def deploy (u : Circle l) (z : Drum l) : Drum l := (dilateCube (broad u) z.1,z.2)
def coordinates (z : Box l) : Frame l := ((z.1.1.1,Charges.phi z.1),z.2,deploy z.1.1.1 (splitLabels z.1.2).2)
def asLift (a : Circle l) : Lift l :=
  ⟨if short (geometry l) a then a else 0,by
    split
    · assumption
    simp [short]⟩
def extract (x : Frame l) : Rotating l := ((asLift x.1.1,x.2.1),x.1.2)
def motion (t : ℝ) (x : Frame l) : Frame l := (((rotate t (asLift x.1.1)).1,fun i => Int.fract (x.1.2 i + t)),
    mesh (geometry l) (asLift x.1.1).1 0 t x.2.1,x.2.2)
end Mechanics
namespace Spatial
open PureHeat.Lattice Stats
variable {d : ℕ}
def Regularization (T : Temperature d) (A : ℝ → Temperature d) (m U b : ℝ) :=
  (∀ R, Gibbs.Range (A R) m U ∧ HasCompactSupport (fun x => A R x - b)) ∧
  ∀ R ≥ 1, ∃ f : Space d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x,
    f x ∈ Set.Icc (0:ℝ) 1 ∧ (‖x‖ ≤ R^2 → f x = 1) ∧ (R^2+1 ≤ ‖x‖ → f x = 0) ∧ A R x = b + f x * (T x-b)
def Ordered (U : ℝ) (A : ℝ → Temperature d) (F : ℝ → (l : Size d) → Sample (geometry l) → ℝ) (a : ℝ) :=
  ∃ w : ℝ → ℝ, (∀ R > 0, Tendsto (fun l =>
    ms (localGibbs l U (A R) R) (fun z => F R l z - a)) (volumes d) (𝓝 (w R))) ∧ Tendsto w atTop (𝓝 0)
end Spatial
namespace Mechanics
variable {d : ℕ} {l : Lattice.Size d}
def HamiltonPath (z : ℝ → State l) := ∀ t α, read α (z t) ∈ model α →
    ∃ v, HasDerivAt (read α ∘ z) v t ∧ ∀ w, form v w = fderiv ℝ H (read α (z t)) w
end Mechanics
namespace Bulk
open PureHeat.Lattice
variable {d : ℕ} {X : Type} {c : Moves X d}
abbrev Field (d : ℕ) := Sample (axes d)
def sweep (t : ℝ) (a : Heights (axes d)) : Heights (axes d) := ⟨PL.move 0 (Charges.tickMod (a.1 0-t)) a.1,by
    intro j i
    simpa only [PL.move,Pi.add_apply,add_sub_add_right_eq_sub] using a.2 j i⟩
def act (t : ℝ) (z : Field d) : Field d := (sweep t z.1,mesh (axes d) z.1.1 0 t z.2)
def localRatio (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d)) (z : Field d) :=
  Real.exp (∑ i ∈ K, (1/b-1/P i)*energy (axes d) i 0 z)
abbrev Record (d : ℕ) := ℝ × ℝ × ℝ × (Fin d × Bool → ℝ × ℝ)
def read (z : Sample c) (i : X) : Record d := (z.1.1 i,z.2.1.1 i,z.2.1.2 i,fun e => (z.2.2.1 (i,e),z.2.2.2 (i,e)))
def observe (J : Finset (Sites d)) (f : Sites d → X) (z : Sample c) : ↥J → Record d := fun i => read z (f i.1)
end Bulk
/- Palomar's independent comparison targets. The only open slots in this file
are exactly the named problems in comparator.json. Solution.lean redeclares
and proves them without importing this module. -/
namespace Main
open PureHeat.Lattice Process Stats
/-- Open charts carry the canonical form. The two-sided collision preserves energy and each Gibbs measure. -/
theorem canonical_scattering (T : ℝ) (ht : 0 < T) : MeasurePreserving Gate.scatter (Gate.joint T) (Gate.joint T) ∧
    (∀ z, Gate.backward (Gate.scatter z) = z ∧ Gate.scatter (Gate.backward z) = z ∧
      (Gate.scatter z).1.1 + (Gate.scatter z).1.2 = z.1.1 + z.1.2) ∧ ∀ a : Gate.Chart, Gate.regular a.2 →
      ContDiffAt ℝ ⊤ Gate.lift a ∧ ∀ v w, Gate.omega (fderiv ℝ Gate.lift a v)
        (fderiv ℝ Gate.lift a w) = Gate.omega v w := by sorry
/-- One full set for every short height field and every real time on a countable lattice. -/
theorem complete_sections {d : ℕ} (hd : dimensions d) {X : Type} [Countable X]
    (b : Moves X d) (T : X → ℝ) (ht : ∀ i, 0 < T i) (W : PhaseSpace X d → ENNReal) :
    (∀ᵐ s ∂sectionLaw (Links X d) T, safe s ∧ ∀ a, short b a → Complete b a s) ∧
    (∀ᵐ s ∂(sectionLaw (Links X d) T).withDensity W, ∀ a, short b a → Complete b a s) := by sorry
/-- Equilibrium invariance, physical continuity equation and real displacement velocity. -/
theorem autonomous_flow {d : ℕ} (hd : dimensions d) {X : Type} [Countable X]
    (b : Moves X d) (a : X → ℝ) (ha : short b a) (T : ℝ) (ht : 0 < T) : (∀ r t, MeasurePreserving (mesh b a r t)
      (Circuit.eqLaw X (Links X d) T) (Circuit.eqLaw X (Links X d) T)) ∧ ∀ z : PhaseSpace X d, safe z →
      Complete b a z ∧ ∀ i r t, (∀ p, 0 < component b a p i t (mesh b a r t z)) ∧
        HasDerivAt (fun u => cell b a i u (mesh b a r u z))
          (∑ j, (bond b a ((b j).symm i) j t (mesh b a r t z) - bond b a i j t (mesh b a r t z))) t ∧
        ∀ φ, HasDerivAt (fun u => oscillatorX b a i φ u (mesh b a r u z)) (speed b a i φ t (mesh b a r t z)) t := by sorry
/-- Completeness under every periodic local Gibbs law including a spatially varying initial temperature. -/
theorem gibbs_flow {d : ℕ} (hd : dimensions d) (l : Size d)
    {T : Temperature d} {m U : ℝ} (g : Gibbs.Range T m U) (R : ℝ) :
    IsProbabilityMeasure (angles l) ∧ IsProbabilityMeasure (localGibbs l U T R) ∧
    ∀ᵐ x ∂localGibbs l U T R, Complete (geometry l) x.1.1 x.2 := by sorry
/-- The physical energy is the whole Hamiltonian. Its conditional mean is independent of the height field. -/
theorem heat_capacity {d : ℕ} (hd : dimensions d) (l : Size d) (T : ℝ) (ht : 0 < T) (t : ℝ) :
    (∀ z : Sample (geometry l), ∑ i, energy (geometry l) i t z = Circuit.energy z.2) ∧
    ∀ ν : Measure (Heights (geometry l)), IsProbabilityMeasure ν →
      avg (productLaw T (geometry l) ν) (fun z => ∑ i, energy (geometry l) i t z) = 2 * Fintype.card (SitesOf l) * T ∧
      var (productLaw T (geometry l) ν) (fun z => ∑ i, energy (geometry l) i t z) =
        2 * Fintype.card (SitesOf l) * T^2 := by sorry
/-- Invariant fields have no current component. The stretch constraints decouple and zero compensation attains the infimum. -/
theorem open_constraints {d : ℕ} (hd : dimensions d) (l : Size d) {a : SitesOf l → ℝ} (ha : short (geometry l) a)
    (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    NoFixed (lawAll (SitesOf l) d T) (thermal (geometry l) a h) ∧
    (∀ c, NoFixed (lawAll (SitesOf l) d T) (stretch (geometry l) a c) ∧
      Separate (lawAll (SitesOf l) d T) (thermal (geometry l) a h) (stretch (geometry l) a c)) ∧
    ∀ s > 0, openK T (geometry l) a h s = green T (geometry l) a h s := by sorry
/-- Unique thermodynamic limit at fixed lag and at fixed positive Laplace argument, then κ = I/2 and D = 0. -/
theorem open_fourier {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    (∀ t, Tendsto (fun l => C l T h t) (volumes d) (𝓝 (bulkC T h t))) ∧
    (∀ s > 0, Tendsto (fun l => response l T h s) (volumes d) (𝓝 (lap s (bulkC T h)))) ∧
    (∀ s, 0 < s → s ≤ 1 → |lap s (bulkC T h) - normSq h / 2| ≤
      35 * Real.sqrt s * normSq h / 2) ∧ DC h (fun s => lap s (bulkC T h)) := by sorry
/-- Full heat density, tested jointly at finitely many nonnegative macroscopic times, with no cutoff on T. -/
theorem diffusion {d : ℕ} (hd : dimensions d) {T : Temperature d}
    {m U K : ℝ} (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K)
    {I : Type} [Finite I] (τ : I → ℝ) (ht : ∀ i, 0 ≤ τ i) (ψ : I → Space d → ℝ) (hψ : ∀ i, Continuous (ψ i))
    (hc : ∀ i, HasCompactSupport (ψ i)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ i,
      Accuracy (localGibbs l U T R) (heatTest (ψ i) (τ i) R l) (heatIntegral T (ψ i) (τ i)) ε := by sorry
/-- Continuous temperature, preservation of bounds and classical heat equation with diffusivity 1/4. -/
theorem heat_equation {d : ℕ} (T : Temperature d) (x : Space d) :
    theta T x 0 = T x ∧ Continuous (fun y : Space d × ℝ => theta T y.1 y.2) ∧
    (∀ a b, (∀ y, T y ∈ Set.Icc a b) → ∀ τ, theta T x τ ∈ Set.Icc a b) ∧
    ∀ τ > 0, (∀ j, DifferentiableAt ℝ (fun s => theta T (bumpAt j x s) τ) 0 ∧
      DifferentiableAt ℝ (deriv (fun s => theta T (bumpAt j x s) τ)) 0) ∧
      HasDerivAt (theta T x) ((1/4:ℝ)*∑ j, deriv (deriv (fun s => theta T (bumpAt j x s) τ)) 0) τ := by sorry
/-- Connected full equilibrium heat kernel on the diffusive scale, including equal time. -/
theorem structure_factor {d : ℕ} (hd : dimensions d)
    (T : ℝ) (ht : 0 < T) (τ : ℝ) (hτ : 0 ≤ τ) (k : Space d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ‖Response.spectrum l T R (R^2*τ) k - ↑(2 * Real.exp (-(‖k‖^2*τ/4)))‖ ≤ ε := by sorry
/-- Fourier law for spatial tests of a physical current component. The corresponding stretch flux vanishes. -/
theorem distributed_current {d : ℕ} (hd : dimensions d) {T : Temperature d} {m U K τ : ℝ} (g : Gibbs.Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) {ψ : Space d → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin d) :
    MeanSquare U T (currentTest ψ j τ) (currentIntegral T ψ j τ) ∧
    ∀ σ ≥ 0, ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ l in volumes d, Accuracy (physicalGibbs l U T R)
      (fun x => (1/R)^d * ∑ i, ψ (position R (reprSite l i)) * ((1/R)*changeAt l i R τ σ x)) 0 ε := by sorry
/-- One bond approaching any macroscopic point, and no stretch flow on this scale. -/
theorem bond_current {T : Temperature 1} {m U K τ : ℝ} (g : Gibbs.Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) {p : ℝ → Sites 1} {v : Space 1}
    (hp : Tendsto (fun R => position R (p R)) atTop (𝓝 v)) :
    MeanSquare U T (physicalBond τ p) (-(Vgrad T τ 0 v/2)) ∧
    ∀ σ ≥ 0, ∀ ε > 0, ∀ᶠ R in atTop, ∀ l : Size 1, ∀ i : SitesOf l,
      Accuracy (physicalGibbs l U T R) (fun x => (1/R)*changeAt l i R τ σ x) 0 ε := by sorry
/-- The enumeration is injective and contains exactly the transverse oriented bond crossings. -/
theorem crossings (l : Cut.Segment) (R : ℝ) (hr : 0 < R) (j : Fin 2) : Function.Injective (Cut.edgeStart l R j) ∧ ∀ i,
      Cut.crosses l R j i ↔ l.normal j ≠ 0 ∧ ∃ n ∈ range (Cut.number l R j), Cut.edgeStart l R j n = i := by sorry
/-- Physical flux through any oriented finite segment in the plane and vanishing stretch flow. -/
theorem segment_current (l : Cut.Segment) {T : Temperature 2} {m U K τ : ℝ} (g : Gibbs.Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) :
    MeanSquare U T (Cut.crossingHeat l τ) (Cut.surfaceFlux l T τ) ∧ ∀ σ ≥ 0, ∀ ε > 0, ∀ᶠ R in atTop, ∀ B : Size 2,
      Accuracy (physicalGibbs B U T R) (fun x => ∑ j, Cut.crossChange l B j R τ σ x) 0 ε := by sorry
/-- Ordered entries have their full volume limits and ordinary integrals with no Abel regulator. -/
theorem green_kubo {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (x h : Fin d → ℝ) :
    (∀ t, Tendsto (fun l => Reply.entry l T x h t) (volumes d) (𝓝 (Reply.ordered T x h t))) ∧
    Tendsto (fun M => ∫ t in (0:ℝ)..M, Reply.ordered T x h t) atTop (𝓝 (Reply.coefficient x h)) := by sorry
/-- Take all side lengths to infinity, remove the width, then take the frequency to zero. -/
theorem real_frequency {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (x h : Fin d → ℝ) (θ : ℝ) :
    (∀ ω, ∀ s > 0, Tendsto (fun l => lap s (fun t => Real.cos (θ+ω*t)*Reply.entry l T x h t))
      (volumes d) (𝓝 (lap s (Frequency.osc T x h θ ω)))) ∧
    (∀ ω ∈ Set.Icc (0:ℝ) (1/2), Tendsto (fun s => lap s (Frequency.osc T x h θ ω))
      (𝓝[>] 0) (𝓝 (Frequency.harmonic T x h θ ω))) ∧ TendstoUniformlyOn (fun M ω => Frequency.partialSum T x h θ ω M)
      (Frequency.harmonic T x h θ) atTop (Set.Icc (0:ℝ) (1/2)) ∧
    Tendsto (Frequency.harmonic T x h θ) (𝓝[>] 0) (𝓝 (Real.cos θ * Reply.coefficient x h)) := by sorry
/-- The inner thermodynamic limit exists separately, including time zero, for all fixed scales. -/
theorem iterated_heat_kernel {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (τ : ℝ) (hy : 0 ≤ τ) (k : Space d) :
    (∀ R t, 0 ≤ t → Tendsto (fun l => Response.spectrum l T R t k) (volumes d) (𝓝 (Reply.bulkHeat T R t k))) ∧
    Tendsto (fun R => Reply.bulkHeat T R (R^2*τ) k) atTop
      (𝓝 (↑(2*Real.exp (-(‖k‖^2*τ/4))):ℂ)) := by sorry
/-- All invariant fluctuations in the local completion are static up to a unique multiple of energy. -/
theorem fixed_subspace {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (A : Set (Charges.Family d)) :
    (∀ t (l : Size d), MeasurePreserving (Charges.advance t) (Charges.equilibrium T l) (Charges.equilibrium T l)) ∧
    (∀ l, Charges.sqV T (Charges.mass T d l) = 2*T^2) ∧
    (∀ Y ∈ Charges.stationarySpan T A, Charges.Frozen Y ∧ ∀ t, Charges.shift t Y = Y) ∧ ∀ X, Charges.LocalField T A X →
      (Charges.Fixed T X ↔ ∃! c : ℝ, Charges.Near T (X-c • Charges.mass T d) (Charges.stationarySpan T A : Set _)) ∧
      (∀ c : ℝ, Charges.Near T (X-c • Charges.mass T d) (Charges.stationarySpan T A : Set _) →
        Tendsto (Charges.heatPair T X) (volumes d) (𝓝 (c*(2*T^2)))) := by sorry
/-- On countably many sites only the indicated marginal absolute continuities are needed. -/
theorem local_absolute_continuity {d : ℕ} (hd : dimensions d) {I Ω : Type}
    [Countable I] [MeasurableSpace Ω] (T : ℝ) (ht : 0 < T) (b : Moves I d)
    (μ : Measure Ω) (f : Ω → PhaseSpace I d) (p : ∀ i j, QuasiMeasurePreserving (fun x => ((f x).1.1 i,(f x).1.2 j))
      μ ((Gate.law T).prod (Gate.law T)))
    (a : ∀ e, QuasiMeasurePreserving (fun x => (f x).2.1 e) μ Gate.coin)
    (c : ∀ e, QuasiMeasurePreserving (fun x => (f x).2.2 e) μ Gate.coin) :
    ∀ᵐ x ∂μ, safe (f x) ∧ ∀ h, short b h → Complete b h (f x) := by sorry
/-- With arbitrary Gibbs reweighting, one regular set carries the entire two-sided autonomous evolution. -/
theorem full_group {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (l : Size d) (W : Charges.Box l → ENNReal) :
    ∀ᵐ x ∂(Charges.equilibrium T l).withDensity W, Charges.advance 0 x = x ∧ ∀ t, safe (Charges.advance t x).2 ∧
      Complete (geometry l) (Charges.advance t x).1.1.1 (Charges.advance t x).2 ∧
      ∀ u, Charges.advance u (Charges.advance t x) = Charges.advance (t+u) x := by sorry
/-- Projection onto all invariant fluctuations vanishes for both physical currents. -/
theorem no_invariant_current {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T)
    (A : Set (Charges.Family d)) (X : Charges.Family d) (p : Charges.LocalField T A X) (q : Charges.Fixed T X) (t : ℝ) :
    (∀ h, Charges.Invisible T X (Charges.hot h t)) ∧
    (∀ c, Charges.FiniteStretch c → Charges.Invisible T X (Charges.extension c t)) := by sorry
/-- Infimum after the thermodynamic limit. Both orders agree for every positive Laplace parameter. -/
theorem open_minimum {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    (∀ l k t, cov (Charges.equilibrium T l) (Charges.current l k 0) (Charges.current l h t) /
      density (SitesOf l) T = Reply.entry l T k h t) ∧
    (∀ l c, Separate (Charges.equilibrium T l) (Charges.current l h) (Charges.drift c)) ∧
    (∀ s > 0, IsLeast (closure (Charges.costs T h s)) (lap s (bulkC T h)) ∧ Charges.bulkOpen T h s = lap s (bulkC T h) ∧
      Tendsto (fun l => Charges.boxInf T h l s) (volumes d) (𝓝 (Charges.bulkOpen T h s))) ∧
    DC h (Charges.bulkOpen T h) := by sorry
/-- The exact full stretch cost. Even the pointwise lag criterion forces convergence of the mean square compensation. -/
theorem stretch_spectrum {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    (∀ (c : Charges.Compensation d) (f : ℝ → ℝ),
      (∀ t, Tendsto (fun l => Charges.lag T h l (c l) t) (volumes d) (𝓝 (f t))) ↔
      ∃ B ≥ 0, Tendsto (Charges.strength c) (volumes d) (𝓝 B) ∧ f = Charges.adjustedBulk T h B) ∧
    (∀ s > 0, Charges.costs T h s = Set.Ici (Charges.bulkOpen T h s) ∧
      0 < lap s (Charges.vLimit d T) ∧ (∀ B, lap s (Charges.adjustedBulk T h B) =
        Charges.bulkOpen T h s + B*lap s (Charges.vLimit d T)/T^2)) ∧
    Tendsto (fun s => lap s (Charges.vLimit d T)) (𝓝[>] 0) (𝓝 0) := by sorry
/-- For any compact perturbation of a constant, first take actual volume limits of both mean square errors. -/
theorem iterated_tests {d : ℕ} (hd : dimensions d) {T : Temperature d} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) (p : HasCompactSupport fun x => T x-b)
    {ψ : Space d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin d) :
    Spatial.Iterated U T (heatTest ψ τ) (heatIntegral T ψ τ) ∧
    Spatial.Iterated U T (currentTest ψ j τ) (currentIntegral T ψ j τ) := by sorry
/-- Volume limit of the mean square error at one bond, then diffusive scaling. -/
theorem iterated_bond {T : Temperature 1} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) (p : HasCompactSupport fun x => T x-b)
    {i : ℝ → Sites 1} {v : Space 1} (hi : Tendsto (fun R => position R (i R)) atTop (𝓝 v)) :
    Spatial.Iterated U T (physicalBond τ i) (-(Vgrad T τ 0 v/2)) := by sorry
/-- Volume limit of the mean square error on an arbitrary oriented cut, then diffusive scaling. -/
theorem iterated_segment (l : Cut.Segment) {T : Temperature 2} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) (p : HasCompactSupport fun x => T x-b) :
    Spatial.Iterated U T (Cut.crossingHeat l τ) (Cut.surfaceFlux l T τ) := by sorry
/-- Periodic Darboux atlas, canonical oscillator and heat brackets, and Hamilton's equations at every real time. -/
theorem canonical_manifold {d : ℕ} (hd : dimensions d) (l : Size d) : Mechanics.Canonical l := by sorry
/-- Liouville volume, the full Gibbs density, stationarity at constant temperature, and almost sure completeness. -/
theorem liouville_gibbs {d : ℕ} (hd : dimensions d) (l : Size d) {P : SitesOf l → ℝ} {m U : ℝ} (g : Gibbs.Range P m U) :
    let μ := Mechanics.ensemble (fun _ : SitesOf l => U)
    0 < Mechanics.thermal P Set.univ ∧ Mechanics.thermal P Set.univ ≠ ⊤ ∧ IsProbabilityMeasure (Mechanics.ensemble P) ∧
    MeasurePreserving Mechanics.extract (Mechanics.ensemble P)
      ((gibbs U P (geometry l) (angles l)).prod (stream (SitesOf l))) ∧
    MeasurePreserving Mechanics.coordinates (Charges.equilibrium U l) μ ∧
    (∀ t, MeasurePreserving (Mechanics.motion t) (Mechanics.liouville l) (Mechanics.liouville l) ∧
      MeasurePreserving (Mechanics.motion t) μ μ ∧
      (∀ z : Charges.Box l, Mechanics.motion t (Mechanics.coordinates z) = Mechanics.coordinates (Charges.advance t z)) ∧
      ∀ x ∈ Mechanics.inside l, Mechanics.motion t x = Mechanics.wrap 0 (Mechanics.evolve x t)) ∧
    (∀ᵐ x ∂Mechanics.liouville l, x ∈ Mechanics.inside l ∧ safe x.2.1) ∧
    ∀ᵐ x ∂Mechanics.ensemble P, x ∈ Mechanics.inside l ∧ safe x.2.1 ∧
      ∀ t, Mechanics.sound (Mechanics.motion t x) ∧ safe (Mechanics.motion t x).2.1 ∧
        Mechanics.H (Mechanics.motion t x) = Mechanics.H x := by sorry
/-- The joint equilibrium height limit satisfies every strict constraint. All phases share one set of regular trajectories. -/
theorem infinite_gibbs {d : ℕ} (hd : dimensions d) : ∃ ρ : Measure (Sites d → ℝ), IsProbabilityMeasure ρ ∧
      (∀ f : (Sites d → ℝ) → ℝ, Continuous f → Tendsto
        (fun l => ∫ x, f (PL.centered (x.1 ∘ reduce l)) ∂angles l) (volumes d) (𝓝 (∫ x, f x ∂ρ))) ∧
      (∀ᵐ x ∂ρ, x 0 = 0 ∧ short (axes d) x) ∧
      ∀ T : Sites d → ℝ, (∀ i, 0 < T i) → ∀ W : ((Sites d → ℝ) × PhaseSpace (Sites d) d) → ENNReal,
      ∀ᵐ z ∂(ρ.prod (sectionLaw (Links (Sites d) d) T)).withDensity W, safe z.2 ∧
        ∀ t, short (axes d) (PL.move 0 t z.1) ∧ Complete (axes d) (PL.move 0 t z.1) z.2 := by sorry
/-- A smooth multiplier supported up to radius R²+1 and equal to one up to R². -/
theorem smooth_cutoff {d : ℕ} {T : Temperature d} {m U b : ℝ}
    (g : Gibbs.Range T m U) (hb : b ∈ Set.Icc m U) : ∃ A, Spatial.Regularization T A m U b := by sorry
/-- Actual volume limits for every such cutoff, with the uncut limiting density and heat flux. -/
theorem cutoff_tests {d : ℕ} (hd : dimensions d) {T : Temperature d} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) {A : ℝ → Temperature d} (p : Spatial.Regularization T A m U b)
    {ψ : Space d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin d) :
    Spatial.Ordered U A (heatTest ψ τ) (heatIntegral T ψ τ) ∧
    Spatial.Ordered U A (currentTest ψ j τ) (currentIntegral T ψ j τ) := by sorry
/-- A single physical bond in the same ordered limits. -/
theorem cutoff_bond {T : Temperature 1} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) {A : ℝ → Temperature 1} (p : Spatial.Regularization T A m U b)
    {i : ℝ → Sites 1} {v : Space 1} (hi : Tendsto (fun R => position R (i R)) atTop (𝓝 v)) :
    Spatial.Ordered U A (physicalBond τ i) (-(Vgrad T τ 0 v/2)) := by sorry
/-- Any oriented segment in the same ordered limits. -/
theorem cutoff_segment (l : Cut.Segment) {T : Temperature 2} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) {A : ℝ → Temperature 2} (p : Spatial.Regularization T A m U b) :
    Spatial.Ordered U A (Cut.crossingHeat l τ) (Cut.surfaceFlux l T τ) := by sorry
/-- Vanishing stretch flux for all bounded preparations and signed probes, uniformly in the volume. -/
theorem uniform_stretch {d : ℕ} (hd : dimensions d) {I : Type} (m U C : ℝ) {τ σ ε : ℝ}
    (ht : 0 ≤ τ) (hu : 0 ≤ σ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ T : Temperature d, Gibbs.Range T m U → ∀ l : Size d,
      ∀ (S : Finset I) (c : I → ℝ) (p : I → SitesOf l), ∑ i ∈ S, |c i| ≤ C/R →
      Accuracy (physicalGibbs l U T R) (fun x => ∑ i ∈ S, c i*changeAt l (p i) R τ σ x) 0 ε := by sorry
/-- The chart equations determine the entire Gibbs trajectory from the state at any real time. -/
theorem unique_trajectory {d : ℕ} (hd : dimensions d) (l : Size d)
    (x : Mechanics.Frame l) (p : x ∈ Mechanics.clearBox l) (h : safe x.2.1) :
    ∃ z : ℝ → Mechanics.State l, Mechanics.HamiltonPath z ∧ (z 0).val = Mechanics.wrap 0 x ∧
      (∀ t, (z t).val = Mechanics.motion t x ∧ Mechanics.Observed x t (z t)) ∧
      ∀ y, Mechanics.HamiltonPath y → ∀ t, (y t).val = (z t).val → y = z := by sorry
/-- The pushed reference volume on every actual chart domain is ordinary Liouville volume. -/
theorem chart_volume {d : ℕ} (hd : dimensions d) {l : Size d} (α : Mechanics.Index l) :
    let f := fun x : Mechanics.Frame l => Mechanics.wrap α.2 (Mechanics.go 0 (-Mechanics.radius α) x)
    (∀ p : Mechanics.State l, f p.val = Mechanics.read α p) ∧
    AEMeasurable f (Mechanics.liouville l) ∧ ((Mechanics.liouville l).map f).restrict (Mechanics.model α) =
      volume.restrict (Mechanics.model α) := by sorry
/-- An independent projection bound including all nonlocal square-integrable invariant families of bounded norm. -/
theorem all_invariant_fields {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T)
    (X : Charges.Family d) (p : Charges.Bounded T X) (q : Charges.Fixed T X) (t : ℝ) :
    (∀ h, Charges.Invisible T X (Charges.hot h t)) ∧
    (∀ c, Charges.FiniteStretch c → Charges.Invisible T X (Charges.extension c t)) := by sorry
/-- Total variation on every fixed window and membership in the fluctuation closure even for Borel readings. -/
theorem local_equilibrium {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (J : Finset (Sites d)) :
    ∃ μ : Measure (Charges.Reading J), IsProbabilityMeasure μ ∧
      (∀ ε > 0, ∀ᶠ l in volumes d, ∀ i : SitesOf l, ∀ F : Charges.Reading J → ℝ,
        Measurable F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
        |(∫ x, F (Charges.view J i x) ∂Charges.equilibrium T l) - ∫ y, F y ∂μ| ≤ ε) ∧
      ∀ F : Charges.Reading J → ℝ, Measurable F → ((∃ B, ∀ y, |F y| ≤ B) ∨ (MemLp F 2 μ ∧
        (∀ᶠ l in volumes d, MemLp (fun x => F (Charges.view J 0 x)) 2 (Charges.equilibrium T l)) ∧
        Tendsto (fun l => ms (Charges.equilibrium T l) (fun x => F (Charges.view J 0 x)))
          (volumes d) (𝓝 (ms μ F)))) → ∀ A, Charges.LocalField T A
        (Charges.total (Charges.fluct T (fun _ i x => F (Charges.view J i x)))) := by sorry
/-- The stationary infinite Gibbs flow, its invariant sigma-field, and the limit of finite temperature changes. -/
theorem infinite_preparation {d : ℕ} (hd : dimensions d) : ∃ ρ : Measure (Heights (axes d)), IsProbabilityMeasure ρ ∧
    ∀ b > 0, let μ := productLaw b (axes d) ρ
    IsProbabilityMeasure μ ∧ (∀ t, MeasurePreserving (Bulk.act t) μ μ) ∧
    (∀ W : Bulk.Field d → ENNReal, ∀ᵐ x ∂μ.withDensity W, Bulk.act 0 x = x ∧
      ∀ t, safe (Bulk.act t x).2 ∧ Complete (axes d) (Bulk.act t x).1.1 (Bulk.act t x).2 ∧
      ∀ u, Bulk.act u (Bulk.act t x) = Bulk.act (t+u) x) ∧
    (∀ {Y : Type} [MeasurableSpace Y] (η : Measure Y) [IsProbabilityMeasure η] (F : Y × Bulk.Field d → ℝ), Measurable F →
      ((∀ t, (F ∘ Prod.map id (Bulk.act t)) =ᵐ[η.prod μ] F) ↔ ∃ G : Y × Heights (axes d) → ℝ, Measurable G ∧
          F =ᵐ[η.prod μ] fun x => G (x.1,Bulk.sweep (x.2.1.1 0) x.2.1))) ∧
    ∀ m U (P : Sites d → ℝ), Gibbs.Range P m U → b ∈ Set.Icc m U → ∀ K : Finset (Sites d), (∀ i ∉ K, P i = b) →
    let w := Bulk.localRatio P b K
    Integrable w μ ∧ 0 < avg μ w ∧ IsProbabilityMeasure (Gibbs.tilt μ w) ∧
    ∀ (J : Finset (Sites d)) (ε : ℝ), 0 < ε → ∀ᶠ l in volumes d,
      ∀ F : (↥J → Bulk.Record d) → ℝ, Measurable F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |avg (gibbs U (P ∘ reprSite l) (geometry l) (angles l)) (fun z => F (Bulk.observe J (reduce l) z)) -
        avg (Gibbs.tilt μ w) (fun z => F (Bulk.observe J id z))| ≤ ε := by sorry
/-- All measurable first integrals in a periodic box, including arbitrary static marks. -/
theorem finite_integrals {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (l : Size d)
    (F : Charges.Box l → ℝ) (m : Measurable F) : (∀ t, (F ∘ Charges.advance t) =ᵐ[Charges.equilibrium T l] F) ↔
      ∃ G : Charges.Env l × ℝ → ℝ, Measurable G ∧ F =ᵐ[Charges.equilibrium T l]
        fun x => G (Charges.redraw 0 x.1,Circuit.energy x.2) := by sorry
end Main
end PureHeat
