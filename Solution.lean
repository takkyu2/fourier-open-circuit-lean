module

public import Heat.RealAxis
public import Heat.FreeCut
public import Heat.FixedHeat
public import Heat.Specific
public import Heat.LocalFields
public import Heat.MarginalFlow
public import Heat.InfiniteFlow
public import Heat.WholeStretch
public import Heat.CutoffLimits
public import Heat.FullAtlas
public import Heat.PathUniqueness
public import Heat.WrappedVolume
public import Heat.ThermalWeight
public import Heat.VelocityWeight
public import Heat.BorelFields
public import Heat.JointPaths
public import Heat.TiltedVariation
public import Heat.FirstIntegrals

/-! Open conductivity, diffusion, and physical Fourier laws from the deterministic scatterings. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat


namespace Main
open PureHeat.Lattice Process Stats

/-- Open charts carry the canonical form. The two-sided collision preserves energy and each Gibbs measure. -/
theorem canonical_scattering (T : ℝ) (ht : 0 < T) :
    MeasurePreserving Gate.scatter (Gate.joint T) (Gate.joint T) ∧
    (∀ z, Gate.backward (Gate.scatter z) = z ∧ Gate.scatter (Gate.backward z) = z ∧
      (Gate.scatter z).1.1 + (Gate.scatter z).1.2 = z.1.1 + z.1.2) ∧
    ∀ a : Gate.Chart, Gate.regular a.2 →
      ContDiffAt ℝ ⊤ Gate.lift a ∧ ∀ v w, Gate.omega (fderiv ℝ Gate.lift a v)
        (fderiv ℝ Gate.lift a w) = Gate.omega v w := by
  exact ⟨Gate.gibbs_preserving ht, fun z => ⟨Gate.undo z,Gate.redo z,Gate.total z⟩,
    fun _ ha => ⟨Gate.lift_smooth ha,Gate.symplectic ha⟩⟩

/-- One full set for every short height field and every real time on a countable lattice. -/
theorem complete_sections {d : ℕ} (hd : dimensions d) {X : Type} [Countable X]
    (b : Moves X d) (T : X → ℝ) (ht : ∀ i, 0 < T i) (W : PhaseSpace X d → ENNReal) :
    (∀ᵐ s ∂sectionLaw (Links X d) T, safe s ∧ ∀ a, short b a → Complete b a s) ∧
    (∀ᵐ s ∂(sectionLaw (Links X d) T).withDensity W, ∀ a, short b a → Complete b a s) := by
  exact ⟨(ae_safe ht).and (complete_ae hd ht),complete_reweighted hd ht W⟩

/-- Equilibrium invariance, physical continuity equation and real displacement velocity. -/
theorem autonomous_flow {d : ℕ} (hd : dimensions d) {X : Type} [Countable X]
    (b : Moves X d) (a : X → ℝ) (ha : short b a) (T : ℝ) (ht : 0 < T) :
    (∀ r t, MeasurePreserving (mesh b a r t)
      (Circuit.eqLaw X (Links X d) T) (Circuit.eqLaw X (Links X d) T)) ∧
    ∀ z : PhaseSpace X d, safe z →
      Complete b a z ∧ ∀ i r t,
        (∀ p, 0 < component b a p i t (mesh b a r t z)) ∧
        HasDerivAt (fun u => cell b a i u (mesh b a r u z))
          (∑ j, (bond b a ((b j).symm i) j t (mesh b a r t z) -
            bond b a i j t (mesh b a r t z))) t ∧
        ∀ φ, HasDerivAt (fun u => oscillatorX b a i φ u (mesh b a r u z))
          (speed b a i φ t (mesh b a r t z)) t := by
  exact ⟨fun r t => (ha.spacing hd).mp ht r t,fun z hz => ⟨complete hd ha hz,
    fun i r t => ⟨fun p => component_pos hd ha (mesh_safe hd ha r t hz) p i t,
      continuity_eq hd ha i r t z, fun φ => displacement_deriv hd ha hz i φ r t⟩⟩⟩

/-- Completeness under every periodic local Gibbs law including a spatially varying initial temperature. -/
theorem gibbs_flow {d : ℕ} (hd : dimensions d) (l : Size d)
    {T : Temperature d} {m U : ℝ} (g : Gibbs.Range T m U) (R : ℝ) :
    IsProbabilityMeasure (angles l) ∧ IsProbabilityMeasure (localGibbs l U T R) ∧
    ∀ᵐ x ∂localGibbs l U T R, Complete (geometry l) x.1.1 x.2 := by
  exact ⟨prob_angles l, localGibbs_prob hd g l R, localGibbs_flow hd g l R⟩

/-- The physical energy is the whole Hamiltonian. Its conditional mean is independent of the height field. -/
theorem heat_capacity {d : ℕ} (hd : dimensions d) (l : Size d)
    (T : ℝ) (ht : 0 < T) (t : ℝ) :
    (∀ z : Sample (geometry l), ∑ i, energy (geometry l) i t z = Circuit.energy z.2) ∧
    ∀ ν : Measure (Heights (geometry l)), IsProbabilityMeasure ν →
      avg (productLaw T (geometry l) ν) (fun z => ∑ i, energy (geometry l) i t z) =
        2 * Fintype.card (SitesOf l) * T ∧
      var (productLaw T (geometry l) ν) (fun z => ∑ i, energy (geometry l) i t z) =
        2 * Fintype.card (SitesOf l) * T^2 := by
  exact ⟨Response.total_heat hd _ t,
    fun ν _ => ⟨Response.heat_avg hd _ ht ν t,Response.specific_heat hd _ ht ν t⟩⟩

/-- Invariant fields have no current component. The stretch constraints decouple and zero compensation attains the infimum. -/
theorem open_constraints {d : ℕ} (hd : dimensions d) (l : Size d)
    {a : SitesOf l → ℝ} (ha : short (geometry l) a)
    (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    NoFixed (lawAll (SitesOf l) d T) (thermal (geometry l) a h) ∧
    (∀ c, NoFixed (lawAll (SitesOf l) d T) (stretch (geometry l) a c) ∧
      Separate (lawAll (SitesOf l) d T) (thermal (geometry l) a h) (stretch (geometry l) a c)) ∧
    ∀ s > 0, openK T (geometry l) a h s = green T (geometry l) a h s := by
  exact ⟨heat_orthogonal hd ha ht h,fun c =>
    ⟨stretch_orthogonal hd ha ht c,separate hd ha ht h c⟩,fun _ hs => open_eq hd ha ht h hs⟩

/-- Unique thermodynamic limit at fixed lag and at fixed positive Laplace argument, then κ = I/2 and D = 0. -/
theorem open_fourier {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    (∀ t, Tendsto (fun l => C l T h t) (volumes d) (𝓝 (bulkC T h t))) ∧
    (∀ s > 0, Tendsto (fun l => response l T h s) (volumes d) (𝓝 (lap s (bulkC T h)))) ∧
    (∀ s, 0 < s → s ≤ 1 → |lap s (bulkC T h) - normSq h / 2| ≤
      35 * Real.sqrt s * normSq h / 2) ∧
    DC h (fun s => lap s (bulkC T h)) := by
  exact ⟨volume_at hd ht h,fun _ hs => volume_open hd ht h hs,
    fun _ => bulk_rate hd ht h,Lattice.open_fourier hd ht h⟩

/-- Full heat density, tested jointly at finitely many nonnegative macroscopic times, with no cutoff on T. -/
theorem diffusion {d : ℕ} (hd : dimensions d) {T : Temperature d}
    {m U K : ℝ} (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K)
    {I : Type} [Finite I] (τ : I → ℝ) (ht : ∀ i, 0 ≤ τ i)
    (ψ : I → Space d → ℝ) (hψ : ∀ i, Continuous (ψ i))
    (hc : ∀ i, HasCompactSupport (ψ i)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ i,
      Accuracy (localGibbs l U T R) (heatTest (ψ i) (τ i) R l) (heatIntegral T (ψ i) (τ i)) ε := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact joint_diffusion hd g hT hk ht hψ hc he

/-- Continuous temperature, preservation of bounds and classical heat equation with diffusivity 1/4. -/
theorem heat_equation {d : ℕ} (T : Temperature d) (x : Space d) :
    theta T x 0 = T x ∧ Continuous (fun y : Space d × ℝ => theta T y.1 y.2) ∧
    (∀ a b, (∀ y, T y ∈ Set.Icc a b) → ∀ τ, theta T x τ ∈ Set.Icc a b) ∧
    ∀ τ > 0, (∀ j, DifferentiableAt ℝ (fun s => theta T (bumpAt j x s) τ) 0 ∧
      DifferentiableAt ℝ (deriv (fun s => theta T (bumpAt j x s) τ)) 0) ∧
      HasDerivAt (theta T x) ((1/4:ℝ)*∑ j, deriv (deriv (fun s => theta T (bumpAt j x s) τ)) 0) τ := by
  refine ⟨theta_zero T.continuous x, continuous_theta T, ?_, fun _ ht =>
    ⟨fun j => ⟨(global_first T ht x j 0).differentiableAt,
      (global_second T ht x j).differentiableAt⟩, global_heat_equation T x ht⟩⟩
  intro a b h τ
  have hi := T.integrable (gaussian x τ)
  constructor
  · simpa [theta] using integral_mono (integrable_const a) hi (fun y => (h y).1)
  · simpa [theta] using integral_mono hi (integrable_const b) (fun y => (h y).2)

/-- Connected full equilibrium heat kernel on the diffusive scale, including equal time. -/
theorem structure_factor {d : ℕ} (hd : dimensions d)
    (T : ℝ) (ht : 0 < T) (τ : ℝ) (hτ : 0 ≤ τ) (k : Space d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d,
      ‖Response.spectrum l T R (R^2*τ) k - ↑(2 * Real.exp (-(‖k‖^2*τ/4)))‖ ≤ ε := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact Response.heat_kernel hd ht hτ k he

/-- Fourier law for spatial tests of a physical current component. The corresponding stretch flux vanishes. -/
theorem distributed_current {d : ℕ} (hd : dimensions d) {T : Temperature d}
    {m U K τ : ℝ} (g : Gibbs.Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) {ψ : Space d → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin d) :
    MeanSquare U T (currentTest ψ j τ) (currentIntegral T ψ j τ) ∧
    ∀ σ ≥ 0, ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ l in volumes d, Accuracy (physicalGibbs l U T R)
      (fun x => (1/R)^d * ∑ i, ψ (position R (reprSite l i)) * ((1/R)*changeAt l i R τ σ x)) 0 ε := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact ⟨distributed hd g hT hk ht hψ hc j,
    fun _ hs _ he => spatial_stretch hd g ht hs hψ hc he⟩

/-- One bond approaching any macroscopic point, and no stretch flow on this scale. -/
theorem bond_current {T : Temperature 1} {m U K τ : ℝ} (g : Gibbs.Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    {p : ℝ → Sites 1} {v : Space 1}
    (hp : Tendsto (fun R => position R (p R)) atTop (𝓝 v)) :
    MeanSquare U T (physicalBond τ p) (-(Vgrad T τ 0 v/2)) ∧
    ∀ σ ≥ 0, ∀ ε > 0, ∀ᶠ R in atTop, ∀ l : Size 1, ∀ i : SitesOf l,
      Accuracy (physicalGibbs l U T R) (fun x => (1/R)*changeAt l i R τ σ x) 0 ε := by
  exact ⟨fourier_one g hT hk ht hp,fun _ hs _ he => one_stretch g ht hs he⟩

/-- The enumeration is injective and contains exactly the transverse oriented bond crossings. -/
theorem crossings (l : Cut.Segment) (R : ℝ) (hr : 0 < R) (j : Fin 2) :
    Function.Injective (Cut.edgeStart l R j) ∧ ∀ i,
      Cut.crosses l R j i ↔ l.normal j ≠ 0 ∧
        ∃ n ∈ range (Cut.number l R j), Cut.edgeStart l R j n = i := by
  exact ⟨Cut.edge_inj l R j,fun _ => Cut.enumerated hr⟩

/-- Physical flux through any oriented finite segment in the plane and vanishing stretch flow. -/
theorem segment_current (l : Cut.Segment) {T : Temperature 2} {m U K τ : ℝ}
    (g : Gibbs.Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) :
    MeanSquare U T (Cut.crossingHeat l τ) (Cut.surfaceFlux l T τ) ∧
    ∀ σ ≥ 0, ∀ ε > 0, ∀ᶠ R in atTop, ∀ B : Size 2,
      Accuracy (physicalGibbs B U T R) (fun x => ∑ j, Cut.crossChange l B j R τ σ x) 0 ε := by
  exact ⟨Cut.fourier_two l g hT hk ht,fun _ hs _ he => Cut.zero_cut l g ht hs he⟩

/-- Ordered entries have their full volume limits and ordinary integrals with no Abel regulator. -/
theorem green_kubo {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (x h : Fin d → ℝ) :
    (∀ t, Tendsto (fun l => Reply.entry l T x h t) (volumes d) (𝓝 (Reply.ordered T x h t))) ∧
    Tendsto (fun M => ∫ t in (0:ℝ)..M, Reply.ordered T x h t) atTop (𝓝 (Reply.coefficient x h)) := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact ⟨Frequency.order_all hd ht x h,Reply.ordinary hd ht x h⟩

/-- Take all side lengths to infinity, remove the width, then take the frequency to zero. -/
theorem real_frequency {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T)
    (x h : Fin d → ℝ) (θ : ℝ) :
    (∀ ω, ∀ s > 0, Tendsto (fun l => lap s (fun t => Real.cos (θ+ω*t)*Reply.entry l T x h t))
      (volumes d) (𝓝 (lap s (Frequency.osc T x h θ ω)))) ∧
    (∀ ω ∈ Set.Icc (0:ℝ) (1/2), Tendsto (fun s => lap s (Frequency.osc T x h θ ω))
      (𝓝[>] 0) (𝓝 (Frequency.harmonic T x h θ ω))) ∧
    TendstoUniformlyOn (fun M ω => Frequency.partialSum T x h θ ω M)
      (Frequency.harmonic T x h θ) atTop (Set.Icc (0:ℝ) (1/2)) ∧
    Tendsto (Frequency.harmonic T x h θ) (𝓝[>] 0) (𝓝 (Real.cos θ * Reply.coefficient x h)) := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact ⟨fun ω _ => Frequency.real_volume hd ht x h θ ω,
    fun _ hω => Frequency.zero_width hd ht hω x h θ,Frequency.uniform_spectrum hd ht x h θ,
    Frequency.harmonic_dc hd ht x h θ⟩

/-- The inner thermodynamic limit exists separately, including time zero, for all fixed scales. -/
theorem iterated_heat_kernel {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T)
    (τ : ℝ) (hy : 0 ≤ τ) (k : Space d) :
    (∀ R t, 0 ≤ t → Tendsto (fun l => Response.spectrum l T R t k)
      (volumes d) (𝓝 (Reply.bulkHeat T R t k))) ∧
    Tendsto (fun R => Reply.bulkHeat T R (R^2*τ) k) atTop
      (𝓝 (↑(2*Real.exp (-(‖k‖^2*τ/4))):ℂ)) := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact ⟨fun R _ p => Reply.spectrum_at hd ht p R k,Reply.iterated_diffusion hd ht hy k⟩

/-- All invariant fluctuations in the local completion are static up to a unique multiple of energy. -/
theorem fixed_subspace {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T)
    (A : Set (Charges.Family d)) :
    (∀ t (l : Size d), MeasurePreserving (Charges.advance t)
      (Charges.equilibrium T l) (Charges.equilibrium T l)) ∧
    (∀ l, Charges.sqV T (Charges.mass T d l) = 2*T^2) ∧
    (∀ Y ∈ Charges.stationarySpan T A, Charges.Frozen Y ∧ ∀ t, Charges.shift t Y = Y) ∧
    ∀ X, Charges.LocalField T A X →
      (Charges.Fixed T X ↔ ∃! c : ℝ,
        Charges.Near T (X-c • Charges.mass T d) (Charges.stationarySpan T A : Set _)) ∧
      (∀ c : ℝ, Charges.Near T (X-c • Charges.mass T d) (Charges.stationarySpan T A : Set _) →
        Tendsto (Charges.heatPair T X) (volumes d) (𝓝 (c*(2*T^2)))) := by
  refine ⟨fun t l => Charges.advance_mp hd ht l t,Charges.mass_ms ht,?_,?_⟩
  · intro Y h
    have k := (Charges.stationary_of_mem ht h).1
    exact ⟨k,k.stable⟩
  · exact fun _ h => ⟨Charges.local_charge hd ht h,
      fun _ p => Charges.pair_from_residual ht h.1 p⟩

/-- On countably many sites only the indicated marginal absolute continuities are needed. -/
theorem local_absolute_continuity {d : ℕ} (hd : dimensions d) {I Ω : Type}
    [Countable I] [MeasurableSpace Ω] (T : ℝ) (ht : 0 < T) (b : Moves I d)
    (μ : Measure Ω) (f : Ω → PhaseSpace I d)
    (p : ∀ i j, QuasiMeasurePreserving (fun x => ((f x).1.1 i,(f x).1.2 j))
      μ ((Gate.law T).prod (Gate.law T)))
    (a : ∀ e, QuasiMeasurePreserving (fun x => (f x).2.1 e) μ Gate.coin)
    (c : ∀ e, QuasiMeasurePreserving (fun x => (f x).2.2 e) μ Gate.coin) :
    ∀ᵐ x ∂μ, safe (f x) ∧ ∀ h, short b h → Complete b h (f x) := by
  exact Charges.marginal_flow hd ht b μ f p a c

/-- With arbitrary Gibbs reweighting, one regular set carries the entire two-sided autonomous evolution. -/
theorem full_group {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (l : Size d)
    (W : Charges.Box l → ENNReal) :
    ∀ᵐ x ∂(Charges.equilibrium T l).withDensity W, Charges.advance 0 x = x ∧ ∀ t,
      safe (Charges.advance t x).2 ∧
      Complete (geometry l) (Charges.advance t x).1.1.1 (Charges.advance t x).2 ∧
      ∀ u, Charges.advance u (Charges.advance t x) = Charges.advance (t+u) x := by
  exact Charges.full_flow hd ht l W

/-- Projection onto all invariant fluctuations vanishes for both physical currents. -/
theorem no_invariant_current {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T)
    (A : Set (Charges.Family d)) (X : Charges.Family d) (p : Charges.LocalField T A X)
    (q : Charges.Fixed T X) (t : ℝ) :
    (∀ h, Charges.Invisible T X (Charges.hot h t)) ∧
    (∀ c, Charges.FiniteStretch c → Charges.Invisible T X (Charges.extension c t)) := by
  exact Charges.all_fields hd ht p q t

/-- Infimum after the thermodynamic limit. Both orders agree for every positive Laplace parameter. -/
theorem open_minimum {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    (∀ l k t, cov (Charges.equilibrium T l) (Charges.current l k 0) (Charges.current l h t) /
      density (SitesOf l) T = Reply.entry l T k h t) ∧
    (∀ l c, Separate (Charges.equilibrium T l) (Charges.current l h) (Charges.drift c)) ∧
    (∀ s > 0, IsLeast (closure (Charges.costs T h s)) (lap s (bulkC T h)) ∧
      Charges.bulkOpen T h s = lap s (bulkC T h) ∧
      Tendsto (fun l => Charges.boxInf T h l s) (volumes d) (𝓝 (Charges.bulkOpen T h s))) ∧
    DC h (Charges.bulkOpen T h) := by
  refine ⟨fun l k => Charges.joint_entry hd ht l k h,
    fun _ => Charges.current_separate hd ht h,fun s hs =>
    ⟨Charges.minimum hd ht h hs,Charges.bulk_open_eq hd ht h hs,?_⟩,Charges.full_dc hd ht h⟩
  rw [Charges.bulk_open_eq hd ht h hs]
  exact (volume_open hd ht h hs).congr' (Eventually.of_forall fun l =>
    (Charges.boxInf_eq hd ht h hs l).symm)

/-- The exact full stretch cost. Even the pointwise lag criterion forces convergence of the mean square compensation. -/
theorem stretch_spectrum {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (h : Fin d → ℝ) :
    (∀ (c : Charges.Compensation d) (f : ℝ → ℝ),
      (∀ t, Tendsto (fun l => Charges.lag T h l (c l) t) (volumes d) (𝓝 (f t))) ↔
      ∃ B ≥ 0, Tendsto (Charges.strength c) (volumes d) (𝓝 B) ∧ f = Charges.adjustedBulk T h B) ∧
    (∀ s > 0, Charges.costs T h s = Set.Ici (Charges.bulkOpen T h s) ∧
      0 < lap s (Charges.vLimit d T) ∧ (∀ B, lap s (Charges.adjustedBulk T h B) =
        Charges.bulkOpen T h s + B*lap s (Charges.vLimit d T)/T^2)) ∧
    Tendsto (fun s => lap s (Charges.vLimit d T)) (𝓝[>] 0) (𝓝 0) := by
  exact ⟨fun _ _ => Charges.lag_iff hd ht h,fun _ hs =>
    ⟨Charges.all_costs hd ht h hs,Charges.v_width_pos hd ht hs,
      fun B => Charges.resolved hd ht h B hs⟩,Charges.v_dc hd ht⟩

/-- For any compact perturbation of a constant, first take actual volume limits of both mean square errors. -/
theorem iterated_tests {d : ℕ} (hd : dimensions d) {T : Temperature d} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) (p : HasCompactSupport fun x => T x-b)
    {ψ : Space d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin d) :
    Spatial.Iterated U T (heatTest ψ τ) (heatIntegral T ψ τ) ∧
    Spatial.Iterated U T (currentTest ψ j τ) (currentIntegral T ψ j τ) := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact ⟨Spatial.iterate hd g hb p (fun _ h => Spatial.realizes_heat hd g.upper h τ hψ hc)
    (Lattice.diffusion hd g hT hk ht hψ hc),
    Spatial.iterate hd g hb p (fun _ h => Spatial.realizes_current hd g.upper h τ hψ hc j)
      (distributed hd g hT hk ht hψ hc j)⟩

/-- Volume limit of the mean square error at one bond, then diffusive scaling. -/
theorem iterated_bond {T : Temperature 1} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) (p : HasCompactSupport fun x => T x-b)
    {i : ℝ → Sites 1} {v : Space 1} (hi : Tendsto (fun R => position R (i R)) atTop (𝓝 v)) :
    Spatial.Iterated U T (physicalBond τ i) (-(Vgrad T τ 0 v/2)) := by
  exact Spatial.iterate (.inl rfl) g hb p (fun _ _ => Spatial.realizes_bond g.upper i τ _)
    (fourier_one g hT hk ht hi)

/-- Volume limit of the mean square error on an arbitrary oriented cut, then diffusive scaling. -/
theorem iterated_segment (l : Cut.Segment) {T : Temperature 2} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) (p : HasCompactSupport fun x => T x-b) :
    Spatial.Iterated U T (Cut.crossingHeat l τ) (Cut.surfaceFlux l T τ) := by
  exact Spatial.iterate (.inr rfl) g hb p (fun _ _ => Spatial.realizes_cut g.upper l τ _)
    (Cut.fourier_two l g hT hk ht)

/-- Periodic Darboux atlas, canonical oscillator and heat brackets, and Hamilton's equations at every real time. -/
theorem canonical_manifold {d : ℕ} (hd : dimensions d) (l : Size d) : Mechanics.Canonical l := by
  exact Mechanics.atlas_and_flow hd l

/-- Liouville volume, the full Gibbs density, stationarity at constant temperature, and almost sure completeness. -/
theorem liouville_gibbs {d : ℕ} (hd : dimensions d) (l : Size d)
    {P : SitesOf l → ℝ} {m U : ℝ} (g : Gibbs.Range P m U) :
    let μ := Mechanics.ensemble (fun _ : SitesOf l => U)
    0 < Mechanics.thermal P Set.univ ∧ Mechanics.thermal P Set.univ ≠ ⊤ ∧
    IsProbabilityMeasure (Mechanics.ensemble P) ∧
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
        Mechanics.H (Mechanics.motion t x) = Mechanics.H x := by
  have h := Mechanics.local_gibbs hd g
  refine ⟨h.1,h.2.1,Mechanics.profile_prob hd g,Mechanics.ensemble_mp hd g,
    Mechanics.equilibrium_view hd g.upper l,fun t => ⟨Mechanics.preserve_volume hd l t,?_,
      Mechanics.coordinates_time t,fun _ p => Mechanics.motion_exact p.2.2.short t⟩,
    Mechanics.volume_safe l,Mechanics.no_wall_at_any_time hd g⟩
  rw [Mechanics.constant_law hd g.upper]
  exact Mechanics.motion_mp hd g.upper l t

/-- The joint equilibrium height limit satisfies every strict constraint. All phases share one set of regular trajectories. -/
theorem infinite_gibbs {d : ℕ} (hd : dimensions d) :
    ∃ ρ : Measure (Sites d → ℝ), IsProbabilityMeasure ρ ∧
      (∀ f : (Sites d → ℝ) → ℝ, Continuous f → Tendsto
        (fun l => ∫ x, f (PL.centered (x.1 ∘ reduce l)) ∂angles l) (volumes d) (𝓝 (∫ x, f x ∂ρ))) ∧
      (∀ᵐ x ∂ρ, x 0 = 0 ∧ short (axes d) x) ∧
      ∀ T : Sites d → ℝ, (∀ i, 0 < T i) → ∀ W : ((Sites d → ℝ) × PhaseSpace (Sites d) d) → ENNReal,
      ∀ᵐ z ∂(ρ.prod (sectionLaw (Links (Sites d) d) T)).withDensity W, safe z.2 ∧
        ∀ t, short (axes d) (PL.move 0 t z.1) ∧ Complete (axes d) (PL.move 0 t z.1) z.2 := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  obtain ⟨ρ,p,h,b⟩ := PL.bulk_heights (d:=d)
  exact ⟨ρ,p,h,b,fun _ ht => PL.bulk_flow hd b ht⟩

/-- A smooth multiplier supported up to radius R²+1 and equal to one up to R². -/
theorem smooth_cutoff {d : ℕ} {T : Temperature d} {m U b : ℝ}
    (g : Gibbs.Range T m U) (hb : b ∈ Set.Icc m U) : ∃ A, Spatial.Regularization T A m U b := by
  exact Spatial.regularize g hb

/-- Actual volume limits for every such cutoff, with the uncut limiting density and heat flux. -/
theorem cutoff_tests {d : ℕ} (hd : dimensions d) {T : Temperature d} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) {A : ℝ → Temperature d} (p : Spatial.Regularization T A m U b)
    {ψ : Space d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin d) :
    Spatial.Ordered U A (heatTest ψ τ) (heatIntegral T ψ τ) ∧
    Spatial.Ordered U A (currentTest ψ j τ) (currentIntegral T ψ j τ) := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  exact ⟨p.ordered hd hb (fun _ h => Spatial.realizes_heat hd g.upper h τ hψ hc)
    (Lattice.diffusion_local hd g p.matches hT hk ht hψ hc),
    p.ordered hd hb (fun _ h => Spatial.realizes_current hd g.upper h τ hψ hc j)
      (distributed_local hd g p.matches hT hk ht hψ hc j)⟩

/-- A single physical bond in the same ordered limits. -/
theorem cutoff_bond {T : Temperature 1} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) {A : ℝ → Temperature 1} (p : Spatial.Regularization T A m U b)
    {i : ℝ → Sites 1} {v : Space 1} (hi : Tendsto (fun R => position R (i R)) atTop (𝓝 v)) :
    Spatial.Ordered U A (physicalBond τ i) (-(Vgrad T τ 0 v/2)) := by
  exact p.ordered (.inl rfl) hb (fun _ _ => Spatial.realizes_bond g.upper i τ _)
    (fourier_one_local g p.matches hT hk ht hi)

/-- Any oriented segment in the same ordered limits. -/
theorem cutoff_segment (l : Cut.Segment) {T : Temperature 2} {m U K b τ : ℝ}
    (g : Gibbs.Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ)
    (hb : b ∈ Set.Icc m U) {A : ℝ → Temperature 2} (p : Spatial.Regularization T A m U b) :
    Spatial.Ordered U A (Cut.crossingHeat l τ) (Cut.surfaceFlux l T τ) := by
  exact p.ordered (.inr rfl) hb (fun _ _ => Spatial.realizes_cut g.upper l τ _)
    (Cut.fourier_two_local l g p.matches hT hk ht)

/-- Vanishing stretch flux for all bounded preparations and signed probes, uniformly in the volume. -/
theorem uniform_stretch {d : ℕ} (hd : dimensions d) {I : Type} (m U C : ℝ) {τ σ ε : ℝ}
    (ht : 0 ≤ τ) (hu : 0 ≤ σ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ T : Temperature d, Gibbs.Range T m U → ∀ l : Size d,
      ∀ (S : Finset I) (c : I → ℝ) (p : I → SitesOf l), ∑ i ∈ S, |c i| ≤ C/R →
      Accuracy (physicalGibbs l U T R) (fun x => ∑ i ∈ S, c i*changeAt l (p i) R τ σ x) 0 ε := by
  exact no_stretch_uniform hd m U ht hu C he

/-- The chart equations determine the entire Gibbs trajectory from the state at any real time. -/
theorem unique_trajectory {d : ℕ} (hd : dimensions d) (l : Size d)
    (x : Mechanics.Frame l) (p : x ∈ Mechanics.clearBox l) (h : safe x.2.1) :
    ∃ z : ℝ → Mechanics.State l, Mechanics.HamiltonPath z ∧ (z 0).val = Mechanics.wrap 0 x ∧
      (∀ t, (z t).val = Mechanics.motion t x ∧ Mechanics.Observed x t (z t)) ∧
      ∀ y, Mechanics.HamiltonPath y → ∀ t, (y t).val = (z t).val → y = z := by
  have a := Mechanics.path_of_safe hd p h
  have k t := Mechanics.realize_val (Mechanics.sound_always hd p h t).1
  refine ⟨Mechanics.curve x,a,?_,fun t => ⟨(k t).trans (Mechanics.motion_exact p.1 t).symm,
    Mechanics.observed hd p.1 (k t)⟩,fun _ q _ e => q.unique hd a (Mechanics.State.ext e)⟩
  rw [Mechanics.curve,Mechanics.evolve,Mechanics.go_self hd p.1,Mechanics.move_id]
  exact Mechanics.realize_val (Mechanics.safe_sound p h)

/-- The pushed reference volume on every actual chart domain is ordinary Liouville volume. -/
theorem chart_volume {d : ℕ} (hd : dimensions d) {l : Size d} (α : Mechanics.Index l) :
    let f := fun x : Mechanics.Frame l => Mechanics.wrap α.2 (Mechanics.go 0 (-Mechanics.radius α) x)
    (∀ p : Mechanics.State l, f p.val = Mechanics.read α p) ∧
    AEMeasurable f (Mechanics.liouville l) ∧ ((Mechanics.liouville l).map f).restrict (Mechanics.model α) =
      volume.restrict (Mechanics.model α) := by
  exact ⟨fun _ => rfl,Mechanics.chart_measure hd α⟩

/-- An independent projection bound including all nonlocal square-integrable invariant families of bounded norm. -/
theorem all_invariant_fields {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T)
    (X : Charges.Family d) (p : Charges.Bounded T X) (q : Charges.Fixed T X) (t : ℝ) :
    (∀ h, Charges.Invisible T X (Charges.hot h t)) ∧
    (∀ c, Charges.FiniteStretch c → Charges.Invisible T X (Charges.extension c t)) := by
  exact ⟨fun h => (Charges.heat_orbit hd ht h).invisible hd ht p q (Charges.heat_no_weight hd ht h) t,
    fun _ hc => (Charges.extension_orbit hd ht hc).invisible hd ht p q (Charges.extension_no_weight hd ht hc) t⟩

/-- Total variation on every fixed window and membership in the fluctuation closure even for Borel readings. -/
theorem local_equilibrium {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (J : Finset (Sites d)) :
    ∃ μ : Measure (Charges.Reading J), IsProbabilityMeasure μ ∧
      (∀ ε > 0, ∀ᶠ l in volumes d, ∀ i : SitesOf l, ∀ F : Charges.Reading J → ℝ,
        Measurable F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
        |(∫ x, F (Charges.view J i x) ∂Charges.equilibrium T l) - ∫ y, F y ∂μ| ≤ ε) ∧
      ∀ F : Charges.Reading J → ℝ, Measurable F →
      ((∃ B, ∀ y, |F y| ≤ B) ∨ (MemLp F 2 μ ∧
        (∀ᶠ l in volumes d, MemLp (fun x => F (Charges.view J 0 x)) 2 (Charges.equilibrium T l)) ∧
        Tendsto (fun l => ms (Charges.equilibrium T l) (fun x => F (Charges.view J 0 x)))
          (volumes d) (𝓝 (ms μ F)))) →
      ∀ A, Charges.LocalField T A
        (Charges.total (Charges.fluct T (fun _ i x => F (Charges.view J i x)))) := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  obtain ⟨ν,p⟩ := PL.environment_limit (d:=d)
  refine ⟨_,Charges.localMeasure_prob ht J ν,fun _ h => Charges.all_view ht J p h,?_⟩
  rintro F m (⟨B,h⟩|⟨a,b,k⟩) A
  · exact Charges.bounded_field ht p m h
  · exact Charges.borel_field ht p m a b k

/-- The stationary infinite Gibbs flow, its invariant sigma-field, and the limit of finite temperature changes. -/
theorem infinite_preparation {d : ℕ} (hd : dimensions d) :
    ∃ ρ : Measure (Heights (axes d)), IsProbabilityMeasure ρ ∧
    ∀ b > 0, let μ := productLaw b (axes d) ρ
    IsProbabilityMeasure μ ∧ (∀ t, MeasurePreserving (Bulk.act t) μ μ) ∧
    (∀ W : Bulk.Field d → ENNReal, ∀ᵐ x ∂μ.withDensity W, Bulk.act 0 x = x ∧
      ∀ t, safe (Bulk.act t x).2 ∧ Complete (axes d) (Bulk.act t x).1.1 (Bulk.act t x).2 ∧
      ∀ u, Bulk.act u (Bulk.act t x) = Bulk.act (t+u) x) ∧
    (∀ {Y : Type} [MeasurableSpace Y] (η : Measure Y) [IsProbabilityMeasure η]
      (F : Y × Bulk.Field d → ℝ), Measurable F →
      ((∀ t, (F ∘ Prod.map id (Bulk.act t)) =ᵐ[η.prod μ] F) ↔
        ∃ G : Y × Heights (axes d) → ℝ, Measurable G ∧
          F =ᵐ[η.prod μ] fun x => G (x.1,Bulk.sweep (x.2.1.1 0) x.2.1))) ∧
    ∀ m U (P : Sites d → ℝ), Gibbs.Range P m U → b ∈ Set.Icc m U →
    ∀ K : Finset (Sites d), (∀ i ∉ K, P i = b) →
    let w := Bulk.localRatio P b K
    Integrable w μ ∧ 0 < avg μ w ∧ IsProbabilityMeasure (Gibbs.tilt μ w) ∧
    ∀ (J : Finset (Sites d)) (ε : ℝ), 0 < ε → ∀ᶠ l in volumes d,
      ∀ F : (↥J → Bulk.Record d) → ℝ, Measurable F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |avg (gibbs U (P ∘ reprSite l) (geometry l) (angles l)) (fun z => F (Bulk.observe J (reduce l) z)) -
        avg (Gibbs.tilt μ w) (fun z => F (Bulk.observe J id z))| ≤ ε := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  obtain ⟨ν,p⟩ := PL.environment_limit (d:=d)
  refine ⟨Bulk.clockLaw ν,inferInstance,fun b t => ⟨Bulk.bulk_prob t ν,
    Bulk.act_mp hd t ν,Bulk.act_flow hd t ν,?_,?_⟩⟩
  · intro Y _ η _ F m
    exact Ergodic.infinite_iff (ν:=ν) hd t m
  intro m U P g hb K u
  have := Bulk.bulk_prob t ν
  have h := Bulk.density_int hd p g hb K
  have v : ∀ x, 0 < Bulk.localRatio P b K x := fun _ => Real.exp_pos _
  exact ⟨h,Bulk.normalization h v,Bulk.tilt_prob h v,fun J _ e => Bulk.control hd p g hb u J e⟩

/-- All measurable first integrals in a periodic box, including arbitrary static marks. -/
theorem finite_integrals {d : ℕ} (hd : dimensions d) (T : ℝ) (ht : 0 < T) (l : Size d)
    (F : Charges.Box l → ℝ) (m : Measurable F) :
    (∀ t, (F ∘ Charges.advance t) =ᵐ[Charges.equilibrium T l] F) ↔
      ∃ G : Charges.Env l × ℝ → ℝ, Measurable G ∧ F =ᵐ[Charges.equilibrium T l]
        fun x => G (Charges.redraw 0 x.1,Circuit.energy x.2) := by
  exact Ergodic.finite_iff hd ht m

end Main
end PureHeat
