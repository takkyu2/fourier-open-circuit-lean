# Module Index and Specification Notes

[Overview](../README.md) · [Independent specification](../Challenge.lean) · [Proofs](../Solution.lean) · [Proof guide](Proof.md) · [Verification](Verification.md)

This repository contains **618** Lean 4.36.0 `module` source files totaling **49,731** physical lines: the independent specification [`Challenge.lean`](../Challenge.lean) (999 lines, 68,561 bytes), the public theorem assembly [`Solution.lean`](../Solution.lean) (496 lines, 32,202 bytes), **614** library modules under [`Heat/`](../Heat/), and two standalone verification diagnostic modules in [`scripts/`](../scripts/).

## Top-level and diagnostic modules

| Module | Lines | Role |
| --- | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 999 | Independent specification importing only `Mathlib`; defines the model and states the 40 targets in `PureHeat.Main` with one `:= by sorry` slot each. |
| [`Solution.lean`](../Solution.lean) | 496 | Proves all 40 targets in `PureHeat.Main` from `Heat/` without importing `Challenge.lean` (zero `sorry`). |
| [`scripts/Inventory.lean`](../scripts/Inventory.lean) | 84 | Local Lake environment loader and exhaustive declaration/axiom auditor (adapted from `kagome-plateau-lean`). |
| [`scripts/Interface.lean`](../scripts/Interface.lean) | 56 | Executable driver checking exact theorem types, `Challenge`/`Solution` isolation, `Lake.Check.compareAt`, and all local kernel declarations. |

## Specification conventions and totalization notes

* **Choice functions:** `Gate.scatter` (`Challenge.lean#L68`) and `Wiring.write` (`Challenge.lean#L92`) use `Classical.choose`, proved single-valued on regular states by [`Heat/Tile.lean`](../Heat/Tile.lean) and [`Heat/Schedule.lean`](../Heat/Schedule.lean).
* **Measurable totalizations outside the regular domain:** `Gate.scatter` defaults to `flip` outside `Gate.regular`, `Lattice.vel` defaults to `0` outside `safe`, `Mechanics.asLift` defaults to `0` outside `short`, and `Charges.fenced` clips inputs to `[-1, 1]`. None of these defaults is asserted as physical dynamics on singular walls.
* **Limits, infima, and integrability:** Every `limUnder` and `sInf` appearing in public statements (`openK`, `bulkC`, `ordered`, `bulkHeat`, `harmonic`, `boxInf`, `bulkOpen`, `vLimit`) is backed by an explicit `Tendsto` or `IsLeast` proof in `Solution.lean`. `Stats.Accuracy` explicitly bundles `MemLp f 2 μ`.
* **Volume filter:** `Lattice.volumes d` (`Heat/Rectangles.lean`) sends every torus side length $L_j \ge 3$ to $\infty$ independently without aspect-ratio constraints and is proved non-empty (`NeBot`).
* **Compiler helpers:** Six compiler-generated unsafe/implementation auxiliaries (`PureHeat.Tree.{val,law,all}._unsafe_rec`, `PureHeat.Tree.ctorIdx._impl`, `PureHeat.Reply.{forecast,chain}._unsafe_rec`) are checked explicitly by `scripts/Interface.lean` to lie outside the logical dependency closure of all 6,909 logical kernel declarations.

## Complete `Heat/` library index (614 modules)

| Module | Lines | Summary |
| --- | ---: | --- |
| [`Heat/Abelian.lean`](../Heat/Abelian.lean) | 62 | An Abelian limit for a measurable bounded function with an improper integral. |
| [`Heat/Accuracy.lean`](../Heat/Accuracy.lean) | 52 | Mean-square convergence with explicit square integrability. |
| [`Heat/Actual.lean`](../Heat/Actual.lean) | 65 | Observables on the actual initial section, jointly measurable in the clock environment. |
| [`Heat/Address.lean`](../Heat/Address.lean) | 155 | The countable partition of the incoming unit interval. |
| [`Heat/Adjoin.lean`](../Heat/Adjoin.lean) | 81 | Extending a product by its two reserved factors. |
| [`Heat/Adjoint.lean`](../Heat/Adjoint.lean) | 72 | Transpose of the full asynchronous evolution, including cuts exactly at a return. |
| [`Heat/Adjusted.lean`](../Heat/Adjusted.lean) | 87 | Normalized covariance of the physical process after arbitrary stretch compensation. |
| [`Heat/AffineChange.lean`](../Heat/AffineChange.lean) | 118 | Reciprocal internal dilations and translations in the full space. |
| [`Heat/Agreement.lean`](../Heat/Agreement.lean) | 50 | The condition on initial temperatures is local on every observation cone. |
| [`Heat/AllCuts.lean`](../Heat/AllCuts.lean) | 58 | Every cut gives the same invariant after the clock is fixed. |
| [`Heat/AllDrives.lean`](../Heat/AllDrives.lean) | 54 | Every uniform drive, or array of the same limiting strength, has all lag and response limits. |
| [`Heat/AllReturns.lean`](../Heat/AllReturns.lean) | 47 | Contraction in both time directions, with every clock counted. |
| [`Heat/AllSingles.lean`](../Heat/AllSingles.lean) | 42 | An arbitrary integrable period invariant survives each edge separately. |
| [`Heat/AllTape.lean`](../Heat/AllTape.lean) | 54 | Uniform stable fibers over an arbitrary countable wiring. |
| [`Heat/AllTimes.lean`](../Heat/AllTimes.lean) | 89 | Environment-weighted products can be read at any fixed time in the invariant pairing. |
| [`Heat/AlongOrbit.lean`](../Heat/AlongOrbit.lean) | 53 | Identification with the exact energy, current and displacement processes used in the transport limits. |
| [`Heat/Alphabet.lean`](../Heat/Alphabet.lean) | 128 | Factorized momentum tests with arbitrary bounded environment coefficients. |
| [`Heat/Ambient.lean`](../Heat/Ambient.lean) | 59 | After a phase average a label-free product is a bounded local gradient. |
| [`Heat/Amplitude.lean`](../Heat/Amplitude.lean) | 89 | Uniform control at both flat endpoints of the band. No singularity in the oscillator speed. |
| [`Heat/Anchor.lean`](../Heat/Anchor.lean) | 84 | Anchored Gibbs densities, thermodynamic normalization and concentration. |
| [`Heat/Angular.lean`](../Heat/Angular.lean) | 124 | The actual equilibrium measure on lifted heights after integrating out the static bond rectangles. |
| [`Heat/Area.lean`](../Heat/Area.lean) | 127 | Second moments of the time integral. All exchanges of integrals are justified in L². |
| [`Heat/Arrival.lean`](../Heat/Arrival.lean) | 117 | Physical observations for arbitrary initial phases and pulse fractions. |
| [`Heat/Autonomous.lean`](../Heat/Autonomous.lean) | 70 | A genuine two-sided evolution on a single full-measure set for every Gibbs density. |
| [`Heat/AveragePairing.lean`](../Heat/AveragePairing.lean) | 83 | Averaging weak equalities and retaining a volume-uniform norm estimate. |
| [`Heat/Averaging.lean`](../Heat/Averaging.lean) | 116 | An arbitrary angular mixture. All bounds hold on each fiber separately. |
| [`Heat/BackAtom.lean`](../Heat/BackAtom.lean) | 43 | One-port formulas for current and physical energy, including imperfectly mixed endpoints. |
| [`Heat/BackTest.lean`](../Heat/BackTest.lean) | 66 | Exact duality with finite backward tests up to the final pulse band. |
| [`Heat/Baker.lean`](../Heat/Baker.lean) | 128 | Realization on one canonical pair. Reversal exchanges the two seed coordinates. The value on a missing wall is only a measurable extension. |
| [`Heat/Balance.lean`](../Heat/Balance.lean) | 118 | A discrete integration by parts over a matching and over arbitrary time intervals. |
| [`Heat/Balanced.lean`](../Heat/Balanced.lean) | 48 | Multipliers away from an edge preserve its gate identities. |
| [`Heat/Band.lean`](../Heat/Band.lean) | 115 | The normalized smooth profile in the physical definition of energy and current. |
| [`Heat/BandRatio.lean`](../Heat/BandRatio.lean) | 66 | A single continuous pulse coefficient for the two neighboring cuts. |
| [`Heat/BandStats.lean`](../Heat/BandStats.lean) | 117 | Disjointness in a band gives extensive second moments including at nonsynchronous endpoints. |
| [`Heat/BareSection.lean`](../Heat/BareSection.lean) | 37 | Fix the two tapes at the same deterministic value for almost all momenta. |
| [`Heat/BinRate.lean`](../Heat/BinRate.lean) | 74 | The signed row sum is the difference quotient along a constant-energy line. |
| [`Heat/Blocks.lean`](../Heat/Blocks.lean) | 95 | Port blocks of size at most two and the actual convex band energies. |
| [`Heat/BlurEstimate.lean`](../Heat/BlurEstimate.lean) | 39 | The same error bound applies after averaging small shifts. |
| [`Heat/BondAxis.lean`](../Heat/BondAxis.lean) | 51 | Period three or more separates the incoming and outgoing neighbors. |
| [`Heat/BondBracket.lean`](../Heat/BondBracket.lean) | 58 | The mechanical Poisson bracket is exactly the observed bond current at all regular states. |
| [`Heat/BorelApproximation.lean`](../Heat/BorelApproximation.lean) | 41 | L² approximation of unbounded local readings with a single continuous test. |
| [`Heat/BorelFields.lean`](../Heat/BorelFields.lean) | 54 | Lift single-window L² approximation through centering and the entire translation sum. |
| [`Heat/BorelNear.lean`](../Heat/BorelNear.lean) | 44 | Approximate a bounded Borel reading by one continuous reading on every large torus. |
| [`Heat/BorelReads.lean`](../Heat/BorelReads.lean) | 54 | A square-integrable test inherits the finite support of the observation map. |
| [`Heat/BoundedPulse.lean`](../Heat/BoundedPulse.lean) | 77 | A volume-free bound on the integrated response of one cell. |
| [`Heat/BoxProjection.lean`](../Heat/BoxProjection.lean) | 50 | Conditioning a genuine autonomous invariant on the finite environment and total. |
| [`Heat/BranchScore.lean`](../Heat/BranchScore.lean) | 94 | Changing the weight of a selected refinement by its reciprocal strip length. |
| [`Heat/Bulk.lean`](../Heat/Bulk.lean) | 66 | Canonical periodic volumes: all cluster responses, liminf and limsup, volume before zero frequency. |
| [`Heat/BulkDC.lean`](../Heat/BulkDC.lean) | 59 | The volume-first open response, its DC tensor and the vanishing Drude weight. |
| [`Heat/BulkModel.lean`](../Heat/BulkModel.lean) | 31 | The infinite autonomous thermal system and local changes of inverse temperature. |
| [`Heat/BulkProjection.lean`](../Heat/BulkProjection.lean) | 48 | The ordinary infinite-volume invariant, before removing the root angle. |
| [`Heat/Canonical.lean`](../Heat/Canonical.lean) | 56 | The full canonical form on two angle-momentum pairs and the internal pair. |
| [`Heat/CanonicalOrbit.lean`](../Heat/CanonicalOrbit.lean) | 72 | The curve solves Hamilton's equations in every applicable chart, even exactly at a simultaneous return. |
| [`Heat/Carry.lean`](../Heat/Carry.lean) | 97 | A bounded signed current on neighboring columns of the refinement table. |
| [`Heat/CellPair.lean`](../Heat/CellPair.lean) | 65 | Pairing a cell collision with the two subsequent bond collisions. |
| [`Heat/CellWeights.lean`](../Heat/CellWeights.lean) | 68 | The physical-cell tilt and the actual measured finite-volume sample, including oscillator phase. |
| [`Heat/Cells.lean`](../Heat/Cells.lean) | 80 | Uniform quadrature with a final incomplete cell and no interchange of volume and time. |
| [`Heat/ChainTools.lean`](../Heat/ChainTools.lean) | 94 | Products of complete rounds and their period of two layers. |
| [`Heat/ChargeDecomposition.lean`](../Heat/ChargeDecomposition.lean) | 64 | Every non-energy class can be approximated by static representatives alone. |
| [`Heat/ChargeSpan.lean`](../Heat/ChargeSpan.lean) | 86 | The algebraic local test span and its static and energy representatives. |
| [`Heat/ChartCover.lean`](../Heat/ChartCover.lean) | 98 | The countable incoming charts cover the specified regular set, including both closed band endpoints. |
| [`Heat/CircleTime.lean`](../Heat/CircleTime.lean) | 97 | The normalized phase and rotations modulo period two. |
| [`Heat/ClipWeight.lean`](../Heat/ClipWeight.lean) | 109 | A positive lower limit for a normalized local perturbation without exponential moment assumptions. |
| [`Heat/ClockContraction.lean`](../Heat/ClockContraction.lean) | 71 | Conditional averaging of the clock acts contractively on square-integrable fluctuations. |
| [`Heat/ClockCovariance.lean`](../Heat/ClockCovariance.lean) | 63 | Finite-lag formula, with both the diagonal pulse and the signed descendant term. |
| [`Heat/ClockErasure.lean`](../Heat/ClockErasure.lean) | 43 | A common clock turn, and a bounded encoding of arbitrary observables. |
| [`Heat/ClockGauge.lean`](../Heat/ClockGauge.lean) | 63 | Returning to a common height cell just renumbers the collision times. |
| [`Heat/ClockPair.lean`](../Heat/ClockPair.lean) | 90 | One-period averaging of pairings, with bounds independent of the shape of the volume. |
| [`Heat/ClockVolume.lean`](../Heat/ClockVolume.lean) | 47 | Lebesgue volume in the clock section and the lifted reference measure. |
| [`Heat/ClosureFixed.lean`](../Heat/ClosureFixed.lean) | 79 | Stability passes to the thermodynamic seminorm closure. |
| [`Heat/Coefficients.lean`](../Heat/Coefficients.lean) | 126 | Exact backward transport of arbitrary coefficients on the A and B ports. |
| [`Heat/Column.lean`](../Heat/Column.lean) | 80 | Cancellation conditioned on the outgoing pair. |
| [`Heat/CompactDiff.lean`](../Heat/CompactDiff.lean) | 34 | Compact integration of a differentiable family. |
| [`Heat/CompactLaw.lean`](../Heat/CompactLaw.lean) | 72 | An actual probability limit on the compact space underlying the gradient tests. |
| [`Heat/Conductivity.lean`](../Heat/Conductivity.lean) | 130 | Thermal Green–Kubo coefficients: quantitative estimates uniform before any volume limit. |
| [`Heat/Cone.lean`](../Heat/Cone.lean) | 104 | Finite causal windows on lifted lattices. |
| [`Heat/ConeData.lean`](../Heat/ConeData.lean) | 132 | Finite dependence of every tape and momentum, uniformly over all admissible lifts. |
| [`Heat/Connected.lean`](../Heat/Connected.lean) | 118 | The transpositions on the actual collision graph connect all momentum offsets. |
| [`Heat/Constrain.lean`](../Heat/Constrain.lean) | 89 | Logarithmic partition cost of restricting one additional coordinate. |
| [`Heat/ContractV.lean`](../Heat/ContractV.lean) | 66 | Pointwise contraction with one internal coordinate resampled. |
| [`Heat/Contraction.lean`](../Heat/Contraction.lean) | 75 | Forwards and backwards contraction with the exact number of returns. |
| [`Heat/Cool.lean`](../Heat/Cool.lean) | 134 | Temperature changes on the one-port and two-port reference marginals. |
| [`Heat/Coordinates.lean`](../Heat/Coordinates.lean) | 63 | Arbitrary integer offsets are represented by fixed probes. |
| [`Heat/Copied.lean`](../Heat/Copied.lean) | 64 | Exact transfer of expectations between grid coordinates and replicated products. |
| [`Heat/Corrector.lean`](../Heat/Corrector.lean) | 122 | A bounded corrector for all short heights, including asynchronous, nonperiodic cuts. |
| [`Heat/CountableSchedule.lean`](../Heat/CountableSchedule.lean) | 49 | The section at fixed times is jointly measurable in all countably many angles and gas coordinates. |
| [`Heat/CountableUpdate.lean`](../Heat/CountableUpdate.lean) | 45 | Measurable parallel transfer even when the range of the schedule is uncountable. |
| [`Heat/Counts.lean`](../Heat/Counts.lean) | 73 | Mean discrepancy between physical time and the number of averages per axis. |
| [`Heat/CouplingLimit.lean`](../Heat/CouplingLimit.lean) | 60 | Strong continuity for measurable observables on close, equally distributed samples. |
| [`Heat/Cover.lean`](../Heat/Cover.lean) | 69 | Periodic lifts preserve the exact asynchronous averaging rule. |
| [`Heat/CoverTest.lean`](../Heat/CoverTest.lean) | 77 | Exact naturality under a spatial cover and a change of clock origin. |
| [`Heat/Crossings.lean`](../Heat/Crossings.lean) | 90 | Geometric size, signed counts and distance to the exact straight cut. |
| [`Heat/CurrentMeas.lean`](../Heat/CurrentMeas.lean) | 67 | Joint measurability of displacement and both fluxes in every angle variable. |
| [`Heat/CurrentMoments.lean`](../Heat/CurrentMoments.lean) | 73 | Conditional moment estimates and covariances for both types of flux. |
| [`Heat/CurrentVar.lean`](../Heat/CurrentVar.lean) | 83 | A bound on physical flux variance for every real test on the set of links. |
| [`Heat/CutCharts.lean`](../Heat/CutCharts.lean) | 65 | Incoming Darboux charts cut before all relevant pulse centers. |
| [`Heat/CutInterval.lean`](../Heat/CutInterval.lean) | 171 | Choose the unique incident port for an integrated microscopic flux on a short interval. |
| [`Heat/CutSum.lean`](../Heat/CutSum.lean) | 83 | Signed open-segment quadrature for all offsets and both signs of each projection. |
| [`Heat/CutWave.lean`](../Heat/CutWave.lean) | 106 | One modulated pulse with and without an upper time cutoff. |
| [`Heat/Cutoff.lean`](../Heat/Cutoff.lean) | 68 | Compact perturbations at fixed scale, with smoothing across a shell of macroscopic width one. |
| [`Heat/CutoffLimits.lean`](../Heat/CutoffLimits.lean) | 33 | The width-one smooth cutoff works for every temperature in the indicated positive range. |
| [`Heat/CylinderLimit.lean`](../Heat/CylinderLimit.lean) | 47 | Continuity of the Laplace transform on finite collections of ports. |
| [`Heat/CylinderNear.lean`](../Heat/CylinderNear.lean) | 68 | The regular test span is dense for arbitrary continuous finite-window observables. |
| [`Heat/CylinderVariation.lean`](../Heat/CylinderVariation.lean) | 53 | Total variation for every finite window, including the pinned coordinate. |
| [`Heat/CylinderZero.lean`](../Heat/CylinderZero.lean) | 67 | Reduce every unequal Laplace test to tests with fewer factors. |
| [`Heat/Darboux.lean`](../Heat/Darboux.lean) | 55 | Full canonical coordinates, including the wall rectangles. The first lifted angle is a = -θ. |
| [`Heat/DarbouxAt.lean`](../Heat/DarbouxAt.lean) | 110 | A smooth symplectic derivative through arbitrary simultaneous scatterings. |
| [`Heat/DarbouxIntegral.lean`](../Heat/DarbouxIntegral.lean) | 56 | Full Gibbs expectation as an ordinary Lebesgue integral on the fundamental cell. |
| [`Heat/Decay.lean`](../Heat/Decay.lean) | 66 | A derivative bound after many complete rounds in the cone of the source. |
| [`Heat/DeckClock.lean`](../Heat/DeckClock.lean) | 85 | Lift changes, integer deck shifts and the free angular motion. |
| [`Heat/DeckPieces.lean`](../Heat/DeckPieces.lean) | 56 | Decompose an arbitrary Borel set in a chart into disjoint translated lifts. |
| [`Heat/DeleteOne.lean`](../Heat/DeleteOne.lean) | 46 | Time invariance implies invariance under every individual active gate. |
| [`Heat/DensityReadout.lean`](../Heat/DensityReadout.lean) | 69 | The raw weights are jointly measurable and depend on just their stated coordinates. |
| [`Heat/DiagonalBox.lean`](../Heat/DiagonalBox.lean) | 64 | Annihilation of the total-energy rays implies annihilation of every smaller diagonal. |
| [`Heat/DiagonalSlope.lean`](../Heat/DiagonalSlope.lean) | 43 | Derivatives from continuous rates on the positive half-line. |
| [`Heat/DiagonalStep.lean`](../Heat/DiagonalStep.lean) | 55 | One step down from a vanishing larger diagonal, by a telescoping difference quotient. |
| [`Heat/DifferenceQuotient.lean`](../Heat/DifferenceQuotient.lean) | 107 | A norm-controlled difference quotient for the physical centered momentum. |
| [`Heat/Differences.lean`](../Heat/Differences.lean) | 109 | Directional differences and the two interleaved approximate elliptic equations. |
| [`Heat/DifferentSites.lean`](../Heat/DifferentSites.lean) | 56 | Velocities at distinct cells are orthogonal at every time difference. |
| [`Heat/DiffusiveBlock.lean`](../Heat/DiffusiveBlock.lean) | 62 | Smoothing of the product of complete rounds, uniform in dimension one and two. |
| [`Heat/Displaced.lean`](../Heat/Displaced.lean) | 45 | Conjugates of independent tape replacement approach the input pointwise. |
| [`Heat/Displacement.lean`](../Heat/Displacement.lean) | 112 | A quadratic caloric polynomial and a bound on the change of height. |
| [`Heat/DisplacementLag.lean`](../Heat/DisplacementLag.lean) | 76 | Mean square of physical displacement and the sign of its covariance. |
| [`Heat/DisplacementLimit.lean`](../Heat/DisplacementLimit.lean) | 53 | Displacement is equidistributed and tends to the initial condition. |
| [`Heat/Distributed.lean`](../Heat/Distributed.lean) | 80 | Spatial test functions of the vector heat current in both dimensions. |
| [`Heat/DriftLag.lean`](../Heat/DriftLag.lean) | 63 | The full inhomogeneous stretch kernel uses just a site-diagonal lag. |
| [`Heat/DriveSpectrum.lean`](../Heat/DriveSpectrum.lean) | 55 | The stretch block is coercive for positive width but tends to zero in DC. |
| [`Heat/DriveStrength.lean`](../Heat/DriveStrength.lean) | 63 | No restriction to a converging subsequence when the mean square of the compensator converges. |
| [`Heat/EdgeDefect.lean`](../Heat/EdgeDefect.lean) | 43 | Control the change of the exact height density near an open edge by a continuous loss. |
| [`Heat/EdgeProbe.lean`](../Heat/EdgeProbe.lean) | 58 | Bounded edge probes and locality of seam errors. |
| [`Heat/Embed.lean`](../Heat/Embed.lean) | 62 | Transporting finite test coefficients by an injection, with no change of squared norm. |
| [`Heat/Empirical.lean`](../Heat/Empirical.lean) | 113 | Full physical heat diffusion on all rectangular volumes for every continuous compact test. |
| [`Heat/Ends.lean`](../Heat/Ends.lean) | 86 | Uniform mean errors for both ends of the measured physical transfer. |
| [`Heat/EnergyFibers.lean`](../Heat/EnergyFibers.lean) | 59 | Fiberwise quadratic integrability and a countable total-energy test family. |
| [`Heat/EnergyGradient.lean`](../Heat/EnergyGradient.lean) | 64 | Ordinary derivatives of the energy on every chart of the manifold. |
| [`Heat/EnergyMode.lean`](../Heat/EnergyMode.lean) | 85 | The centered full Hamiltonian as a fluctuation, with exact norm and conditional mean. |
| [`Heat/Ensemble.lean`](../Heat/Ensemble.lean) | 66 | Infinite products on a fixed angular section. Countable intersections, no time cutoff. |
| [`Heat/Entrance.lean`](../Heat/Entrance.lean) | 125 | The cut immediately before the initial matching, under the same physical law. |
| [`Heat/Entries.lean`](../Heat/Entries.lean) | 60 | Unique volume-first limit of each ordered mixed correlation. |
| [`Heat/Envelope.lean`](../Heat/Envelope.lean) | 71 | Real displacement amplitude at any macroscopic observation under the local Gibbs law. |
| [`Heat/EnvelopeLimit.lean`](../Heat/EnvelopeLimit.lean) | 70 | The same finite energy bound dominates the true infinite temperature change. |
| [`Heat/EnvironmentLaw.lean`](../Heat/EnvironmentLaw.lean) | 61 | The joint weak limit of periodically sampled height differences. |
| [`Heat/EqualMass.lean`](../Heat/EqualMass.lean) | 42 | Scheffé's lemma for equal finite masses along a countably generated filter. |
| [`Heat/EqualPairing.lean`](../Heat/EqualPairing.lean) | 39 | An elementary Bessel bound for a family of equal coefficients. |
| [`Heat/EqualTag.lean`](../Heat/EqualTag.lean) | 69 | Equal-time correlations with a tag on the outgoing section. |
| [`Heat/Equilibrium.lean`](../Heat/Equilibrium.lean) | 221 | Independent port fluctuations and the scatter variance on an equilibrium section. |
| [`Heat/EraseOutside.lean`](../Heat/EraseOutside.lean) | 94 | The local Boltzmann factor is bounded even when the perturbation changes sign. |
| [`Heat/Erasure.lean`](../Heat/Erasure.lean) | 59 | Lifting the two single-gate cancellations to the full spatial sum. |
| [`Heat/Estimate.lean`](../Heat/Estimate.lean) | 115 | Joint propagation of means and the covariance bound for a current record and all terminal weights. |
| [`Heat/EverySector.lean`](../Heat/EverySector.lean) | 85 | Removing the time-window restriction with an exact partition of the environments. |
| [`Heat/ExactResidual.lean`](../Heat/ExactResidual.lean) | 62 | Remove the conditional expectation. The residual vanishes almost everywhere. |
| [`Heat/Expansions.lean`](../Heat/Expansions.lean) | 73 | A centered test and its conditional mean, stable under linear combinations. |
| [`Heat/ExteriorProduct.lean`](../Heat/ExteriorProduct.lean) | 156 | An exact factorization in the full angular and section measure. |
| [`Heat/ExtractTwo.lean`](../Heat/ExtractTwo.lean) | 77 | Restriction to the active translates and extraction of their pair test. |
| [`Heat/Extraction.lean`](../Heat/Extraction.lean) | 51 | Projection from the complete frame to the sample law of the physical Fourier observables. |
| [`Heat/Factor.lean`](../Heat/Factor.lean) | 69 | Even log-concave factors and their finite products. |
| [`Heat/Fence.lean`](../Heat/Fence.lean) | 106 | Height constraints in any order admitting short successive steps. |
| [`Heat/FewPairs.lean`](../Heat/FewPairs.lean) | 80 | Uniformly few overlaps per row when a centered factor occupies a fresh port. |
| [`Heat/FiberDensity.lean`](../Heat/FiberDensity.lean) | 55 | A fixed-height change of variables with both exact normalization factors. |
| [`Heat/FiberIntegral.lean`](../Heat/FiberIntegral.lean) | 39 | The change-of-variables identity for each conditional integral. |
| [`Heat/FiberInvariants.lean`](../Heat/FiberInvariants.lean) | 57 | Sharp completeness at each fixed clock, on a torus and on the infinite lattice. |
| [`Heat/Fick.lean`](../Heat/Fick.lean) | 78 | Uniform convergence of one-bond potential differences to the integrated Fourier field. |
| [`Heat/FieldClosure.lean`](../Heat/FieldClosure.lean) | 59 | Calculus of approximation with the per-volume second moment. |
| [`Heat/FieldCurrent.lean`](../Heat/FieldCurrent.lean) | 39 | Orthogonality extends by the volume-normalized Cauchy–Schwarz inequality. |
| [`Heat/FiniteDensity.lean`](../Heat/FiniteDensity.lean) | 72 | Product densities on a finite coordinate field. |
| [`Heat/FiniteIntegral.lean`](../Heat/FiniteIntegral.lean) | 55 | All measurable first integrals of the finite autonomous flow are static data and the total energy. |
| [`Heat/FirstIntegrals.lean`](../Heat/FirstIntegrals.lean) | 53 | Two-sided characterizations of the ordinary invariant sigma-fields. |
| [`Heat/FixedField.lean`](../Heat/FixedField.lean) | 94 | Time invariance in the thermodynamic fluctuation seminorm. |
| [`Heat/FixedHeat.lean`](../Heat/FixedHeat.lean) | 76 | Unique thermodynamic limit at each nonnegative microscopic lag and fixed spatial scale. |
| [`Heat/FixedPair.lean`](../Heat/FixedPair.lean) | 60 | Stationary tests and the effect of translating an arbitrary invariant field. |
| [`Heat/FixedPoint.lean`](../Heat/FixedPoint.lean) | 84 | Removing the auxiliary weight by translation of the common height. |
| [`Heat/FixedScale.lean`](../Heat/FixedScale.lean) | 79 | Separate the inner volume limit from the macroscopic error estimate. |
| [`Heat/Flank.lean`](../Heat/Flank.lean) | 95 | Centering a linked observable against either entrance or exit data. |
| [`Heat/FlatLimit.lean`](../Heat/FlatLimit.lean) | 78 | Convergence to a constant coefficient by the unique rectangular height limit. |
| [`Heat/FlowScale.lean`](../Heat/FlowScale.lean) | 80 | Space and time scaling of the integrated physical current. |
| [`Heat/Fluctuate.lean`](../Heat/Fluctuate.lean) | 43 | Center an arbitrary square-integrable local reading at fixed environmental data. |
| [`Heat/FluctuationCost.lean`](../Heat/FluctuationCost.lean) | 45 | Control the squared fluctuation error by one uncentered local L² error. |
| [`Heat/Forecast.lean`](../Heat/Forecast.lean) | 77 | A finite continuous backward evaluation of energy and current tests. |
| [`Heat/FourierField.lean`](../Heat/FourierField.lean) | 100 | Integrated spatial derivatives up to the initial time, for bounded Lipschitz data. |
| [`Heat/FourierOne.lean`](../Heat/FourierOne.lean) | 46 | The one-dimensional measured Fourier law, with the physical Gibbs probability. |
| [`Heat/FourierTwo.lean`](../Heat/FourierTwo.lean) | 47 | The physical Fourier law for arbitrary two-dimensional open segments. |
| [`Heat/Fractions.lean`](../Heat/Fractions.lean) | 70 | The physical fractions are constant across each pair of the matching. |
| [`Heat/FrameDomain.lean`](../Heat/FrameDomain.lean) | 53 | Open regular coordinates for each physical bond rectangle and each gate. |
| [`Heat/FrameFiber.lean`](../Heat/FrameFiber.lean) | 68 | A fundamental cell of raw Darboux volume and its slices at fixed clock angles. |
| [`Heat/FrameMotion.lean`](../Heat/FrameMotion.lean) | 66 | In full canonical coordinates the equilibrium action is the actual Hamiltonian motion. |
| [`Heat/FreeCut.lean`](../Heat/FreeCut.lean) | 46 | Simultaneous zero stretch flux along any cutting segment in two dimensions. |
| [`Heat/FrequencyScale.lean`](../Heat/FrequencyScale.lean) | 83 | Choosing a smoothing scale inverse to the square root of frequency. |
| [`Heat/Fresh.lean`](../Heat/Fresh.lean) | 162 | Disintegration after conditioning on the past of a deterministic circuit. |
| [`Heat/FreshOffsets.lean`](../Heat/FreshOffsets.lean) | 107 | Distinct unused momentum sites of the opposite species. |
| [`Heat/FromTwoCuts.lean`](../Heat/FromTwoCuts.lean) | 65 | A local physical energy and its speed use the same two neighboring sections. |
| [`Heat/Frozen.lean`](../Heat/Frozen.lean) | 90 | Static representatives depend only on differences of heights and the passive marks. |
| [`Heat/FullAtlas.lean`](../Heat/FullAtlas.lean) | 43 | The charted periodic Hamilton system and its relation to all reweighted regular trajectories. |
| [`Heat/FullSpace.lean`](../Heat/FullSpace.lean) | 92 | Full equilibrium including normalized static rectangles and all relative phases. |
| [`Heat/GasDensity.lean`](../Heat/GasDensity.lean) | 73 | Lebesgue density of the joint law of the port momenta and all gate coordinates. |
| [`Heat/GasEnergy.lean`](../Heat/GasEnergy.lean) | 59 | The exact Boltzmann factor with respect to ordinary volume on the open gas coordinates. |
| [`Heat/GateDomain.lean`](../Heat/GateDomain.lean) | 86 | Both partial chart changes respect strict positivity and the open internal rectangles. |
| [`Heat/GateIntegration.lean`](../Heat/GateIntegration.lean) | 44 | Local conditional integrals against a global L¹ test. |
| [`Heat/GateMoments.lean`](../Heat/GateMoments.lean) | 102 | Exact moments as Bochner integrals on the actual Gibbs section. |
| [`Heat/Gaussian.lean`](../Heat/Gaussian.lean) | 52 | Gaussian temperature profile and the continuum characteristic function. |
| [`Heat/Generators.lean`](../Heat/Generators.lean) | 73 | Static or energy representatives for the full linear span of generators. |
| [`Heat/Gibbs.lean`](../Heat/Gibbs.lean) | 104 | Exponential momenta and uniform internal pairs on a fixed angular section. |
| [`Heat/GlobalHeat.lean`](../Heat/GlobalHeat.lean) | 52 | The classical heat equation for arbitrary bounded continuous initial temperatures. |
| [`Heat/Gradient.lean`](../Heat/Gradient.lean) | 109 | A discrete gradient estimate without differentiating the density error. |
| [`Heat/GradientAverage.lean`](../Heat/GradientAverage.lean) | 79 | A local gradient coefficient can be replaced by its equilibrium mean. |
| [`Heat/GradientCost.lean`](../Heat/GradientCost.lean) | 114 | Controlling the squared oscillation on any set of distinct translates. |
| [`Heat/GradientProduct.lean`](../Heat/GradientProduct.lean) | 91 | Products and coordinate probes retain a bounded gradient cost. |
| [`Heat/GradientWeight.lean`](../Heat/GradientWeight.lean) | 85 | Strong midpoint bound of the finite-dimensional height density. |
| [`Heat/GraphSwap.lean`](../Heat/GraphSwap.lean) | 57 | Exchange on the connected graph of sites and ports, including small boxes. |
| [`Heat/Grid.lean`](../Heat/Grid.lean) | 145 | Untruncated dyadic meshes. Only one mesh (the selected one) is used in the definition of a regular branch. |
| [`Heat/HamiltonPath.lean`](../Heat/HamiltonPath.lean) | 34 | All Hamilton paths stay locally in every chart they meet. |
| [`Heat/Hamiltonian.lean`](../Heat/Hamiltonian.lean) | 62 | The unique Hamilton vector on the entire chart. |
| [`Heat/Harmonic.lean`](../Heat/Harmonic.lean) | 65 | Uniform improper integrals for all ordered entries and phases near zero frequency. |
| [`Heat/HarmonicMean.lean`](../Heat/HarmonicMean.lean) | 104 | Clock averaging on a compact time interval without frequency growth. |
| [`Heat/HarmonicTail.lean`](../Heat/HarmonicTail.lean) | 90 | Uniform tail control for one integrated current kernel. |
| [`Heat/HeatEquation.lean`](../Heat/HeatEquation.lean) | 65 | The classical continuum heat equation at every positive time. |
| [`Heat/HeatMoments.lean`](../Heat/HeatMoments.lean) | 48 | Uniform heat current bounds on the full Gibbs space. |
| [`Heat/HeatProjection.lean`](../Heat/HeatProjection.lean) | 62 | Energy pairs orthogonally with the environment and represents a single momentum coefficient. |
| [`Heat/HeatRead.lean`](../Heat/HeatRead.lean) | 94 | Finite data and joint convergence for the physical energy and the unsmoothed ports. |
| [`Heat/HeatStatic.lean`](../Heat/HeatStatic.lean) | 44 | Zero heat overlap with every representative in the fixed sector. |
| [`Heat/HeatVersusEnergy.lean`](../Heat/HeatVersusEnergy.lean) | 46 | Orthogonality to arbitrary functions of total energy at each fixed environment. |
| [`Heat/History.lean`](../Heat/History.lean) | 168 | Recording the past without refreshing any internal coordinate. |
| [`Heat/IgnoreTape.lean`](../Heat/IgnoreTape.lean) | 48 | Time invariance eliminates each whole tape. |
| [`Heat/Incoming.lean`](../Heat/Incoming.lean) | 55 | An exact two-term formula for a physical initial energy tag. |
| [`Heat/InfiniteClock.lean`](../Heat/InfiniteClock.lean) | 61 | Rotating all heights in the infinite field renumbers the clock centers. |
| [`Heat/InfiniteFlow.lean`](../Heat/InfiniteFlow.lean) | 54 | Infinite-system trajectories under the actual angle limit and arbitrary density changes. |
| [`Heat/InfiniteGroup.lean`](../Heat/InfiniteGroup.lean) | 54 | The autonomous dynamics on the whole lattice satisfies the group law on one set of paths. |
| [`Heat/InfiniteIntegral.lean`](../Heat/InfiniteIntegral.lean) | 51 | In the infinite equilibrium the ordinary invariant sigma-field is static. |
| [`Heat/InfiniteRoot.lean`](../Heat/InfiniteRoot.lean) | 53 | Common-angle averages in an arbitrary marked infinite field. |
| [`Heat/InitialGibbs.lean`](../Heat/InitialGibbs.lean) | 105 | Full finite-volume Gibbs sampling by physical cell energies, including the random height field. |
| [`Heat/Innovations.lean`](../Heat/Innovations.lean) | 161 | A finite-time isometry for the centered outputs. No spatial averaging or time limit. |
| [`Heat/InstantHeat.lean`](../Heat/InstantHeat.lean) | 55 | The physical cell heat can be read on the lattice or any of its periodic quotients by the same finite formula. |
| [`Heat/Interlaced.lean`](../Heat/Interlaced.lean) | 69 | Each separate axis solves an approximate elliptic equation with a bounded source. |
| [`Heat/Join.lean`](../Heat/Join.lean) | 58 | Packing arbitrary rectangular periodic boxes by mixed radix, without coprimality. |
| [`Heat/JointEntry.lean`](../Heat/JointEntry.lean) | 68 | Recover the ordered angular integral directly from the stationary product of the physical variables. |
| [`Heat/JointEquilibrium.lean`](../Heat/JointEquilibrium.lean) | 57 | Preservation of the full infinite equilibrium law, with its root angle moving autonomously. |
| [`Heat/JointPaths.lean`](../Heat/JointPaths.lean) | 49 | One full set supports all observations and all real time shifts, also after arbitrary reweighting. |
| [`Heat/JointResponse.lean`](../Heat/JointResponse.lean) | 86 | Space-time cross terms for the actual autonomous process. |
| [`Heat/JointVariation.lean`](../Heat/JointVariation.lean) | 48 | A version of the local variation bound with an integrable independent majorant. |
| [`Heat/KeepBatch.lean`](../Heat/KeepBatch.lean) | 65 | On the zero-transfer branch one scatter can be deleted. |
| [`Heat/Kernel.lean`](../Heat/Kernel.lean) | 104 | Identification of the exact Gaussian law with the Euclidean heat kernel. |
| [`Heat/KernelContinuity.lean`](../Heat/KernelContinuity.lean) | 56 | Joint continuity of backward tests and the local integrated current kernel. |
| [`Heat/KernelEnvelope.lean`](../Heat/KernelEnvelope.lean) | 66 | Polynomial growth bound for the full derivative family. |
| [`Heat/KernelJet.lean`](../Heat/KernelJet.lean) | 94 | Pointwise spatial and time derivatives of the heat kernel. |
| [`Heat/LabelExpansion.lean`](../Heat/LabelExpansion.lean) | 87 | Peeling off a centered label reduces a singleton to its phase and gradients. |
| [`Heat/LabelProducts.lean`](../Heat/LabelProducts.lean) | 68 | Location counts and bounded centered label factors. |
| [`Heat/LabelSplit.lean`](../Heat/LabelSplit.lean) | 50 | Separate all relative phases from all normalized left and right bond coordinates. |
| [`Heat/LagIntegral.lean`](../Heat/LagIntegral.lean) | 76 | Integrate the ordered kernel at finite cutoff, separating a diagonal one-half. |
| [`Heat/LagLimit.lean`](../Heat/LagLimit.lean) | 78 | An integrable envelope independent of volume for compensated lags. |
| [`Heat/LagPrimitive.lean`](../Heat/LagPrimitive.lean) | 105 | An exact primitive in the physical lag variable. |
| [`Heat/Laplace.lean`](../Heat/Laplace.lean) | 152 | A half-line Laplace transform of indefinite integrals, with absolute integrability. |
| [`Heat/LaplaceUnique.lean`](../Heat/LaplaceUnique.lean) | 48 | Completeness on a countable set of ports, for arbitrary square-integrable weights. |
| [`Heat/LastingBounds.lean`](../Heat/LastingBounds.lean) | 43 | Bounds which hold almost surely on a fixed finite window persist under the limiting Gibbs measure. |
| [`Heat/Lattice.lean`](../Heat/Lattice.lean) | 118 | One- and two-dimensional clocks. No ordering of simultaneous, disjoint events. |
| [`Heat/Launch.lean`](../Heat/Launch.lean) | 84 | The fresh tape survives the physical tilt with a uniform initial covariance budget. |
| [`Heat/Layer.lean`](../Heat/Layer.lean) | 111 | The order of returns at an individual A or B port is independent of the heights. |
| [`Heat/Leindler.lean`](../Heat/Leindler.lean) | 83 | The midpoint Prékopa–Leindler inequality on the line by differentiating a quantile midpoint. |
| [`Heat/Levels.lean`](../Heat/Levels.lean) | 87 | Exact half-open enumeration of all integer crossings of a transverse affine coordinate. |
| [`Heat/LiftedPhase.lean`](../Heat/LiftedPhase.lean) | 96 | Uniformity of actual oscillator phases at fixed height, including all sites jointly. |
| [`Heat/LimitDenominator.lean`](../Heat/LimitDenominator.lean) | 60 | Unnormalized local tests include the fixed-window partition ratio as the constant-one case. |
| [`Heat/LimitMean.lean`](../Heat/LimitMean.lean) | 74 | Cauchy comparison with no restriction on the relative rates of growth. |
| [`Heat/LimitTail.lean`](../Heat/LimitTail.lean) | 54 | The tails needed for L² approximation are exactly differences of single-window moments. |
| [`Heat/LimitsAtSites.lean`](../Heat/LimitsAtSites.lean) | 84 | Pointwise limits through both edges of a pulse and the oscillator square root. |
| [`Heat/Line.lean`](../Heat/Line.lean) | 140 | One-dimensional coboundary identity for the actual time-integrated current. |
| [`Heat/LinearForm.lean`](../Heat/LinearForm.lean) | 74 | Every single Laplace pairing is determined by the centered momentum. |
| [`Heat/Link.lean`](../Heat/Link.lean) | 91 | Pair tests with prescribed conditional means on opposite sides of a collision. |
| [`Heat/LinkMean.lean`](../Heat/LinkMean.lean) | 114 | The signed tests have exactly matching equilibrium means, including finite resolutions. |
| [`Heat/Liouville.lean`](../Heat/Liouville.lean) | 44 | The complete canonical measure is the normalized Boltzmann tilt of ordinary Darboux volume. |
| [`Heat/LocalBounds.lean`](../Heat/LocalBounds.lean) | 97 | Uniform normalization and second moments for the initial independent blocks. |
| [`Heat/LocalCap.lean`](../Heat/LocalCap.lean) | 74 | Individual sites draw at most the energy at their incident pairs. |
| [`Heat/LocalContinuity.lean`](../Heat/LocalContinuity.lean) | 75 | Conditional expectation is continuous at each attainable boundary field, after averaging the common phase. |
| [`Heat/LocalDispersal.lean`](../Heat/LocalDispersal.lean) | 92 | Removing a local, centered gradient dependence by averaging its translated coefficients. |
| [`Heat/LocalEnergy.lean`](../Heat/LocalEnergy.lean) | 173 | The two physical energies, and their exact continuity equations along a trajectory. |
| [`Heat/LocalFields.lean`](../Heat/LocalFields.lean) | 68 | Local cylinders, the energy and arbitrary admissible environmental densities. |
| [`Heat/LocalIdentity.lean`](../Heat/LocalIdentity.lean) | 53 | An exact torus identity for every mixed current entry at nonnegative lag. |
| [`Heat/LocalLaw.lean`](../Heat/LocalLaw.lean) | 95 | The physical Gibbs tilt relative to the upper reference temperature. |
| [`Heat/LocalMeasure.lean`](../Heat/LocalMeasure.lean) | 55 | The joint distribution of all channels of a local equilibrium observation. |
| [`Heat/LocalMoments.lean`](../Heat/LocalMoments.lean) | 59 | Every bounded Borel test has the correct second moment, uniformly in the site. |
| [`Heat/LocalProbe.lean`](../Heat/LocalProbe.lean) | 75 | Finite probes, exact naturality and deterministic oscillation estimates. |
| [`Heat/LocalPulse.lean`](../Heat/LocalPulse.lean) | 38 | Energy on a clock section depends only on individual incident edges, including at a collision. |
| [`Heat/LocalTails.lean`](../Heat/LocalTails.lean) | 47 | A convergent single-window second moment controls the truncation error on all large tori. |
| [`Heat/LocalTime.lean`](../Heat/LocalTime.lean) | 125 | Extension of a short-time action by the group law; both signs of real time. |
| [`Heat/LocalVariance.lean`](../Heat/LocalVariance.lean) | 56 | Only boundedly many translates contribute to the conditional variance. |
| [`Heat/LocalVolume.lean`](../Heat/LocalVolume.lean) | 78 | Local Gibbs is exactly the normalized exponential of the actual cell energies on full phase space. |
| [`Heat/LocalWeight.lean`](../Heat/LocalWeight.lean) | 145 | Balance the constant tail against raw initial momenta on one fixed finite set. |
| [`Heat/Locations.lean`](../Heat/Locations.lean) | 92 | Fixed finite offsets on arbitrarily shaped tori. |
| [`Heat/Lone.lean`](../Heat/Lone.lean) | 86 | One centered Laplace factor and separation of the product term. |
| [`Heat/LongLag.lean`](../Heat/LongLag.lean) | 51 | Cross correlations with a disjoint later pulse band. |
| [`Heat/Looking.lean`](../Heat/Looking.lean) | 57 | Composition with forward and inverse lattice steps. |
| [`Heat/LossLimit.lean`](../Heat/LossLimit.lean) | 54 | The integrated error per changed height can be made arbitrarily small. |
| [`Heat/MSE.lean`](../Heat/MSE.lean) | 157 | Real second moments. Elementary bounds used for end effects. |
| [`Heat/Manifold.lean`](../Heat/Manifold.lean) | 88 | A second countable Hausdorff smooth manifold with periodic angles and symplectic transition maps. |
| [`Heat/Marginal.lean`](../Heat/Marginal.lean) | 81 | Continuous compact marginals with convex positive sets. |
| [`Heat/MarginalFlow.lean`](../Heat/MarginalFlow.lean) | 44 | Local absolute continuity suffices even if the global Gibbs state is singular. |
| [`Heat/Marks.lean`](../Heat/Marks.lean) | 110 | A finite continuous observation formula in place of the discontinuous first index. |
| [`Heat/Matched.lean`](../Heat/Matched.lean) | 59 | Only temperatures in the initial window and one layer of neighbors enter the trace estimate. |
| [`Heat/Mate.lean`](../Heat/Mate.lean) | 138 | The symmetric two-port averaging operator and its matching involution. |
| [`Heat/MeasureFlow.lean`](../Heat/MeasureFlow.lean) | 78 | Stationarity of the Liouville and equilibrium measures and regularity of every local Gibbs law. |
| [`Heat/Midpoint.lean`](../Heat/Midpoint.lean) | 84 | Midpoint integral inequality in any finite product of real lines. |
| [`Heat/MixedBound.lean`](../Heat/MixedBound.lean) | 54 | Uniform bounds and measurability of the cross terms before passage to the limit. |
| [`Heat/MixedCylinder.lean`](../Heat/MixedCylinder.lean) | 57 | Replace equal positive parameters one at a time. |
| [`Heat/MixedZero.lean`](../Heat/MixedZero.lean) | 89 | No two different centered momentum factors survive in an invariant fluctuation. |
| [`Heat/Mixture.lean`](../Heat/Mixture.lean) | 143 | Convex interpolation between the two physical cuts of a band, including partial initial events. |
| [`Heat/Modulate.lean`](../Heat/Modulate.lean) | 93 | A finite oscillatory lag integral of the backward recurrence. |
| [`Heat/Modulus.lean`](../Heat/Modulus.lean) | 80 | A volume-independent modulus for physical Green–Kubo correlations. |
| [`Heat/Moments.lean`](../Heat/Moments.lean) | 110 | From row sums to the distribution of one gate. For both moments the mass already accumulated multiplies a difference of consecutive mesh averages. |
| [`Heat/MomentumCylinder.lean`](../Heat/MomentumCylinder.lean) | 49 | Finite Laplace monomials and their equal-parameter diagonal. |
| [`Heat/MomentumExpansion.lean`](../Heat/MomentumExpansion.lean) | 68 | A finite powerset identity treats every momentum factor of a product. |
| [`Heat/MomentumScreen.lean`](../Heat/MomentumScreen.lean) | 53 | Compact encoding of all momenta on a countable set. |
| [`Heat/MovingWindow.lean`](../Heat/MovingWindow.lean) | 81 | Almost sure local agreement at arbitrary times in both directions. |
| [`Heat/NearPair.lean`](../Heat/NearPair.lean) | 90 | Exact overlap correction when the energy measurements share a collision. |
| [`Heat/Nearby.lean`](../Heat/Nearby.lean) | 140 | Local observables at fixed times. Finite dependence and convergence of mixed moments. |
| [`Heat/NoStretch.lean`](../Heat/NoStretch.lean) | 67 | Vanishing of integrated non-energy currents for a bond and spatial tests. |
| [`Heat/NoWalls.lean`](../Heat/NoWalls.lean) | 45 | The infinite-volume law gives no mass to the boundary of any clock constraint. |
| [`Heat/Observables.lean`](../Heat/Observables.lean) | 86 | Both physical components, including the fragments of the first and last collisions. |
| [`Heat/Observations.lean`](../Heat/Observations.lean) | 48 | The physical functions on the quotient states in every incoming chart. |
| [`Heat/ObserveAngles.lean`](../Heat/ObserveAngles.lean) | 63 | Draw the root angle and a countable gas independently of the relative height field. |
| [`Heat/OneCoefficient.lean`](../Heat/OneCoefficient.lean) | 73 | An actual scalar complement after closure of the static modes. |
| [`Heat/OneEdit.lean`](../Heat/OneEdit.lean) | 97 | Changing a single unused coordinate can only affect the incident momenta in one matching. |
| [`Heat/OneRepresentative.lean`](../Heat/OneRepresentative.lean) | 71 | The same one-point representative works against every invariant. |
| [`Heat/OneTape.lean`](../Heat/OneTape.lean) | 93 | A single-coordinate resampling and the two time orientations. |
| [`Heat/Open.lean`](../Heat/Open.lean) | 127 | Invariant-field subtraction and the open stretch-current infimum for the autonomous model. |
| [`Heat/OpenFields.lean`](../Heat/OpenFields.lean) | 54 | Neither heat nor stretch has a projected component in the full fixed subspace. |
| [`Heat/OpenMinimum.lean`](../Heat/OpenMinimum.lean) | 44 | The volume-first minimum is attained with zero drive, also for the closure. |
| [`Heat/OrbitCharts.lean`](../Heat/OrbitCharts.lean) | 148 | The actual deterministic trajectory in physical coordinates, with real lifts and periodic angles. |
| [`Heat/Ordinary.lean`](../Heat/Ordinary.lean) | 75 | The thermodynamic ordered tensor has an ordinary improper Green-Kubo integral. |
| [`Heat/Oscillator.lean`](../Heat/Oscillator.lean) | 106 | Real displacement and its kinematic current at arbitrary times. |
| [`Heat/Oscillatory.lean`](../Heat/Oscillatory.lean) | 81 | The difference of two late cutoffs evolves by pure averaging near the source. |
| [`Heat/Outside.lean`](../Heat/Outside.lean) | 97 | A product identity for one pair and an arbitrary other momentum test. |
| [`Heat/Overhead.lean`](../Heat/Overhead.lean) | 39 | The total boundary cost per site vanishes in the rectangular filter. |
| [`Heat/Overlap.lean`](../Heat/Overlap.lean) | 72 | A shared matching for times in overlapping measurement bands. |
| [`Heat/Packet.lean`](../Heat/Packet.lean) | 104 | The exact current mean from a tagged physical wire, up to bounded endpoints. |
| [`Heat/PacketBound.lean`](../Heat/PacketBound.lean) | 85 | Volume-uniform control for a family of single-coordinate cancellations. |
| [`Heat/PairAccess.lean`](../Heat/PairAccess.lean) | 57 | Swap and tangent identities at every matching where the pair is active. |
| [`Heat/PairFrame.lean`](../Heat/PairFrame.lean) | 108 | The difference of two measurements is the difference of two centered tests. |
| [`Heat/PairLimit.lean`](../Heat/PairLimit.lean) | 53 | For an invariant field, the weighted pairing recovers the zero-lag pairing at any fixed positive width. |
| [`Heat/PairRate.lean`](../Heat/PairRate.lean) | 52 | Conservation of a weighted rate between any two ports. |
| [`Heat/PairTransport.lean`](../Heat/PairTransport.lean) | 49 | A gate invariant pairs equally with the two conditional means of a score. |
| [`Heat/PairWeight.lean`](../Heat/PairWeight.lean) | 65 | A bound for the squared Abel average of the mixed current pairing per cell. |
| [`Heat/PairingLinear.lean`](../Heat/PairingLinear.lean) | 73 | Elementary linear operations on thermodynamic pairings. |
| [`Heat/Parabolic.lean`](../Heat/Parabolic.lean) | 62 | Finite-value comparison for a parabolic barrier in separation distance. |
| [`Heat/Parallel.lean`](../Heat/Parallel.lean) | 144 | Local scatterings on a finite or infinite matching of A and B ports. |
| [`Heat/Parity.lean`](../Heat/Parity.lean) | 51 | Exact action of the correction on the two nonconstant modes. |
| [`Heat/PatchBudget.lean`](../Heat/PatchBudget.lean) | 64 | Only the raw momenta from the neighborhood can contribute to the tilted cells. |
| [`Heat/PatchDensity.lean`](../Heat/PatchDensity.lean) | 61 | The physical reweighting of the whole torus is a function of the same fixed patch in every sufficiently large box. |
| [`Heat/PatchExponential.lean`](../Heat/PatchExponential.lean) | 53 | A volume-independent integrable upper bound including positive local changes of inverse temperature. |
| [`Heat/PatchShift.lean`](../Heat/PatchShift.lean) | 44 | Add the expected changes over finitely many sites. |
| [`Heat/PatchVariation.lean`](../Heat/PatchVariation.lean) | 48 | Finite windows of the centered periodic height field converge in total variation. |
| [`Heat/PathRegularity.lean`](../Heat/PathRegularity.lean) | 44 | Hamilton paths are continuous in the actual atlas, with no continuity assumption. |
| [`Heat/PathStable.lean`](../Heat/PathStable.lean) | 77 | Agreement of a growing window of actual two-sided section data. |
| [`Heat/PathUniqueness.lean`](../Heat/PathUniqueness.lean) | 52 | Two velocities agree in every common chart. The equality set of two trajectories is open and closed. |
| [`Heat/Pending.lean`](../Heat/Pending.lean) | 81 | The exact open-edge time integral and both fractional endpoints. |
| [`Heat/PerVolume.lean`](../Heat/PerVolume.lean) | 77 | Fluctuation inner products and conditional disintegration on each periodic box. |
| [`Heat/Period.lean`](../Heat/Period.lean) | 109 | Periodic geometry in the common angular variable and two-time second moments. |
| [`Heat/PeriodAverage.lean`](../Heat/PeriodAverage.lean) | 79 | A common clock period is equivalent to redrawing the origin angle. |
| [`Heat/PeriodCell.lean`](../Heat/PeriodCell.lean) | 73 | A complete period of a pulse train integrates to a single cell. |
| [`Heat/PeriodFixed.lean`](../Heat/PeriodFixed.lean) | 57 | A period-two invariant transported to a different cut stays invariant. |
| [`Heat/PermuteWeight.lean`](../Heat/PermuteWeight.lean) | 113 | Averaging translated coefficients instead of moving the tested momentum. |
| [`Heat/Permuted.lean`](../Heat/Permuted.lean) | 95 | Testing a finite product after relabeling momentum offsets. |
| [`Heat/Perturb.lean`](../Heat/Perturb.lean) | 122 | Comparing a true two-temperature block to the equal-temperature block. |
| [`Heat/Phase.lean`](../Heat/Phase.lean) | 129 | The oscillator phases are genuine independent circle coordinates in equilibrium. |
| [`Heat/Physical.lean`](../Heat/Physical.lean) | 38 | Simultaneous smoothness, energy, and full Poisson laws, in intrinsic differential form. |
| [`Heat/PhysicalCurrents.lean`](../Heat/PhysicalCurrents.lean) | 57 | The heat and displacement processes are actual orbits under the autonomous map. |
| [`Heat/PhysicalFlux.lean`](../Heat/PhysicalFlux.lean) | 65 | Physical Fourier mean and transport of variance estimates to subsets. |
| [`Heat/PhysicalFrame.lean`](../Heat/PhysicalFrame.lean) | 60 | The equilibrium law in coordinates of the complete Darboux frame. |
| [`Heat/PhysicalMean.lean`](../Heat/PhysicalMean.lean) | 107 | From the true local Gibbs measure to the diffusing physical components. |
| [`Heat/PhysicalSampling.lean`](../Heat/PhysicalSampling.lean) | 84 | Transfer from the common sample to the real Gibbs integral at each observation site. |
| [`Heat/PhysicalSpan.lean`](../Heat/PhysicalSpan.lean) | 91 | Each static plus energy representative is exactly invariant at every volume. |
| [`Heat/Pieces.lean`](../Heat/Pieces.lean) | 128 | Partially advanced products are admissible for the two erasure estimates. |
| [`Heat/Places.lean`](../Heat/Places.lean) | 104 | Observation at a moving root in growing tori. |
| [`Heat/Plane.lean`](../Heat/Plane.lean) | 83 | Exact exponential compensation and a uniform bound on the Fourier error. |
| [`Heat/PointMass.lean`](../Heat/PointMass.lean) | 89 | No off-origin atoms via triangular kernels and dominated convergence. |
| [`Heat/Pointwise.lean`](../Heat/Pointwise.lean) | 58 | A finite observation depends only on an eventually stable set of data. |
| [`Heat/Poisson.lean`](../Heat/Poisson.lean) | 57 | Inverting the complete symplectic form, including internal and static pairs. |
| [`Heat/PortFactor.lean`](../Heat/PortFactor.lean) | 106 | Conditional cancellation over one exponential momentum coordinate. |
| [`Heat/PortNorm.lean`](../Heat/PortNorm.lean) | 121 | Exact fiber norm for any square integrable, centered momentum factor. |
| [`Heat/PortSamples.lean`](../Heat/PortSamples.lean) | 52 | Orthogonal centered copies of a single Laplace factor at disjoint ports. |
| [`Heat/Positive.lean`](../Heat/Positive.lean) | 106 | Uniform bounds on all dyadic rows. |
| [`Heat/Power.lean`](../Heat/Power.lean) | 113 | Phase averaging and stationarity, formulated directly for real sample paths. |
| [`Heat/PowerTrial.lean`](../Heat/PowerTrial.lean) | 67 | A finite Laplace bound for pairing the current with an arbitrary square-integrable field. |
| [`Heat/Prefix.lean`](../Heat/Prefix.lean) | 66 | Compare a time cutoff to full oscillatory pulses up to its last round. |
| [`Heat/Pressure.lean`](../Heat/Pressure.lean) | 123 | Partition functions for opposite perturbations of a strongly log-concave weight. |
| [`Heat/PressureVariance.lean`](../Heat/PressureVariance.lean) | 84 | A second-moment inequality from the two exponential tilts of the finite height law. |
| [`Heat/Primitive.lean`](../Heat/Primitive.lean) | 67 | Convergence of every interleaved potential to the integrated temperature. |
| [`Heat/Probe.lean`](../Heat/Probe.lean) | 85 | Realizing arbitrary signed scalar data by equilibrium correlations. |
| [`Heat/ProbeAlgebra.lean`](../Heat/ProbeAlgebra.lean) | 72 | The bounded probes form an algebra. |
| [`Heat/ProductLoss.lean`](../Heat/ProductLoss.lean) | 46 | Multiplicative errors need only be charged at the incident edges. |
| [`Heat/Products.lean`](../Heat/Products.lean) | 147 | Independent coordinate replacements and rearrangements of product measures. |
| [`Heat/Profile.lean`](../Heat/Profile.lean) | 66 | Initial profiles and explicit errors on every fixed microscopic dependence cone. |
| [`Heat/ProfileFrame.lean`](../Heat/ProfileFrame.lean) | 55 | Full-measure regular input for every positive profile, with its exact finite-volume marginal. |
| [`Heat/ProjectFiber.lean`](../Heat/ProjectFiber.lean) | 48 | Orthogonality of the residual against observed tests in almost every fiber. |
| [`Heat/ProjectTotal.lean`](../Heat/ProjectTotal.lean) | 46 | Conditional expectation in the observed variables and its kernel. |
| [`Heat/Projection.lean`](../Heat/Projection.lean) | 108 | Two projections: orthogonality to all time-invariant fields and the constrained Laplace norm. |
| [`Heat/ProjectionBound.lean`](../Heat/ProjectionBound.lean) | 44 | No invariant overlap follows from a vanishing Abel weight. No locality of the field enters. |
| [`Heat/ProjectionError.lean`](../Heat/ProjectionError.lean) | 82 | The strong closure of the actual static and energy span equals the fixed subspace. |
| [`Heat/Propagation.lean`](../Heat/Propagation.lean) | 120 | Concatenation across all returns of the autonomous circuit. A uniform joint variance bound. |
| [`Heat/Proportion.lean`](../Heat/Proportion.lean) | 77 | A single susceptibility determines all the one-point Laplace pairings. |
| [`Heat/PulseMass.lean`](../Heat/PulseMass.lean) | 51 | A single exchange is orthogonal to every pulse-invariant function. |
| [`Heat/PulseMeas.lean`](../Heat/PulseMeas.lean) | 52 | Measurability of the physical energy as a function of unrestricted local data. |
| [`Heat/Pulses.lean`](../Heat/Pulses.lean) | 124 | The measured current is a continuous function of time. Its integral includes both end bands. |
| [`Heat/Quadrature.lean`](../Heat/Quadrature.lean) | 74 | Convergence of the spatial Riemann sum with the Euclidean Lebesgue normalization. |
| [`Heat/Quantile.lean`](../Heat/Quantile.lean) | 143 | A one-dimensional nonnegative compact density and its inverse distribution function. |
| [`Heat/QuarterTurn.lean`](../Heat/QuarterTurn.lean) | 65 | Exact two-time displacement correlation at fixed oscillator energies. |
| [`Heat/RateCoverage.lean`](../Heat/RateCoverage.lean) | 45 | Propagation of the rate equation on a periodic box. |
| [`Heat/RateStep.lean`](../Heat/RateStep.lean) | 49 | A one-factor divided difference in terms of the next higher diagonal. |
| [`Heat/Rates.lean`](../Heat/Rates.lean) | 92 | Bounded Laplace test functions and their one-sided difference quotients. |
| [`Heat/RawAngular.lean`](../Heat/RawAngular.lean) | 80 | Equivalence of the period cell integral and the pinned integral on gradients. |
| [`Heat/RawSamples.lean`](../Heat/RawSamples.lean) | 69 | Use one copy of the countable momentum and scatterer array as a source of finite and infinite readings. |
| [`Heat/Ray.lean`](../Heat/Ray.lean) | 66 | Laplace tests of the full momentum field. |
| [`Heat/RayPair.lean`](../Heat/RayPair.lean) | 74 | Factor a Laplace cylinder at two specified ports. |
| [`Heat/RaySwap.lean`](../Heat/RaySwap.lean) | 71 | Edge exchange and composition of transpositions. |
| [`Heat/Reachable.lean`](../Heat/Reachable.lean) | 82 | Connectivity from the anchored sites for separate and joined rectangles. |
| [`Heat/ReadCoefficient.lean`](../Heat/ReadCoefficient.lean) | 74 | The coefficient of the energy mode converges in the full rectangular limit. |
| [`Heat/ReadLag.lean`](../Heat/ReadLag.lean) | 96 | A uniform endpoint estimate for the full ordered tensor. |
| [`Heat/ReadVariance.lean`](../Heat/ReadVariance.lean) | 52 | Centering contracts the error and removes all disjoint conditional covariances. |
| [`Heat/ReadingMap.lean`](../Heat/ReadingMap.lean) | 88 | The uniform norm controls fluctuation variance before the volume limit. |
| [`Heat/Readout.lean`](../Heat/Readout.lean) | 89 | Realizing the scalar equations by expectations on the actual circuit. |
| [`Heat/RealAxis.lean`](../Heat/RealAxis.lean) | 44 | Thermodynamic limit at positive width and boundary values at fixed real frequency. |
| [`Heat/Realizations.lean`](../Heat/Realizations.lean) | 110 | The tested empirical fields and the actual bond and cut currents at each fixed macroscopic scale. |
| [`Heat/Realized.lean`](../Heat/Realized.lean) | 61 | Realizing centered products on the full-measure regular sets. |
| [`Heat/Reanchor.lean`](../Heat/Reanchor.lean) | 78 | Moving the root height by three volume-preserving shears. |
| [`Heat/RecoverStrength.lean`](../Heat/RecoverStrength.lean) | 72 | The equal-time norm already forces convergence of the compensator strength. |
| [`Heat/RecoverVolume.lean`](../Heat/RecoverVolume.lean) | 45 | Recover unweighted Liouville volume by cancelling the positive Gibbs density. |
| [`Heat/Rectangles.lean`](../Heat/Rectangles.lean) | 78 | Unrestricted rectangular thermodynamic filter and centered reduction. |
| [`Heat/RegularTest.lean`](../Heat/RegularTest.lean) | 88 | Approximability in the seed variables and linearity of the test class. |
| [`Heat/Regularity.lean`](../Heat/Regularity.lean) | 83 | A uniform modulus in lag. The whole support fits in one matching for nearby observations. |
| [`Heat/Relate.lean`](../Heat/Relate.lean) | 72 | The two conditional-mean tests at an arbitrary fixed edge, with no timing condition. |
| [`Heat/Relative.lean`](../Heat/Relative.lean) | 56 | Compact space of height differences and a separating algebra. |
| [`Heat/RemoveTape.lean`](../Heat/RemoveTape.lean) | 67 | Exact cancellation of one label on an internal canonical square. |
| [`Heat/Rephase.lean`](../Heat/Rephase.lean) | 71 | Separating the rotation of the clock from the evolution of the gas in a single-factor test. |
| [`Heat/Replace.lean`](../Heat/Replace.lean) | 150 | Equilibrium resampling of an inactive port or one complete scatter input. |
| [`Heat/ReplaceTape.lean`](../Heat/ReplaceTape.lean) | 48 | Independent replacement of either entire internal tape. |
| [`Heat/ReplicaGrid.lean`](../Heat/ReplicaGrid.lean) | 81 | Wiring disjoint replicas into a single periodic rectangle. |
| [`Heat/Replicas.lean`](../Heat/Replicas.lean) | 70 | Product Lebesgue measures and additive probes on independent copies. |
| [`Heat/Resample.lean`](../Heat/Resample.lean) | 59 | A covariance estimate against a conditionally centered test. |
| [`Heat/Reserve.lean`](../Heat/Reserve.lean) | 65 | Continuity of pairing against a perturbation of one pair in the translate sum. |
| [`Heat/Residue.lean`](../Heat/Residue.lean) | 94 | An upper bound tested against any single-coordinate cancellation. |
| [`Heat/ResolventLetter.lean`](../Heat/ResolventLetter.lean) | 95 | The mean and redistribution equation for centered Laplace tests. |
| [`Heat/Returns.lean`](../Heat/Returns.lean) | 181 | Absolute times and incoming data of the actual deterministic returns. |
| [`Heat/ReverseTime.lean`](../Heat/ReverseTime.lean) | 110 | Quiet cuts and reversal of the axial schedule in dimensions one and two. |
| [`Heat/Reweight.lean`](../Heat/Reweight.lean) | 90 | Exact conditional identities supported on the self and reflected branches. |
| [`Heat/Rewire.lean`](../Heat/Rewire.lean) | 117 | Uniform comparison after changing a set of nearest-neighbor identifications. |
| [`Heat/RimChain.lean`](../Heat/RimChain.lean) | 96 | Successive short constraints on every seam, for arbitrary aspect ratios. |
| [`Heat/RimCount.lean`](../Heat/RimCount.lean) | 63 | Exact boundary costs independent of the number of replicas. |
| [`Heat/RootLimit.lean`](../Heat/RootLimit.lean) | 80 | The local limit is uniform in the observation site. |
| [`Heat/RootLoss.lean`](../Heat/RootLoss.lean) | 50 | All neighboring losses have the same origin average. |
| [`Heat/RootStationary.lean`](../Heat/RootStationary.lean) | 52 | Every translated height environment gives the same finite-volume expectation. |
| [`Heat/RotateMean.lean`](../Heat/RotateMean.lean) | 105 | Restoring the uniform common angular coordinate. |
| [`Heat/Rotation.lean`](../Heat/Rotation.lean) | 125 | Every lag of the heat versus physical stretch block vanishes by integration over the circle. |
| [`Heat/Rounds.lean`](../Heat/Rounds.lean) | 202 | From ordered single-port events to a cycle of one-axis diffusion operators. |
| [`Heat/Routed.lean`](../Heat/Routed.lean) | 49 | Signed energy sensitivity between different cells. |
| [`Heat/Rows.lean`](../Heat/Rows.lean) | 77 | Variance from row sums of the covariance matrix, without an independence assumption. |
| [`Heat/Safe.lean`](../Heat/Safe.lean) | 69 | One invariant full-measure set suffices simultaneously for all matchings. |
| [`Heat/SampleBox.lean`](../Heat/SampleBox.lean) | 52 | At every observation site this labelling recovers the exact finite Gibbs sample. |
| [`Heat/SampleReading.lean`](../Heat/SampleReading.lean) | 47 | Read exactly the same coordinates at every site once the fixed patch fits. |
| [`Heat/SamplingGrid.lean`](../Heat/SamplingGrid.lean) | 75 | A single array of equilibrium variables couples the samples on growing boxes. |
| [`Heat/ScaleSpecification.lean`](../Heat/ScaleSpecification.lean) | 28 | Scale-dependent smooth cutoffs and ordered limits of actual mean square errors. |
| [`Heat/ScaledTest.lean`](../Heat/ScaledTest.lean) | 54 | From an unscaled variance, a uniform mean error and deterministic quadrature to mean square. |
| [`Heat/Scaling.lean`](../Heat/Scaling.lean) | 76 | Characteristic functions at diffusive scales with arbitrary varying schedules. |
| [`Heat/Scan.lean`](../Heat/Scan.lean) | 91 | The cumulative bump and instantaneous current in incoming coordinates, also at all endpoints. |
| [`Heat/ScanDerivative.lean`](../Heat/ScanDerivative.lean) | 61 | The full ambient Fréchet derivative through a pulse. |
| [`Heat/Schedule.lean`](../Heat/Schedule.lean) | 153 | Autonomous propagation in lifted angle coordinates. Each return of a clock triggers exactly the same canonical identification. |
| [`Heat/ScoreBound.lean`](../Heat/ScoreBound.lean) | 58 | Uniform cost at any fixed depth, independent of pair energy. |
| [`Heat/ScreenDensity.lean`](../Heat/ScreenDensity.lean) | 60 | Uniform density of the exponential polynomials on the countable compact cube. |
| [`Heat/ScreenIntegral.lean`](../Heat/ScreenIntegral.lean) | 67 | A vanishing Laplace transform annihilates all continuous functions on the cube. |
| [`Heat/ScreenMon.lean`](../Heat/ScreenMon.lean) | 68 | The Laplace test set contains every coordinate and is multiplicatively closed. |
| [`Heat/ScriptMean.lean`](../Heat/ScriptMean.lean) | 54 | A centered letter suffices for vanishing conditional mean on large tori. |
| [`Heat/Secant.lean`](../Heat/Secant.lean) | 113 | From fixed-length secants to one-step gradients on a diffusive mesh. |
| [`Heat/SectionMeas.lean`](../Heat/SectionMeas.lean) | 81 | Joint measurability in the angular environment: discrete choices and the moving windows. |
| [`Heat/SectionProjection.lean`](../Heat/SectionProjection.lean) | 52 | Disintegrating invariance and the vanishing energy moments simultaneously. |
| [`Heat/Sections.lean`](../Heat/Sections.lean) | 123 | Periodic physical states and the explicit partial equivalences to the model vector space. |
| [`Heat/SectorVolume.lean`](../Heat/SectorVolume.lean) | 67 | Period translations preserve volume and the cut faces are null. |
| [`Heat/Segment.lean`](../Heat/Segment.lean) | 96 | A unit speed segment, normal side convention, and exact crossing bijection. |
| [`Heat/Selectors.lean`](../Heat/Selectors.lean) | 81 | Selecting active gates in a lifted finite stencil. |
| [`Heat/Senses.lean`](../Heat/Senses.lean) | 54 | Continuous readings of all physical section coordinates in a fixed finite window. |
| [`Heat/SeparableTerm.lean`](../Heat/SeparableTerm.lean) | 82 | Factorized observables for moments, phase, labels and internal coordinates. |
| [`Heat/SeparateSensors.lean`](../Heat/SeparateSensors.lean) | 86 | All five kinds of coordinate projection occur in the algebra. |
| [`Heat/ShareGradient.lean`](../Heat/ShareGradient.lean) | 58 | Derivatives of the positive physical energy shares, including every neighboring interaction. |
| [`Heat/Shared.lean`](../Heat/Shared.lean) | 69 | Comparison in a common restricted domain with a controlled boundary cost. |
| [`Heat/Shield.lean`](../Heat/Shield.lean) | 95 | Local weights insensitive to the distinguished seed on a specified family of edges. |
| [`Heat/ShiftedGaussian.lean`](../Heat/ShiftedGaussian.lean) | 74 | A common integrable Gaussian majorant on bounded translations and compact time windows. |
| [`Heat/ShortLag.lean`](../Heat/ShortLag.lean) | 84 | Raw tag covariances on both sides of one short matching. |
| [`Heat/Side.lean`](../Heat/Side.lean) | 81 | L² transport through one axial family of crossing gates under the physical Gibbs law. |
| [`Heat/Simultaneous.lean`](../Heat/Simultaneous.lean) | 52 | Joint limits at finitely many times and tests, with no angular or thermal independence between observations. |
| [`Heat/SingleBond.lean`](../Heat/SingleBond.lean) | 67 | Single physical bond Fourier law uniformly in clocks and observation sites. |
| [`Heat/SingleLift.lean`](../Heat/SingleLift.lean) | 52 | Changing a single height costs only incoming and outgoing bonds. |
| [`Heat/SingleSlope.lean`](../Heat/SingleSlope.lean) | 70 | At most one translated copy of a given internal coordinate changes. |
| [`Heat/SiteBounds.lean`](../Heat/SiteBounds.lean) | 62 | Temperature-independent readings are controlled in L² of the common initial sample. |
| [`Heat/Slicing.lean`](../Heat/Slicing.lean) | 62 | Tonelli on the open periodic cell with its exact height-dependent rectangular sections. |
| [`Heat/Slope.lean`](../Heat/Slope.lean) | 130 | Uniform affine bounds on the Einstein–Helfand variance of the continuous current. |
| [`Heat/SlowMode.lean`](../Heat/SlowMode.lean) | 102 | Estimates for a bounded oscillation after averaging. |
| [`Heat/SmallShifts.lean`](../Heat/SmallShifts.lean) | 47 | Continuity under short translations upgrades the weak limit of finite marginals. |
| [`Heat/Smooth.lean`](../Heat/Smooth.lean) | 79 | Passing heat kernel derivatives through the compact perturbation. |
| [`Heat/SmoothedLaw.lean`](../Heat/SmoothedLaw.lean) | 59 | Weak convergence on a compact space gives uniform convergence after smoothing. |
| [`Heat/Smoothing.lean`](../Heat/Smoothing.lean) | 63 | A continuous probability kernel up to a fixed positive normalization. |
| [`Heat/Source.lean`](../Heat/Source.lean) | 142 | Square integrability and normalization of the physical point source, with arbitrary angular law. |
| [`Heat/Spare.lean`](../Heat/Spare.lean) | 68 | Translate sums with bounded incidence and a pair reserved for resampling. |
| [`Heat/SparseRows.lean`](../Heat/SparseRows.lean) | 39 | Bound by the number of intersecting translates in each covariance row. |
| [`Heat/Specific.lean`](../Heat/Specific.lean) | 48 | Thermal mass and heat capacity under the full equilibrium law. |
| [`Heat/Specification.lean`](../Heat/Specification.lean) | 776 | Volume-first open heat transport on an autonomous lattice The integer labels below describe a trajectory in canonical sections. The two port energies are positive momenta. Each... |
| [`Heat/SpinBracket.lean`](../Heat/SpinBracket.lean) | 68 | All canonical oscillator brackets, from the derivatives on the glued manifold. |
| [`Heat/SpinChart.lean`](../Heat/SpinChart.lean) | 81 | The real displacement and its conjugate are smooth across every identification. |
| [`Heat/SpinDerivative.lean`](../Heat/SpinDerivative.lean) | 58 | Radial and angular parts of the full displacement and momentum derivatives. |
| [`Heat/SpinTest.lean`](../Heat/SpinTest.lean) | 75 | All local velocity pairs possess site-uniform thermodynamic limits. |
| [`Heat/Split.lean`](../Heat/Split.lean) | 55 | Block factorization by a measure preserving replacement, before and after tilting. |
| [`Heat/StabilityRatio.lean`](../Heat/StabilityRatio.lean) | 40 | A variation estimate on normalized positive expectations. The denominator in the bound is the limiting mass. |
| [`Heat/StableHits.lean`](../Heat/StableHits.lean) | 97 | A common continuous clock makes every fixed finite list of update decisions locally constant almost surely. |
| [`Heat/StableScan.lean`](../Heat/StableScan.lean) | 72 | Open branches keep the exchange constant and the energy and current smooth to every order. |
| [`Heat/StableStep.lean`](../Heat/StableStep.lean) | 101 | Agreement through every incident update and the unhit case. |
| [`Heat/Stage.lean`](../Heat/Stage.lean) | 119 | Propagation of a general linear response. The scalar record may include earlier observations. |
| [`Heat/StartBounds.lean`](../Heat/StartBounds.lean) | 53 | Uniform bounds for Gibbs starting sections after the initial matching. |
| [`Heat/StaticMarks.lean`](../Heat/StaticMarks.lean) | 86 | Finite-incidence resampling for the independent static marks. |
| [`Heat/StaticOrthogonal.lean`](../Heat/StaticOrthogonal.lean) | 82 | Orthogonality of the entire closed static sector and the coefficient readout. |
| [`Heat/StaticVolume.lean`](../Heat/StaticVolume.lean) | 68 | The wall weight is the exact determinant. The remaining coordinates stay independent and uniform. |
| [`Heat/Stationary.lean`](../Heat/Stationary.lean) | 116 | Equilibrium propagation across arbitrary time sections on countable graphs. |
| [`Heat/StayBranch.lean`](../Heat/StayBranch.lean) | 45 | Every regular state admits a positive-measure fresh strip with no transfer. |
| [`Heat/Stencil.lean`](../Heat/Stencil.lean) | 77 | A finite telescope of weak comparisons, one active edge at a time. |
| [`Heat/Stretch.lean`](../Heat/Stretch.lean) | 97 | Integrated stretch currents for arbitrary measurable phases. No independence assumptions. |
| [`Heat/StretchCube.lean`](../Heat/StretchCube.lean) | 61 | Scale an open unit cube. The determinant supplies the unnormalized volume of the rectangle. |
| [`Heat/StretchMoments.lean`](../Heat/StretchMoments.lean) | 66 | Uniform second moments of compensated velocity sums. |
| [`Heat/StretchSpectrum.lean`](../Heat/StretchSpectrum.lean) | 64 | Thermodynamic velocity power, including a strictly positive equal-time value. |
| [`Heat/StrictResponse.lean`](../Heat/StrictResponse.lean) | 56 | Exact excess cost over the open value at every positive width. |
| [`Heat/Stripe.lean`](../Heat/Stripe.lean) | 66 | Triangular tests of any linear observable of an even log-concave density. |
| [`Heat/StructureFactor.lean`](../Heat/StructureFactor.lean) | 92 | Diffusive dynamic structure factor for the two physical cell energies, including time zero. |
| [`Heat/SupportHeat.lean`](../Heat/SupportHeat.lean) | 51 | An explicit finite domain of dependence of the local density change. |
| [`Heat/Susceptibility.lean`](../Heat/Susceptibility.lean) | 63 | Static normalization and the real-space thermodynamic structure factor. |
| [`Heat/SweepVolume.lean`](../Heat/SweepVolume.lean) | 70 | Pass between the fixed-angle right section and the incoming section without a volume factor. |
| [`Heat/Symbol.lean`](../Heat/Symbol.lean) | 68 | The exact multiplier of a single-axis average and its real logarithm. |
| [`Heat/SymmetricPeak.lean`](../Heat/SymmetricPeak.lean) | 42 | Symmetric midpoint inequalities persist at the limit and exclude atoms at the two walls. |
| [`Heat/TagCurrent.lean`](../Heat/TagCurrent.lean) | 62 | Equilibrium response of the measured current to one tagged port. |
| [`Heat/TagLimit.lean`](../Heat/TagLimit.lean) | 81 | Thermal kernel from a single physical source, deterministic in the entire height environment. |
| [`Heat/TagMix.lean`](../Heat/TagMix.lean) | 78 | An equilibrium energy measurement as a mixture of the two tagged cuts. |
| [`Heat/TagTrace.lean`](../Heat/TagTrace.lean) | 98 | Exact reversal of each equilibrium tagged physical response. |
| [`Heat/Tally.lean`](../Heat/Tally.lean) | 94 | Time sums taken separately for each axis, with uniformly bounded endpoint errors. |
| [`Heat/Tame.lean`](../Heat/Tame.lean) | 74 | Square-integrable bounds on all sufficiently large coupled samples. |
| [`Heat/Tangent.lean`](../Heat/Tangent.lean) | 78 | The redistribution equation for two independent Laplace parameters in a local test. |
| [`Heat/TapeAssemble.lean`](../Heat/TapeAssemble.lean) | 56 | One canceled internal coordinate yields an admissible term. |
| [`Heat/Temperature.lean`](../Heat/Temperature.lean) | 91 | Bounded temperature data, the Gaussian solution and lattice sampling. |
| [`Heat/TemperatureShift.lean`](../Heat/TemperatureShift.lean) | 54 | The warmer reference temperature can be changed exactly, even for unbounded changes of density. |
| [`Heat/Tent.lean`](../Heat/Tent.lean) | 88 | Compact triangular height windows and their translates. |
| [`Heat/TermSlope.lean`](../Heat/TermSlope.lean) | 76 | A uniform single-coordinate Lipschitz estimate for the translated sum. |
| [`Heat/TermValues.lean`](../Heat/TermValues.lean) | 69 | Multiplication of section readings is pointwise on the regular chart. |
| [`Heat/TerminalTest.lean`](../Heat/TerminalTest.lean) | 83 | Terminal coefficients for a band of partially completed collisions. |
| [`Heat/ThermalRatio.lean`](../Heat/ThermalRatio.lean) | 53 | Exact finite expectation identity at an arbitrary reference temperature, plus a global exponential moment. |
| [`Heat/ThermalWeight.lean`](../Heat/ThermalWeight.lean) | 52 | The Abel weight of the actual heat current in the whole finite Gibbs space. |
| [`Heat/ThermoMean.lean`](../Heat/ThermoMean.lean) | 66 | Spatial mean comparison with a common multiple, uniform in the replication counts. |
| [`Heat/Tile.lean`](../Heat/Tile.lean) | 108 | Open branch domains and their exceptional walls. |
| [`Heat/Tiles.lean`](../Heat/Tiles.lean) | 120 | Exact volumes of half-open Euclidean tiles and lattice point counts. |
| [`Heat/Tilt.lean`](../Heat/Tilt.lean) | 70 | Normalized local Gibbs weights and transport of moments under a bounded tilt. |
| [`Heat/TiltHeight.lean`](../Heat/TiltHeight.lean) | 45 | Uniform average cost for perturbing any one unpinned height. |
| [`Heat/TiltedVariation.lean`](../Heat/TiltedVariation.lean) | 57 | Local Gibbs convergence in total variation with no restriction on the sign of a temperature change in the finite patch. |
| [`Heat/TimeWeight.lean`](../Heat/TimeWeight.lean) | 82 | Projecting arbitrary bounded weights to their dependence on relative coordinates and marks. |
| [`Heat/TimedPlace.lean`](../Heat/TimedPlace.lean) | 72 | The time origin at the observed site is uniform. Integer choices at the old root cancel. |
| [`Heat/Trace.lean`](../Heat/Trace.lean) | 116 | The conditional means and every earlier covariance obey the same asynchronous averaging rule. |
| [`Heat/TraceShift.lean`](../Heat/TraceShift.lean) | 67 | Unpinned coordinates of a finite patch in the actual periodic height law. |
| [`Heat/Track.lean`](../Heat/Track.lean) | 63 | The actual intercell transfer as a difference of tags on the two raw cuts. |
| [`Heat/TrainGauge.lean`](../Heat/TrainGauge.lean) | 56 | Instantaneous physical currents in the autonomous coordinates. |
| [`Heat/TranslateTest.lean`](../Heat/TranslateTest.lean) | 48 | Moving the perturbation from a density to a continuous test. |
| [`Heat/Transpose.lean`](../Heat/Transpose.lean) | 76 | The negative-lag response and existence of all ordered thermodynamic correlations. |
| [`Heat/Tree.lean`](../Heat/Tree.lean) | 121 | Finite binary averages, with a probability law on any measurable target space. |
| [`Heat/Trim.lean`](../Heat/Trim.lean) | 73 | Removing the bounded endpoint discrepancy on a single crossing wire. |
| [`Heat/Truncated.lean`](../Heat/Truncated.lean) | 47 | Finite-cutoff Fourier integrals of the ordered thermal correlations. |
| [`Heat/Turn.lean`](../Heat/Turn.lean) | 104 | The common height period is two and each oscillator has its own unit period. |
| [`Heat/TurnMesh.lean`](../Heat/TurnMesh.lean) | 83 | Physical section coordinates are equivariant under all deck transformations. |
| [`Heat/TwoFactors.lean`](../Heat/TwoFactors.lean) | 74 | Extracting both factors at one edge, with constants for absent factors. |
| [`Heat/Unfold.lean`](../Heat/Unfold.lean) | 154 | Disintegration of the *same* input coordinate, not an external noise source. |
| [`Heat/Uniform.lean`](../Heat/Uniform.lean) | 120 | Uniformity in the observation window, the starting age and the entire clock field. |
| [`Heat/UniformReading.lean`](../Heat/UniformReading.lean) | 65 | Stone–Weierstrass approximation by finite linear combinations with the same window. |
| [`Heat/UniformTails.lean`](../Heat/UniformTails.lean) | 57 | A Cauchy estimate uniform all the way down to zero frequency. |
| [`Heat/UnitDense.lean`](../Heat/UnitDense.lean) | 50 | Bounded continuous approximation, preserving both endpoints of the test range. |
| [`Heat/UnitExtend.lean`](../Heat/UnitExtend.lean) | 37 | Pass a uniform bound for continuous tests to arbitrary measurable tests. |
| [`Heat/Upcoming.lean`](../Heat/Upcoming.lean) | 75 | Locating a cut in the doubly infinite sequence of events on each port. |
| [`Heat/VanishingPairing.lean`](../Heat/VanishingPairing.lean) | 54 | A final Laplace factor can be moved to arbitrarily many unused ports. |
| [`Heat/Variance.lean`](../Heat/Variance.lean) | 101 | Centering conventions and estimates for non-equilibrium real observables. |
| [`Heat/VelocityBand.lean`](../Heat/VelocityBand.lean) | 65 | Strict positive response at positive width, with a linear upper bound at zero. |
| [`Heat/VelocityOrbit.lean`](../Heat/VelocityOrbit.lean) | 60 | Stretch flow is a derivative along a measure-preserving orbit. |
| [`Heat/VelocityRange.lean`](../Heat/VelocityRange.lean) | 78 | The physical stretch fluctuations have nonzero strength and bounded primitive. |
| [`Heat/VelocityWeight.lean`](../Heat/VelocityWeight.lean) | 65 | A uniform small-width bound for stretch, even if the compensation strength has no limit. |
| [`Heat/ViewLaw.lean`](../Heat/ViewLaw.lean) | 43 | The exact finite-volume distribution of a full local reading is independent of the observation site. |
| [`Heat/ViewVariation.lean`](../Heat/ViewVariation.lean) | 55 | Total variation for a full local window under the equilibrium law. |
| [`Heat/Visit.lean`](../Heat/Visit.lean) | 66 | Integer numbering of events on a port, including both wires at a crossing. |
| [`Heat/Volume.lean`](../Heat/Volume.lean) | 124 | Liouville volume, including the countable assembly of disjoint charts. |
| [`Heat/VolumeFirst.lean`](../Heat/VolumeFirst.lean) | 102 | Volume before transform: existence of local-in-lag thermodynamic clusters and a unique DC on all of them. |
| [`Heat/Walk.lean`](../Heat/Walk.lean) | 100 | Stopping at the first physical layer with elapsed time below three. |
| [`Heat/Wall.lean`](../Heat/Wall.lean) | 103 | Exact bond weight of the rotor heights and its quantitative midpoint inequality. |
| [`Heat/Walls.lean`](../Heat/Walls.lean) | 68 | A countable exceptional family independent of temperature. Its complement is sufficient for every finite word, including negative times. |
| [`Heat/WarmEnvelope.lean`](../Heat/WarmEnvelope.lean) | 68 | Integrable domination by the exponential of all raw momenta on a fixed set of sites. |
| [`Heat/Wave.lean`](../Heat/Wave.lean) | 77 | Exact caloric plane waves for every height configuration. |
| [`Heat/WaveSource.lean`](../Heat/WaveSource.lean) | 73 | A complete pulse produces a difference of two adjacent phase factors. |
| [`Heat/WaveSystem.lean`](../Heat/WaveSystem.lean) | 105 | A two-layer equation in the phase of a complete pulse. |
| [`Heat/Weak.lean`](../Heat/Weak.lean) | 80 | Lévy convergence to the isotropic Gaussian, including the zero-time law. |
| [`Heat/WeakAngles.lean`](../Heat/WeakAngles.lean) | 58 | Weak convergence for the full periodic lift in the product topology. |
| [`Heat/WeakClosure.lean`](../Heat/WeakClosure.lean) | 56 | Passage to limits of pairings without assuming a common rate in volume. |
| [`Heat/WeakEqual.lean`](../Heat/WeakEqual.lean) | 49 | Equality of pairings in the volume limit. |
| [`Heat/Weave.lean`](../Heat/Weave.lean) | 88 | Independence of arbitrary disjoint local sections at fixed environmental data. |
| [`Heat/WeightMap.lean`](../Heat/WeightMap.lean) | 108 | Tilting commutes with measure-preserving changes of section. |
| [`Heat/WeightShift.lean`](../Heat/WeightShift.lean) | 38 | A translated normalized expectation tested on the unit interval. |
| [`Heat/Weighted.lean`](../Heat/Weighted.lean) | 36 | Weighted bounds for arbitrarily dependent kinematic currents. |
| [`Heat/WeightedRates.lean`](../Heat/WeightedRates.lean) | 53 | Gate identities pass to the rate equation by dominated convergence at fixed temperature. |
| [`Heat/WeightedRatio.lean`](../Heat/WeightedRatio.lean) | 41 | Normalize a positive integrable Gibbs weight without assuming it is bounded. |
| [`Heat/WeightedVariation.lean`](../Heat/WeightedVariation.lean) | 74 | Volume convergence of reweighted expectations uniformly over all unit Borel tests in the window. |
| [`Heat/WeightedWindow.lean`](../Heat/WeightedWindow.lean) | 61 | Integrate any bounded local test and the same physical density under one common integrable majorant. |
| [`Heat/Weights.lean`](../Heat/Weights.lean) | 197 | Signed moments of a dyadic row. The column basis is 1, D, Q with D = 2k + 1 - N and Q = 3D² - (N² - 1). This avoids a coordinate choice for an abstract Euclidean projection. |
| [`Heat/WholeBatch.lean`](../Heat/WholeBatch.lean) | 54 | Recover a countable simultaneous scatter by finite products and L¹ convergence. |
| [`Heat/WholeSpace.lean`](../Heat/WholeSpace.lean) | 67 | Differentiation under convolution for bounded continuous data. |
| [`Heat/WholeStretch.lean`](../Heat/WholeStretch.lean) | 57 | All thermodynamic compensators and the complete set of achievable responses. |
| [`Heat/Widths.lean`](../Heat/Widths.lean) | 121 | A countable supply of auxiliary chart cuts, disjoint from pulse boundaries. |
| [`Heat/Window.lean`](../Heat/Window.lean) | 137 | Reading arbitrary physical times and controlling the initial layers. |
| [`Heat/WindowBound.lean`](../Heat/WindowBound.lean) | 79 | Two-sided propagation of envelopes independent of all the angular data. |
| [`Heat/WindowLink.lean`](../Heat/WindowLink.lean) | 62 | The readings of a fixed window are exactly those of the selected sample as soon as it fits. |
| [`Heat/WindowMajorant.lean`](../Heat/WindowMajorant.lean) | 49 | Uniform estimates for all local Borel tests dominated by one integrable function of independent coordinates. |
| [`Heat/WindowSample.lean`](../Heat/WindowSample.lean) | 56 | A fixed set of random coordinates for all periodic observation windows. |
| [`Heat/WrappedVolume.lean`](../Heat/WrappedVolume.lean) | 65 | Every regular angle chart sees exactly ambient volume on its target. |
| [`Heat/Year.lean`](../Heat/Year.lean) | 68 | Exact period shift of backward tests and a gap before the first descendant. |
| [`Heat/ZeroFill.lean`](../Heat/ZeroFill.lean) | 111 | A deterministic estimate after setting arbitrary outside momenta to zero. |
