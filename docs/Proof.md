# Proof Architecture and Mathematical Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module index](Modules.md) ·
[Verification](Verification.md)

This guide summarizes the complete mathematical architecture behind the forty
public theorems in [`Solution.lean`](../Solution.lean) and the 614 supporting
modules under [`Heat/`](../Heat/). All notation matches
[`Challenge.lean`](../Challenge.lean) and
[`Heat/Specification.lean`](../Heat/Specification.lean).

## 1. Exact second-moment canonical scattering

On a pair of positive momenta $(x, y)$ and internal pair $(u, v) \in (0, 1)^2$,
each dyadic tier $r \in \mathbb{N}$ uses weight $w_r = 2^{-(r+1)}$ and cell
mesh $h = 2^{b - r - 12}$ for $x + y \in (2^b, 2^{b+1})$, dividing the pair
into $N$ cells along $x + y = \mathrm{const}$. On a row of length $N$,
[`Heat/Weights.lean`](../Heat/Weights.lean) defines orthogonal discrete
polynomials $D_k = 2k + 1 - N$ and $Q_k = 3 D_k^2 - (N^2 - 1)$ together with
the alternating vector $v_k = (-1)^k - (N \bmod 2)/N$ and its projection $z_k$
onto $\mathrm{span}(1, D, Q)$:

$$
z_k = \begin{cases}
  -\dfrac{3 D_k}{N^2 - 1} & (N \text{ even}), \\[1.0ex]
  \dfrac{5 Q_k}{2 N (N^2 - 4)} & (N \text{ odd}),
\end{cases}
\qquad
C_{jk} = \frac{z_j z_k - v_j z_k - z_j v_k}{N - (N \bmod 2)/N},
\qquad
\ell_{r, N, j, k} = \frac{w_r}{N} + (1 - 2 w_r) C_{jk}.
$$

Uniform bounds on $\lvert z_k \rvert \le 12/N$ and $N w_r \ge 2048$ yield
strict positivity $\frac{7}{8}\frac{w_r}{N} \le \ell_{r, N, j, k} \le \frac{9}{8}\frac{w_r}{N} < \frac{1}{2}$
([`Heat/Positive.lean`](../Heat/Positive.lean)). Across consecutive dyadic
grids of mesh $h$ and $2h$, [`Heat/Parity.lean`](../Heat/Parity.lean),
[`Heat/Grid.lean`](../Heat/Grid.lean), and
[`Heat/Moments.lean`](../Heat/Moments.lean) prove that for both first- and
second-moment grid averages $g(h)$,

$$
\sum_{k=0}^{N-1} \ell_{r, N, j, k}\,f(x_k)
  = w_r g(h) + (1 - 2 w_r)\bigl(g(h) - g(2h)\bigr).
$$

Summing tiers $0, \ldots, r$ telescopes identically to $(1 - w_r) g(h_r)$, and
sending $r \to \infty$ gives exact conditional moments
$\mathbb{E}[x'] = (x + y)/2$ and $\mathbb{E}[(x')^2] = (x + y)^2/3$ from a
single deterministic map, with no random resampling.

On each open scattering tile (`Gate.tile c`, proved pairwise disjoint in
[`Heat/Tile.lean`](../Heat/Tile.lean)), [`Heat/Baker.lean`](../Heat/Baker.lean)
shifts the momenta by $d = (j - k) h$ (preserving $x + y$) and applies the
area-preserving affine map
$(u, v) \mapsto ((u - a)/\ell,\; a' + \ell v)$. Because all shifts, dilation
factors, and endpoints are rational, the full-measure irrationality set
`clean` / `safe` is strictly invariant in both time directions
([`Heat/Walls.lean`](../Heat/Walls.lean)).
[`Heat/Canonical.lean`](../Heat/Canonical.lean),
[`Heat/Volume.lean`](../Heat/Volume.lean), and
[`Heat/Gibbs.lean`](../Heat/Gibbs.lean) establish $C^\infty$ symplecticity on
all regular open charts, exact Lebesgue volume preservation, and invariance of
the product exponential–uniform measure `Gate.joint T` for every $T > 0$
(`canonical_scattering`). [`Heat/Unfold.lean`](../Heat/Unfold.lean) and
[`Heat/GateMoments.lean`](../Heat/GateMoments.lean) derive the exact joint
output distribution over $u$ alone, keeping $v$ unconstrained in $(0, 1)$.

## 2. Global two-sided flow, Darboux manifold, and Liouville–Gibbs measures

For $d \in \{1, 2\}$, link $e = (i, j, k)$ ($0 \le j < d$, $k \in \{0, 1\}$)
fires at scheduled times $a_i + m + (2j + k)/(2d)$ ($m \in \mathbb{Z}$).
Under the nearest-neighbor height constraint
$\lvert a_{i+e_j} - a_i \rvert < 1/64$ (`Lattice.short`), any two links
sharing an $A$-port or $B$-port are separated in time by more than
`Clock.step = 1/8` ([`Heat/Lattice.lean`](../Heat/Lattice.lean),
[`Heat/Schedule.lean`](../Heat/Schedule.lean)). Thus every interval of length
$\le 1/8$ activates a vertex-disjoint matching, allowing arbitrary countable
lattices to evolve reversibly and independently of step subdivision
([`Heat/Parallel.lean`](../Heat/Parallel.lean),
[`Heat/LocalTime.lean`](../Heat/LocalTime.lean)). On the single full-measure
countable intersection `safe` ([`Heat/Safe.lean`](../Heat/Safe.lean),
[`Heat/Ensemble.lean`](../Heat/Ensemble.lean)), the flow is globally complete
in both time directions simultaneously for all short height fields and under
arbitrary density reweightings or local marginal absolute continuities
(`complete_sections`, `local_absolute_continuity`, `full_group`).

Across each collision center, a smooth compactly supported bump $g$ on
$[-\varepsilon, \varepsilon]$ ($\varepsilon = 1/32$, $\int g = 1$, cumulative
integral $G$) defines the physical port energies $e_{i,A}, e_{i,B} > 0$, cell
energy $e_i = e_{i,A} + e_{i,B}$ ($\sum_i e_i = H$ identically), bond current
$j_{i,j} = g(\sigma)\Delta$, and real canonical oscillator variables
$X_i = \sqrt{e_{i,B}/\pi}\cos(2\pi\varphi_i)$,
$P_i = -\sqrt{e_{i,B}/\pi}\sin(2\pi\varphi_i)$
([`Heat/LocalEnergy.lean`](../Heat/LocalEnergy.lean),
[`Heat/Mixture.lean`](../Heat/Mixture.lean),
[`Heat/Oscillator.lean`](../Heat/Oscillator.lean), `autonomous_flow`).

On finite periodic tori ($L_j \ge 3$),
[`Heat/Darboux.lean`](../Heat/Darboux.lean)–[`Heat/FullAtlas.lean`](../Heat/FullAtlas.lean)
construct a Hausdorff, second-countable smooth Darboux manifold (`Mechanics.State l`)
using incoming open charts of width $\varepsilon + \varepsilon/(n + 2)$ and
rational angle cuts. Transition maps are local shifts and reciprocal internal
dilations preserving $\Omega$ and $H$.
[`Heat/Poisson.lean`](../Heat/Poisson.lean)–[`Heat/Physical.lean`](../Heat/Physical.lean)
compute the exact Poisson brackets $\{X_i, P_j\} = \delta_{ij}$,
$\{X_i, X_j\} = \{P_i, P_j\} = 0$, and $\{e_{i+e_j}, e_i\} = j_{i,j}$
(`canonical_manifold`), and
[`Heat/HamiltonPath.lean`](../Heat/HamiltonPath.lean)–[`Heat/PathUniqueness.lean`](../Heat/PathUniqueness.lean)
prove by connectedness of $\mathbb{R}$ and Hausdorff separation that any two
solutions of Hamilton's equations agreeing at one real time coincide everywhere
(`unique_trajectory`).

[`Heat/Liouville.lean`](../Heat/Liouville.lean)–[`Heat/WrappedVolume.lean`](../Heat/WrappedVolume.lean)
integrate out the static edge rectangles of width $\exp(-W(a_{i+e_j} - a_i))$
to recover the angular Gibbs weight directly from ordinary Lebesgue volume on
`Mechanics.inside l`, identify the pushed reference volume on every incoming
chart with Lebesgue volume (`chart_volume`), normalize the local Gibbs density
$\exp(-\sum_i e_i(0)/P_i)$ for every $0 < m \le P_i \le U$, and prove exact
Liouville and constant-temperature equilibrium invariance of `motion t`
(`liouville_gibbs`, `gibbs_flow`).

## 3. Thermodynamic height limit and finite-window total variation

On periodic tori $\Lambda_L$ with all $L_j \to \infty$ independently
(`Lattice.volumes d`, [`Heat/Rectangles.lean`](../Heat/Rectangles.lean)), the
edge weight $w(r) = \exp(-W(r))$ extended by $0$ outside $(-1/64, 1/64)$ is
log-concave with quadratic curvature margin ([`Heat/Wall.lean`](../Heat/Wall.lean)).
[`Heat/Quantile.lean`](../Heat/Quantile.lean)–[`Heat/Midpoint.lean`](../Heat/Midpoint.lean)
prove the Prekopa–Leindler midpoint inequality for continuous compactly
supported densities, yielding bilateral exponential-moment bounds
([`Heat/Pressure.lean`](../Heat/Pressure.lean)). Replicating a periodic box $L$
into $K L$ along each axis and controlling seam mass losses via
$\sum_j 2 \log(5000(1 + L_j)) / L_j$
([`Heat/RimChain.lean`](../Heat/RimChain.lean)–[`Heat/WeakAngles.lean`](../Heat/WeakAngles.lean))
proves Cauchy convergence of spatial averages of all continuous cylinder
functions of relative heights without restricting aspect ratios.

To rule out boundary mass at $\lvert d_b \rvert = 1/64$ in the thermodynamic
limit, [`Heat/Stripe.lean`](../Heat/Stripe.lean)–[`Heat/NoWalls.lean`](../Heat/NoWalls.lean)
apply log-concavity to symmetric triangular test functions around $s$ to obtain
$A(s) A(t) \le A((s + t)/2)^2$ for point masses $A(s)$, forcing $A(s) = 0$ for
all $s \ne 0$ and recovering strict $\lvert d_b \rvert < 1/64$ almost surely on
every bond of $\mathbb{Z}^d$ (`infinite_gibbs`).

[`Heat/EdgeDefect.lean`](../Heat/EdgeDefect.lean)–[`Heat/CylinderVariation.lean`](../Heat/CylinderVariation.lean)
bound local height-shift defects uniformly using the vanishing boundary mass,
smooth by convolution with $\max(0, \delta - \lVert z \rVert_\infty)$, and
apply Scheffé-type dominated convergence to upgrade weak convergence to uniform
finite-window total-variation convergence across all sites
([`Heat/LocalMoments.lean`](../Heat/LocalMoments.lean),
[`Heat/BorelFields.lean`](../Heat/BorelFields.lean), `local_equilibrium`).
Combined with an integrable exterior-energy envelope for arbitrary finite-support
positive temperature changes $K \subset \mathbb{Z}^d$
([`Heat/PatchBudget.lean`](../Heat/PatchBudget.lean)–[`Heat/TiltedVariation.lean`](../Heat/TiltedVariation.lean)),
this establishes finite-window total-variation convergence of periodic local
Gibbs ensembles to the tilted infinite-volume Gibbs law (`infinite_preparation`).

## 4. First integrals and invariant fluctuations

Replacing one internal coordinate $v_e$ (in the future) or $u_e$ (in the past)
leaves all momenta and opposite-tape coordinates unchanged while contracting
the perturbed coordinate by $2^{-N_e}$ at every return
([`Heat/ContractV.lean`](../Heat/ContractV.lean),
[`Heat/Contraction.lean`](../Heat/Contraction.lean),
[`Heat/AllReturns.lean`](../Heat/AllReturns.lean)). This eliminates all
dependence of time-invariant observables on the internal tapes $(u_e, v_e)$.

On fixed periodic boxes and on $\mathbb{Z}^d$,
[`Heat/StayBranch.lean`](../Heat/StayBranch.lean)–[`Heat/FirstIntegrals.lean`](../Heat/FirstIntegrals.lean)
use positive-width identity branches to isolate single-edge invariance, apply
fixed-tier branch-reweighting probes to derive the bilateral Laplace identity
$s M(s, 0) - t M(0, t) = (s - t) M(s, t)$, and conclude by Stone–Weierstrass
approximation in $e^{-p}$ that all measurable first integrals are almost surely
$G(D, H)$ on periodic boxes (`finite_integrals`) and $G(D)$ on the infinite
equilibrium lattice (`infinite_preparation`).

In the per-volume $L^2$ fluctuation space (`Charges.LocalField T A`),
[`Heat/BranchScore.lean`](../Heat/BranchScore.lean)–[`Heat/LocalFields.lean`](../Heat/LocalFields.lean)
extend the same tape erasure, single-edge momentum swaps, and Laplace-proportion
identities to translated window sums, proving that centered products of two or
more ports vanish asymptotically and that every single-port term reduces to a
constant multiple of $H - 2VT$ (`fixed_subspace`). The full cell energy sum
equals $H$ identically with conditional mean $2VT$ and variance $2VT^2$
independent of the height field (`heat_capacity`).

## 5. Open-circuit projection, decoupling, and stretch spectrum

On each periodic box, the Cauchy–Schwarz inequality against the linear growth
of integrated-current variance proves `NoFixed` for both heat and stretch
currents ([`Heat/Projection.lean`](../Heat/Projection.lean),
[`Heat/Open.lean`](../Heat/Open.lean)). Uniform phase integration over
$\varphi_i$ makes every cross-correlation between heat current and stretch
velocities $\dot{X}_i$ vanish identically at all lags
([`Heat/Rotation.lean`](../Heat/Rotation.lean)), so zero compensation attains
the variational open-circuit minimum in every box (`open_constraints`) and
after the thermodynamic limit (`open_minimum`).

For arbitrary (possibly nonlocal) $L^2$-bounded time-invariant families $X$,
[`Heat/PowerTrial.lean`](../Heat/PowerTrial.lean)–[`Heat/VelocityWeight.lean`](../Heat/VelocityWeight.lean)
minimize $\mathbb{E}(Q_t - a X)^2 \ge 0$ in Laplace space to obtain
$\lvert s \widehat{c}(s) \rvert^2 \le 2 s \widehat{k}(s)\,\mathbb{E}[X^2]/V$,
forcing asymptotic orthogonality of both heat and finite-strength stretch
currents directly from the vanishing Drude weights (`no_invariant_current`,
`all_invariant_fields`).

By comparing finite-volume windows against a common infinite-lattice sample
([`Heat/Places.lean`](../Heat/Places.lean)–[`Heat/SpinTest.lean`](../Heat/SpinTest.lean))
and applying a quarter-turn phase identity on the oscillator displacements
([`Heat/QuarterTurn.lean`](../Heat/QuarterTurn.lean)–[`Heat/WholeStretch.lean`](../Heat/WholeStretch.lean)),
the single-site velocity autocorrelation converges to a common function $v(t)$
with $v(0) > 0$ and

$$
s^2 e^{-3s/4}\frac{T}{4\pi}
  \le \int_0^\infty e^{-s t} v(t)\,dt
  \le s\,\frac{T}{\pi}
  \qquad (s > 0).
$$

Consequently, pointwise lag convergence of compensated correlations is
equivalent to $V^{-1}\sum_i c_i^2 \to B \ge 0$, the exact cost set at every
$s > 0$ is $[\kappa_h^{\mathrm{open}}(s), \infty)$, and every $B > 0$ incurs a
strictly positive penalty at $s > 0$ that vanishes as $s \downarrow 0$
(`stretch_spectrum`).

## 6. Finite-time corrector, ordinary Green–Kubo, and real-frequency limits

Writing the scattering innovation $\xi = x' - (x + y)/2$ ($\mathbb{E}[\xi^2] = T^2/2$,
orthogonal to past history by [`Heat/History.lean`](../Heat/History.lean)),
[`Heat/Layer.lean`](../Heat/Layer.lean)–[`Heat/Slope.lean`](../Heat/Slope.lean)
define a sitewise corrector $\Psi$ weighting $p_{i,A} - T$ by $+h_\alpha/2$ and
$p_{i,B} - T$ by $-h_\alpha/2$ between consecutive intracell and intercell
encounters. On every regular trajectory, the discrete step current plus
$\Psi(u) - \Psi(t)$ equals the martingale sum
$M_h(t, u) = \sum_C h_\alpha \xi - \sum_Z h_\alpha \xi$, yielding

$$
\bigl\lvert \langle M_h(t)^2 \rangle_T - t A \bigr\rvert \le A,
\qquad
\bigl\langle \bigl(Q_h(t) - M_h(t)\bigr)^2 \bigr\rangle_T \le 16 A,
\qquad
A = V T^2 \lVert h \rVert^2.
$$

Substituting this into the Laplace–Einstein identity
$\int_0^\infty e^{-s t} K(t)\,dt = \frac{s^2}{2}\int_0^\infty e^{-s\ell} \mathbb{E}[Q(\ell)^2]\,d\ell$
with optimization parameter $\eta = \sqrt{s}$ gives the volume-uniform bound
$\lvert \widehat{C}_h^L(s) - \lVert h \rVert^2/2 \rvert \le \frac{35}{2}\sqrt{s}\,\lVert h \rVert^2$
for all $0 < s \le 1$ ([`Heat/Conductivity.lean`](../Heat/Conductivity.lean)).

A finite backward conditional-expectation recursion along physical encounter
layers ([`Heat/Forecast.lean`](../Heat/Forecast.lean)–[`Heat/BulkDC.lean`](../Heat/BulkDC.lean))
expresses ordered mixed correlations $C_{x,h}^L(t)$ as spatial averages of
continuous functions of relative heights, giving unique thermodynamic limits
at every lag (`open_fourier`). Differentiating the backward recursion and
controlling spatial differences via the discrete parabolic barrier
$B_c(m) = 2 A (R^2 - c + m(2R - m))/R^2$
([`Heat/LagPrimitive.lean`](../Heat/LagPrimitive.lean)–[`Heat/Ordinary.lean`](../Heat/Ordinary.lean))
yields $\lvert \int_0^M C_{x,h}(t)\,dt - \frac{1}{2} x \cdot h \rvert \le (\sum_j \lvert x_j \rvert)\max_j \lvert h_j \rvert / (2R)$
for all $M \ge 4 R^2 + 2$, proving ordinary non-Abel Green–Kubo convergence
(`green_kubo`). Coupling the same second-difference smoothing to the
oscillatory two-layer system $F_{\theta+\beta} - F_{\theta-\beta} = 2\sin(\beta) F_{\theta+\pi/2}$
($\beta = 2\omega/d$, $64 \le \omega R^2 \le 256$) proves uniform convergence of
$\int_0^M \cos(\theta + \omega t) C_{x,h}(t)\,dt$ on $\omega \in [0, 1/2]$ and
the ordered real-frequency DC limit
([`Heat/WaveSystem.lean`](../Heat/WaveSystem.lean)–[`Heat/RealAxis.lean`](../Heat/RealAxis.lean),
`real_frequency`).

## 7. Adjoint heat kernel and diffusive scaling

After finishing collisions open at $t = 0$, each full cycle of intracell and
intercell scatterings applies the 1D kernel $(1, 2, 1)/4$ along each coordinate
axis, with Fourier multiplier $\cos^2(k_j/2) = 1 - k_j^2/4 + O(k_j^4)$.
[`Heat/Tree.lean`](../Heat/Tree.lean)–[`Heat/Uniform.lean`](../Heat/Uniform.lean)
organize the backward averaging into a stopping-time binary tree with exact
harmonic displacement polynomial $\lvert y - x \rvert^2 + l/2$, control the
axis count fluctuations $\lvert N_j - n \rvert \le \lvert a_Y - a_x \rvert + 5$,
and apply Lévy's continuity theorem to prove weak convergence to the Gaussian
kernel with diffusivity $1/4$ (including $\tau = 0$).

For the connected equilibrium energy–energy correlation at the origin (without
assuming translation invariance at fixed heights),
[`Heat/Mate.lean`](../Heat/Mate.lean)–[`Heat/Adjoint.lean`](../Heat/Adjoint.lean)
establish an exact adjoint time-reversal identity mapping the forward impulse
onto the backward averaging operator for the reversed height field
$a'_i = -a_i - 1/d$ (using $d \in \{1, 2\}$), proving convergence of the full
structure factor to $2\exp(-\lVert k \rVert^2 \tau/4)$ (`structure_factor`),
while backward finite-layer continuity establishes separate inner thermodynamic
limits at every fixed $R$ and $t \ge 0$
([`Heat/Marks.lean`](../Heat/Marks.lean)–[`Heat/FixedHeat.lean`](../Heat/FixedHeat.lean),
`iterated_heat_kernel`).

## 8. Local Gibbs diffusion, physical Fourier currents, and inner limits

Under the exact local Gibbs weight $w = \exp[-\sum_i (T_i^{-1} - U^{-1}) e_i(0)]$
($0 < m \le T_0 \le U < \infty$, Lipschitz constant $K \ge 0$),
[`Heat/InitialGibbs.lean`](../Heat/InitialGibbs.lean)–[`Heat/Observables.lean`](../Heat/Observables.lean)
pull the integration variables back to the section at $t = -\varepsilon$, bound
the initial block expectations and sparse covariance matrices (at most two
nonzero entries per row), and propagate variance bounds linearly across
diffusive time $R^2 \tau$ ([`Heat/Propagation.lean`](../Heat/Propagation.lean),
[`Heat/CurrentVar.lean`](../Heat/CurrentVar.lean)).

[`Heat/KernelJet.lean`](../Heat/KernelJet.lean)–[`Heat/GlobalHeat.lean`](../Heat/GlobalHeat.lean)
prove $\partial_\tau \Theta = \frac{1}{4}\Delta\Theta$ for arbitrary bounded
continuous initial temperatures (`heat_equation`). Delayed coupled random walks
convert macroscopic secants of the time-integrated temperature into single-bond
differences with $O(\delta)$ error
([`Heat/Differences.lean`](../Heat/Differences.lean)–[`Heat/Fick.lean`](../Heat/Fick.lean)),
yielding mean-square convergence for empirical energy density (`diffusion`),
distributed currents (`distributed_current`), a single 1D bond via integrated
energy conservation over $N = \lceil R \rceil$ neighbors
([`Heat/Line.lean`](../Heat/Line.lean)–[`Heat/FourierOne.lean`](../Heat/FourierOne.lean),
`bond_current`), and arbitrary oriented 2D segments via exact injective
transverse crossing enumeration
([`Heat/Segment.lean`](../Heat/Segment.lean)–[`Heat/FourierTwo.lean`](../Heat/FourierTwo.lean),
`crossings`, `segment_current`), together with box- and profile-uniform
vanishing of stretch displacement fluxes
([`Heat/Envelope.lean`](../Heat/Envelope.lean)–[`Heat/FreeCut.lean`](../Heat/FreeCut.lean),
`uniform_stretch`).

Finally, when $T_0 - b$ has compact support ($b \in [m, U]$), zeroing momenta
outside a finite dependency neighborhood $D$ proves $h \le 0$ for the local
logarithmic weight and cancels the exterior factor identically across
independent samples, establishing separate inner thermodynamic limits of the
mean-square error at every fixed $R > 0$
([`Heat/LocalWeight.lean`](../Heat/LocalWeight.lean)–[`Heat/Realizations.lean`](../Heat/Realizations.lean),
`iterated_tests`, `iterated_bond`, `iterated_segment`). For arbitrary uncut
profiles $T_0$, [`Heat/Cutoff.lean`](../Heat/Cutoff.lean)–[`Heat/CutoffLimits.lean`](../Heat/CutoffLimits.lean)
construct smooth multipliers $f_R \in C^\infty(\mathbb{R}^d, [0, 1])$ equal to
$1$ on $\lVert x \rVert \le R^2$ and $0$ on $\lVert x \rVert \ge R^2 + 1$
(`smooth_cutoff`), matching the finite observation cone plus a one-lattice
buffer layer so the ordered limits recover the exact uncut density and Fourier
currents (`cutoff_tests`, `cutoff_bond`, `cutoff_segment`).
