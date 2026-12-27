# Normal Fourier Conduction in One- and Two-Dimensional Autonomous Canonical Lattices

Consider an autonomous, deterministic, nearest-neighbor classical canonical
lattice dynamical system in spatial dimensions $d \in \{1, 2\}$ on periodic
rectangular tori $\Lambda_L = \prod_{j=1}^{d} (\mathbb{Z} / L_j \mathbb{Z})$
with arbitrary side lengths $L_j \ge 3$ (and on the infinite lattice
$\mathbb{Z}^d$), with lattice spacing, per-axis scattering period, and
Boltzmann's constant $k_B$ all set to $1$. There is no stochastic noise,
external heat bath, quenched disorder, time-dependent driving, or
volume-dependent rescaling of interactions.

Each cell $i$ carries two strictly positive conjugate port momenta
$p_{i,A}, p_{i,B} > 0$ (both participating in energy exchange), a clock phase
$\theta_i = -a_i \bmod 2$ lifted to a real height field $a_i$ satisfying the
strict nearest-neighbor bound $\lvert a_{i+e_j} - a_i \rvert < 1/64$, a real
oscillator phase $\varphi_i \bmod 1$, $2d$ reusable internal canonical pairs
$(u_e, v_e) \in (0, 1)^2$ attached to the intracell and nearest-neighbor
interaction links, and static canonical edge pairs on open rectangles of area
$\exp[-W(a_{i+e_j} - a_i)]$, where

$$
W(r) = \frac{r^2}{(1/64)^2 - r^2},
\qquad \lvert r \rvert < \frac{1}{64}.
$$

Integrating out the static edge pairs produces the nearest-neighbor height
Gibbs density $\propto \exp[-\sum_{i, j} W(a_{i+e_j} - a_i)]$. The total
Hamiltonian is

$$
H = \sum_i (p_{i,A} + p_{i,B}),
$$

with Darboux symplectic two-form

$$
\Omega = \sum_i \bigl(-da_i \wedge dp_{i,A} + d\varphi_i \wedge dp_{i,B}\bigr) + \sum_e du_e \wedge dv_e + \sum_b dl_b \wedge dr_b.
$$

At scheduled encounter times $t = a_i + m + (2j + k)/(2d)$ ($m \in \mathbb{Z}$,
$0 \le j < d$, $k \in \{0, 1\}$), port $A_i$ scatters with $B_i$ ($k = 0$) or
$B_{i+e_j}$ ($k = 1$) via a reversible, energy-conserving, locally symplectic
chart transition (`Gate.scatter`) built from dyadic partitions of the pair
momenta and telescoping row weights whose conditional first and second moments
match $(x + y)/2$ and $(x + y)^2/3$ identically without random resampling.
A smooth compactly supported pulse $g$ on $[-\varepsilon, \varepsilon]$
($\varepsilon = 1/32$, $\int g = 1$, cumulative integral $G$) interpolates the
cell components $e_{i,A}, e_{i,B} > 0$, total cell energy
$e_i = e_{i,A} + e_{i,B}$ ($\sum_i e_i = H$ identically), bond heat currents
$j_{i,j} = \{e_{i+e_j}, e_i\}$, and real canonical oscillator coordinates
$X_i = \sqrt{e_{i,B}/\pi}\cos(2\pi\varphi_i)$,
$P_i = -\sqrt{e_{i,B}/\pi}\sin(2\pi\varphi_i)$ satisfying
$\pi(X_i^2 + P_i^2) = e_{i,B}$ and $\{X_i, P_j\} = \delta_{ij}$.

On the regular Darboux phase manifold (excluding the singular partition walls,
where no dynamics is claimed), this standalone Lean 4.36.0 / Mathlib v4.36.0
formalization proves five unified pillars across forty comparison targets,
taking the thermodynamic limit $L_j \to \infty$ (independently along all axes,
with no aspect-ratio restriction) first:

**1. Regular canonical manifold, global almost-sure completeness, and exact Liouville–Gibbs measures.**
For every periodic torus ($L_j \ge 3$) and $d \in \{1, 2\}$, we construct a
Hausdorff, second-countable smooth Darboux atlas whose transition maps preserve
$\Omega$ and $H$, establish uniqueness of Hamilton paths from any single time,
identify pushed chart volume with Lebesgue measure, and prove that the
Liouville-normalized constant- and spatially varying local Gibbs measures carry
a single full-measure set of trajectories regular and complete for all real
times $t \in \mathbb{R}$ (`canonical_scattering`, `complete_sections`,
`autonomous_flow`, `gibbs_flow`, `full_group`, `local_absolute_continuity`,
`canonical_manifold`, `unique_trajectory`, `chart_volume`, `liouville_gibbs`,
`infinite_gibbs`, `infinite_preparation`).

**2. Classification of first integrals and invariant fluctuations.**
On any periodic box at fixed temperature $T > 0$, every measurable first
integral of the equilibrium flow is almost surely a measurable function $G(D, H)$
of the static environmental coordinates $D$ (relative heights, relative
oscillator phases, and static edge coordinates) and total energy $H$
(`finite_integrals`); on the infinite lattice it is almost surely $G(D)$
(`infinite_preparation`). In the per-volume $L^2$ completion of local
fluctuations (which includes all bounded and $L^2$-convergent Borel window
readings via finite-window total-variation convergence, `local_equilibrium`),
a field is time-invariant if and only if it equals $c(H - 2VT)$ plus a static
environmental limit for a unique $c \in \mathbb{R}$ (`fixed_subspace`). The
heat capacity per cell is identically $2$ with zero static heat capacity
(`heat_capacity`).

**3. Exact open-circuit thermal conductivity and vanishing Drude weight.**
At every fixed $T > 0$, we establish vanishing open thermal Drude weight
$`D_{\mathrm{th}}^{\mathrm{open}} = 0`$ and exact open-circuit thermal
conductivity tensor $`\boldsymbol{\kappa}_{\mathrm{th}}^{\mathrm{open}} = I_d / 2`$.
Both the heat current $J_h$ and every stretch current $`\sum_i c_i \dot{X}_i`$
(with bounded mean-square strength $`V^{-1}\sum_i c_i^2 \le B`$) are
asymptotically orthogonal to all invariant fluctuations, including arbitrary
nonlocal $L^2$-bounded invariant families (`open_constraints`,
`no_invariant_current`, `all_invariant_fields`). Because heat and stretch
currents decouple at every lag, zero compensation attains the unique
variational open-circuit minimum in both orders of limits (`open_minimum`),
while any compensation with limiting mean-square strength $B > 0$ adds a
strictly positive excess $`B\,\widehat{v}(s)/T^2`$ at every $s > 0$ whose
$s \downarrow 0$ limit vanishes (`stretch_spectrum`). Sending all side lengths
$L_j \to \infty$ first at any fixed $T > 0$, the normalized ordered
current–current correlation $`C_{x,h}(t)`$ exists for every $t \in \mathbb{R}$
and satisfies

$$
\left\lvert \int_0^\infty e^{-s t} C_{h,h}(t)\,dt - \frac{\lVert h \rVert^2}{2} \right\rvert
  \le \frac{35}{2}\sqrt{s}\,\lVert h \rVert^2
  \qquad (0 < s \le 1),
$$

yielding $`D_{\mathrm{th}}^{\mathrm{open}} = 0`$ and
$`\boldsymbol{\kappa}_{\mathrm{th}}^{\mathrm{open}} = I_d / 2`$ (`open_fourier`),
the ordinary non-Abel Green–Kubo limit
$`\lim_{M \to \infty} \int_0^M C_{x,h}(t)\,dt = \frac{1}{2} x \cdot h`$
(`green_kubo`), and the real-frequency boundary limit
$`\lim_{\omega \downarrow 0} \lim_{s \downarrow 0} \lim_{L \to \infty} \int_0^\infty e^{-s t}\cos(\eta + \omega t) C_{x,h}^L(t)\,dt = \frac{1}{2}\cos(\eta)\,x \cdot h`$
with uniform convergence of partial integrals on $\omega \in [0, 1/2]$
(`real_frequency`).

**4. Volume-first equilibrium full-energy heat kernel.**
At every fixed $T > 0$, $\tau \ge 0$, and $k \in \mathbb{R}^d$ (including equal
time $\tau = 0$), the connected equilibrium energy–energy correlation admits
its inner thermodynamic limit at every fixed macroscopic scale $R > 0$ and
converges diffusively with diffusivity $1/4$ and full amplitude $2$:

$$
\lim_{R \to \infty} \lim_{L \to \infty}
  \frac{1}{T^2} \sum_{i \in \Lambda_L} e^{-\mathrm{i}\langle \widehat{i}/R, k \rangle}
  \mathrm{Cov}_T\bigl(e_0(0), e_i(R^2 \tau)\bigr)
  = 2 \exp\!\left(-\frac{\lVert k \rVert^2 \tau}{4}\right)
$$

(`structure_factor`, `iterated_heat_kernel`).

**5. Full-energy heat diffusion and macroscopic Fourier law under local Gibbs laws.**
For any bounded continuous initial temperature profile $T_0$,
$`\Theta(x, \tau) = \mathbb{E}[T_0(x + \sqrt{\tau/2}\,Z)]`$
(with $`Z \sim \mathcal{N}(0, I_d)`$)
solves the classical heat equation $\partial_\tau \Theta = \frac{1}{4}\Delta\Theta$
for $\tau > 0$, stays within the bounds of $T_0$, and is jointly continuous up
to $\tau = 0$ (`heat_equation`). Under the exact local Gibbs initial ensemble
with $0 < m \le T_0 \le U < \infty$ and Lipschitz bound $K \ge 0$, with
$V_\tau(x) = \int_0^\tau \Theta(x, s)\,ds$ and integrated bond currents
$Q_b(t) = \int_0^t j_b(u)\,du$, we prove volume-first mean-square convergence:

| Physical observable | Macroscopic limit | Lean targets |
| --- | --- | --- |
| Empirical full energy density (jointly at finitely many $\tau_i \ge 0$) | $R^{-d}\sum_i \psi(\widehat{i}/R) e_i(R^2 \tau) \to 2 \int \psi(x)\Theta(x, \tau)\,dx$ | [`diffusion`](Solution.lean#L110), [`iterated_tests`](Solution.lean#L291), [`cutoff_tests`](Solution.lean#L368) |
| Distributed heat current component $j$ | $R^{-d-1}\sum_i \psi(\widehat{i}/R) Q_{i,j}(R^2 \tau) \to -\frac{1}{2}\int \psi(x)\partial_j V_\tau(x)\,dx$ | [`distributed_current`](Solution.lean#L145), [`iterated_tests`](Solution.lean#L291), [`cutoff_tests`](Solution.lean#L368) |
| Single-bond integrated heat flux in 1D ($p(R)/R \to v$) | $R^{-1} Q_{p(R)}(R^2 \tau) \to -\frac{1}{2}\partial_x V_\tau(v)$ | [`bond_current`](Solution.lean#L157), [`iterated_bond`](Solution.lean#L304), [`cutoff_bond`](Solution.lean#L381) |
| Oriented finite-segment heat flux in 2D (unit normal $\nu$) | $R^{-2}\sum_b \sigma_b Q_b(R^2 \tau) \to -\frac{1}{2}\int_\Gamma \nu \cdot \nabla V_\tau\,d\ell$ | [`crossings`](Solution.lean#L167), [`segment_current`](Solution.lean#L174), [`iterated_segment`](Solution.lean#L313), [`cutoff_segment`](Solution.lean#L390) |
| Stretch displacement flux (uniformly over signed probes $\sum \lvert c_i \rvert \le C/R$) | $\to 0$ | [`distributed_current`](Solution.lean#L145), [`bond_current`](Solution.lean#L157), [`segment_current`](Solution.lean#L174), [`uniform_stretch`](Solution.lean#L398) |

For general uncut profiles $T_0$, the mean-square errors obey the nested
volume-first quantification (`∀ ε > 0, ∀ᶠ R, ∀ᶠ l`). For compact perturbations
of a constant $b \in [m, U]$ (`iterated_tests`, `iterated_bond`,
`iterated_segment`) and for smooth width-1 cutoff regularizations $A_R$
matching $T_0$ on $\lVert x \rVert \le R^2$ and equal to $b$ on
$\lVert x \rVert \ge R^2 + 1$ (`smooth_cutoff`, `cutoff_tests`, `cutoff_bond`,
`cutoff_segment`), the inner thermodynamic limit of the mean-square error
exists separately at every fixed $R > 0$ and then vanishes as $R \to \infty$
while recovering the uncut limiting density and Fourier flux.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module index](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) lists all forty comparison targets in the
`PureHeat.Main` namespace. [Challenge.lean](Challenge.lean) (999 physical
lines, 68,561 bytes) imports only `Mathlib` and places a single intentional
`:= by sorry` slot at each of the forty targets. [Solution.lean](Solution.lean)
proves all forty targets from the 614 modules under [`Heat/`](Heat/) without
importing `Challenge.lean`, contains zero `sorry` placeholders, and depends
solely on Lean's three standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`).

### Canonical scattering, regular manifold, and Liouville–Gibbs flow

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`canonical_scattering`](Challenge.lean#L735) | Reversibility (`backward ∘ scatter = id`), energy conservation, Gibbs product invariance for all $T > 0$, and $C^\infty$ symplecticity of `Gate.lift` on all regular charts. | [Solution](Solution.lean#L35) |
| [`complete_sections`](Challenge.lean#L741) | One full-measure set (`safe`) on any countable lattice ($d = 1, 2$) yielding global two-sided `Complete` trajectories simultaneously for all short height fields and all real times, stable under arbitrary density reweighting. | [Solution](Solution.lean#L46) |
| [`local_absolute_continuity`](Challenge.lean#L844) | Generalizes `complete_sections` to any probability law whose two-port momentum marginals and single-edge internal-pair marginals are quasi-measure-preserving relative to the reference laws. | [Solution](Solution.lean#L234) |
| [`autonomous_flow`](Challenge.lean#L746) | Measure preservation of the section flow at fixed short heights, strict positivity of physical components $e_{i,A}, e_{i,B} > 0$, exact continuity equation $`\dot{e}_i = \sum_j (j_{i-e_j, j} - j_{i, j})`$, and exact oscillator velocity $\dot{X}_i$. | [Solution](Solution.lean#L53) |
| [`canonical_manifold`](Challenge.lean#L897) | Constructs the Hausdorff, second-countable smooth Darboux atlas on `Mechanics.State l`, symplectic transitions, `Physical` canonical brackets ($\{X_i, P_j\} = \delta_{ij}$, $\{e_{i+e_j}, e_i\} = j_{i,j}$), and almost-sure global solutions of Hamilton's equations. | [Solution](Solution.lean#L321) |
| [`unique_trajectory`](Challenge.lean#L949) | For every regular safe initial frame, establishes existence of a global `HamiltonPath` matching `motion` and `Observed`, and proves uniqueness among all `HamiltonPath` solutions sharing the state at any single real time. | [Solution](Solution.lean#L406) |
| [`chart_volume`](Challenge.lean#L955) | Proves that pushing the reference Liouville measure forward to every incoming chart domain `Mechanics.model α` equals ordinary Lebesgue volume restricted to that chart. | [Solution](Solution.lean#L419) |
| [`liouville_gibbs`](Challenge.lean#L899) | Normalizes the Liouville-weighted local Gibbs density $\exp(-\sum_i e_i(0)/P_i)$, proves measure-preserving extraction to `gibbs × stream` and equilibrium correspondence, proves Liouville and equilibrium invariance of `motion t`, and proves almost-sure global regularity and energy conservation. | [Solution](Solution.lean#L325) |
| [`gibbs_flow`](Challenge.lean#L754) | Proves probability normalization of the angular height measure `angles l` and spatially varying `localGibbs l U T R`, and almost-sure completeness of the flow under `localGibbs`. | [Solution](Solution.lean#L70) |
| [`full_group`](Challenge.lean#L852) | Under arbitrary non-negative reweighting of `Charges.equilibrium T l`, proves the full real-time group composition law and regularity on one full-measure set. | [Solution](Solution.lean#L245) |

### Thermodynamic height measures, first integrals, and invariant fluctuations

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`infinite_gibbs`](Challenge.lean#L914) | Constructs the infinite-lattice thermodynamic limit $\rho$ of centered periodic height fields, proves $\rho$-almost sure strict short-difference constraint $\lvert a_{i+e_j} - a_i \rvert < 1/64$ on every bond, and establishes almost-sure completeness simultaneously across all shifted common phases. | [Solution](Solution.lean#L350) |
| [`infinite_preparation`](Challenge.lean#L977) | Constructs the stationary infinite-volume equilibrium flow, classifies all measurable first integrals (even with an arbitrary independent auxiliary space $Y$) as functions of $Y$ and relative heights, and proves finite-window total-variation convergence of periodic local Gibbs laws for arbitrary finite-support positive temperature perturbations. | [Solution](Solution.lean#L455) |
| [`finite_integrals`](Challenge.lean#L994) | Classifies all measurable first integrals of the periodic equilibrium flow `Charges.advance t` as measurable functions of static environmental data and total Hamiltonian $H$. | [Solution](Solution.lean#L488) |
| [`local_equilibrium`](Challenge.lean#L966) | Proves uniform finite-window total-variation convergence of `Charges.view J i` across all sites $i$ as all side lengths diverge, and proves that bounded or $L^2$-convergent Borel window readings lie in the local fluctuation closure `Charges.LocalField`. | [Solution](Solution.lean#L435) |
| [`heat_capacity`](Challenge.lean#L759) | Proves $\sum_i e_i(t) = H$ pointwise for all $t \in \mathbb{R}$, and for every height probability law $\nu$, mean total energy $2 V T$ and variance $2 V T^2$ (specific heat $2$ per cell, zero static contribution). | [Solution](Solution.lean#L77) |
| [`fixed_subspace`](Challenge.lean#L836) | Proves that in the per-volume $L^2$ local fluctuation completion `Charges.LocalField T A`, a field is time-invariant (`Charges.Fixed`) if and only if $X - c(H - 2VT)$ lies in the static environmental closure for a unique $c \in \mathbb{R}$, with normalized pairing tending to $2 T^2 c$. | [Solution](Solution.lean#L215) |

### Open-circuit projections, stretch cost, and Green–Kubo transport

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`open_constraints`](Challenge.lean#L766) | At fixed short heights on any periodic box, proves `NoFixed` for both heat and stretch currents, decoupling (`Separate`) at all lags, and equality `openK = green` (zero compensation attains the infimum). | [Solution](Solution.lean#L89) |
| [`no_invariant_current`](Challenge.lean#L857) | Proves asymptotic per-volume orthogonality (`Invisible`) of both the heat current and every finite-strength stretch current to every invariant local field. | [Solution](Solution.lean#L254) |
| [`all_invariant_fields`](Challenge.lean#L961) | Extends asymptotic orthogonality of both heat and finite-strength stretch currents to arbitrary (possibly nonlocal) $L^2$-bounded time-invariant families. | [Solution](Solution.lean#L427) |
| [`open_minimum`](Challenge.lean#L862) | Identifies the equilibrium current correlations with `Reply.entry`, proves exact decoupling from stretch currents, shows zero compensation achieves the unique volume-first open minimum (`IsLeast`), equates both orders of infimum and volume limit, and establishes `DC` ($\kappa = I_d/2$, $D = 0$). | [Solution](Solution.lean#L262) |
| [`stretch_spectrum`](Challenge.lean#L870) | Proves that pointwise lag convergence of compensated correlations is equivalent to convergence of $V^{-1}\sum_i c_i^2 \to B \ge 0$, determines the exact cost set $[\kappa_h^{\mathrm{open}}(s), \infty)$ at every $s > 0$ with strictly positive stretch penalty $\widehat{v}(s) > 0$, and proves $\widehat{v}(s) \to 0$ as $s \downarrow 0$. | [Solution](Solution.lean#L278) |
| [`open_fourier`](Challenge.lean#L773) | Proves unique thermodynamic limits of the normalized autocorrelation $C(t)$ and open response at every $s > 0$, the explicit rate $\lvert \widehat{C}_h(s) - \lVert h \rVert^2/2 \rvert \le (35/2)\sqrt{s}\,\lVert h \rVert^2$ ($0 < s \le 1$), and `DC` ($\kappa = I_d/2$, $D = 0$). | [Solution](Solution.lean#L100) |
| [`green_kubo`](Challenge.lean#L819) | Proves unique thermodynamic limits for arbitrary ordered direction pairs $(x, h)$ at every lag and convergence of the ordinary improper integral $\int_0^M C_{x,h}(t)\,dt \to \frac{1}{2} x \cdot h$ with no Abel regulator. | [Solution](Solution.lean#L183) |
| [`real_frequency`](Challenge.lean#L823) | Proves the ordered real-frequency limits ($L \to \infty$, then $s \downarrow 0$ on $\omega \in [0, 1/2]$, then $\omega \downarrow 0$) with uniform convergence of partial oscillatory integrals on $[0, 1/2]$ and DC limit $\frac{1}{2}\cos(\theta)\,x \cdot h$. | [Solution](Solution.lean#L190) |

### Full-energy heat kernel, diffusion, and physical Fourier currents

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`structure_factor`](Challenge.lean#L793) | Volume-first convergence of the connected equilibrium full-energy structure factor at scale $R$ and time $R^2 \tau$ ($\tau \ge 0$) to $2\exp(-\lVert k \rVert^2 \tau/4)$ for all $k \in \mathbb{R}^d$. | [Solution](Solution.lean#L137) |
| [`iterated_heat_kernel`](Challenge.lean#L831) | Proves separate existence of the inner thermodynamic limit `bulkHeat T R t k` at every fixed $R$ and $t \ge 0$ (including $t = 0$), followed by convergence to $2\exp(-\lVert k \rVert^2 \tau/4)$ as $R \to \infty$. | [Solution](Solution.lean#L205) |
| [`heat_equation`](Challenge.lean#L786) | Proves initial value $\Theta(x, 0) = T(x)$, joint continuity on $\mathbb{R}^d \times \mathbb{R}$, preservation of range $[a, b]$, existence of first and second spatial partial derivatives for $\tau > 0$, and $\partial_\tau \Theta = \frac{1}{4}\Delta\Theta$. | [Solution](Solution.lean#L121) |
| [`diffusion`](Challenge.lean#L779) | Joint mean-square convergence of empirical full energy densities under `localGibbs` for any finite family of nonnegative macroscopic times $\tau_i$ and continuous compactly supported tests $\psi_i$, with no cutoff on $T$. | [Solution](Solution.lean#L110) |
| [`distributed_current`](Challenge.lean#L797) | Mean-square convergence of spatially tested integrated heat currents to $-\frac{1}{2}\int \psi\,\partial_j V_\tau$ together with vanishing of the corresponding stretch displacement flux. | [Solution](Solution.lean#L145) |
| [`bond_current`](Challenge.lean#L804) | In 1D, mean-square convergence of the integrated heat flux across a single bond $p(R)/R \to v$ to $-\frac{1}{2}\partial_x V_\tau(v)$, with vanishing single-site stretch flux uniformly over all boxes. | [Solution](Solution.lean#L157) |
| [`crossings`](Challenge.lean#L811) | Proves injectivity of the transverse enumeration `Cut.edgeStart` and exact equivalence with the geometric crossing condition `Cut.crosses` for every oriented 2D segment. | [Solution](Solution.lean#L167) |
| [`segment_current`](Challenge.lean#L814) | In 2D, mean-square convergence of the signed integrated heat flux across any oriented finite open segment $\Gamma$ to $-\frac{1}{2}\int_\Gamma \nu \cdot \nabla V_\tau\,d\ell$, with vanishing stretch flux uniformly over all boxes. | [Solution](Solution.lean#L174) |
| [`uniform_stretch`](Challenge.lean#L943) | Proves vanishing of arbitrary finite signed stretch-displacement sums with $\sum_i \lvert c_i \rvert \le C/R$ uniformly over all temperature profiles in $[m, U]$, all periodic tori, and all site assignments. | [Solution](Solution.lean#L398) |

### Separate inner thermodynamic limits (compact perturbations and smooth cutoffs)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`iterated_tests`](Challenge.lean#L879) | For any compact perturbation $T - b$ ($b \in [m, U]$), proves existence of the inner volume limit of the mean-square error at every $R > 0$ and its vanishing as $R \to \infty$, for both empirical energy density and distributed heat currents. | [Solution](Solution.lean#L291) |
| [`iterated_bond`](Challenge.lean#L886) | Separate inner volume limit followed by $R \to \infty$ vanishing of the mean-square error for a single 1D bond under a compact temperature perturbation. | [Solution](Solution.lean#L304) |
| [`iterated_segment`](Challenge.lean#L892) | Separate inner volume limit followed by $R \to \infty$ vanishing of the mean-square error across an arbitrary oriented 2D segment under a compact temperature perturbation. | [Solution](Solution.lean#L313) |
| [`smooth_cutoff`](Challenge.lean#L922) | Constructs a smooth cutoff regularization $A_R(x) = b + f_R(x)(T(x) - b)$ with $f_R \in C^\infty(\mathbb{R}^d, [0, 1])$, $f_R = 1$ on $\lVert x \rVert \le R^2$, and $f_R = 0$ on $\lVert x \rVert \ge R^2 + 1$. | [Solution](Solution.lean#L363) |
| [`cutoff_tests`](Challenge.lean#L925) | For every smooth cutoff regularization $A_R$ of a general bounded positive Lipschitz profile $T$, proves separate inner volume limits at every $R > 0$ followed by $R \to \infty$ convergence to the uncut heat density and distributed current. | [Solution](Solution.lean#L368) |
| [`cutoff_bond`](Challenge.lean#L932) | Same ordered limits ($L \to \infty$ at fixed $R$, then $R \to \infty$) for a single 1D bond, recovering the uncut limiting flux $-\frac{1}{2}\partial_x V_\tau(v)$. | [Solution](Solution.lean#L381) |
| [`cutoff_segment`](Challenge.lean#L938) | Same ordered limits for an arbitrary oriented 2D segment, recovering the uncut surface flux $-\frac{1}{2}\int_\Gamma \nu \cdot \nabla V_\tau\,d\ell$. | [Solution](Solution.lean#L390) |

## Reading the specification

All definitions are self-contained inside [Challenge.lean](Challenge.lean) and
mirrored independently in [Heat/Specification.lean](Heat/Specification.lean).

| Specification block | Key definitions in `Challenge.lean` |
| --- | --- |
| [Scattering rectangles and canonical chart map](Challenge.lean#L21) | `Row.D`, `Row.Q`, `Row.v`, `Row.z`, `Row.C`, `Row.length`, `Gate.Code`, `Gate.tile`, `Gate.regular`, `Gate.scatter`, `Gate.backward`, `Gate.lift`, `Gate.omega`, `Gate.joint`. |
| [Simultaneous matching collisions and clock flow](Challenge.lean#L80) | `Wiring`, `Clock.step` ($= 1/8$), `Clock.Spaced`, `Clock.hit`, `Clock.flow`, `Clock.sectionAt`, `Clock.route`, `safe`, `sectionLaw`. |
| [Lattice geometry, pulses, and physical observables](Challenge.lean#L132) | `Lattice.Sites`, `Lattice.Torus`, `Lattice.phase`, `Lattice.short`, `Lattice.dimensions` ($d \in \{1, 2\}$), `Lattice.RegularAt`, `Lattice.Complete`, `Band.eps` ($= 1/32$), `Band.g`, `Band.G`, `Band.current`, `Lattice.component`, `Lattice.cell`, `Lattice.bond`, `Lattice.spinX`, `Lattice.spinP`. |
| [Open-circuit response and height Gibbs law](Challenge.lean#L182) | `Process.NoFixed`, `Process.Separate`, `Process.lap`, `Stats.Accuracy`, `Gibbs.Range`, `Lattice.openK`, `Lattice.wall`, `Lattice.angles`, `Lattice.gibbs`, `Lattice.Size` ($L_j \ge 3$), `Lattice.volumes`, `Lattice.DC`, `Lattice.bulkC`. |
| [Diffusive scaling, heat kernel, and 2D cuts](Challenge.lean#L328) | `Lattice.theta`, `Lattice.SlopeBound`, `Lattice.Vgrad`, `Lattice.localGibbs`, `Lattice.heatTest`, `Lattice.currentTest`, `Lattice.physicalBond`, `Response.susceptibility`, `Response.spectrum`, `Cut.Segment`, `Cut.crosses`, `Cut.crossingHeat`, `Cut.surfaceFlux`, `Reply.ordered`, `Frequency.harmonic`. |
| [Fluctuation completion, Darboux manifold, and infinite bulk](Challenge.lean#L434) | `Charges.equilibrium`, `Charges.advance`, `Charges.LocalField`, `Charges.Fixed`, `Charges.bulkOpen`, `Charges.costs`, `Spatial.Iterated`, `Spatial.Regularization`, `Spatial.Ordered`, `Mechanics.Frame`, `Mechanics.form`, `Mechanics.State`, `Mechanics.Canonical`, `Mechanics.HamiltonPath`, `Mechanics.liouville`, `Mechanics.ensemble`, `Bulk.act`, `Bulk.localRatio`. |

## How the proof works

The 614 modules under [`Heat/`](Heat/) implement the proof in eight stages
(documented in detail in [docs/Proof.md](docs/Proof.md) and indexed in
[docs/Modules.md](docs/Modules.md)):

1. **Exact second-moment canonical scattering (`Heat/Weights.lean`–`Heat/GateMoments.lean`).**
   Orthogonal polynomial projections $(1, D, Q)$ on $N$-cell dyadic grids cancel
   the $O(h)$ and $O(h^2)$ midpoint quadrature errors across consecutive dyadic
   tiers $r$ and $r+1$, yielding exact conditional moments
   $\mathbb{E}[x'] = (x + y)/2$ and $\mathbb{E}[(x')^2] = (x + y)^2/3$ from a
   single deterministic, reversible, locally symplectic map without random
   resampling.
2. **Global two-sided flow, Darboux atlas, and Liouville–Gibbs equivalence (`Heat/Parallel.lean`–`Heat/FullAtlas.lean`, `Heat/Liouville.lean`–`Heat/WrappedVolume.lean`).**
   Under the strict short-difference bound $\lvert a_{i+e_j} - a_i \rvert < 1/64$,
   every time window of length $\le 1/8$ activates a vertex-disjoint matching,
   giving exact local-to-global composition on the full-measure irrational set
   `safe`. Pulling back to open incoming windows of width $\varepsilon + \varepsilon/(n + 2)$
   yields a Hausdorff second-countable smooth Darboux atlas on which
   $e_{i,A}, e_{i,B}, X_i, P_i, j_{i,j}$ are $C^\infty$ and satisfy exact
   canonical and heat-current Poisson brackets, while integrating the static
   edge rectangles recovers the angular Gibbs weight $\exp(-\sum_b W(d_b))$
   directly from Lebesgue volume.
3. **Thermodynamic limit of periodic height fields and finite-window total variation (`Heat/Wall.lean`–`Heat/TiltedVariation.lean`).**
   Log-concavity and Brascamp–Lieb/Prekopa–Leindler midpoint inequalities on
   replicated boxes prove Cauchy convergence of spatial averages along
   `volumes d` with no aspect-ratio assumption. A symmetric peak inequality
   eliminates boundary mass at $\lvert d_b \rvert = 1/64$ in the infinite-volume
   limit, and local height-shift continuity upgrades weak convergence to uniform
   finite-window total-variation convergence (including arbitrary finite-support
   local Gibbs temperature tilts).
4. **First integrals and invariant fluctuation subspace (`Heat/ContractV.lean`–`Heat/LocalFields.lean`, `Heat/FirstIntegrals.lean`).**
   Replacing one internal coordinate contracts future/past differences by
   $2^{-N_e}$, eliminating dependence on the internal tapes $(u_e, v_e)$.
   Fixed-tier branch-reweighting probes yield momentum swaps and tangential
   Laplace-transform identities that collapse all invariant local fluctuations
   to $\mathbb{R}(H - 2VT)$ plus static environmental fields, and classify all
   measurable first integrals on both finite boxes and $\mathbb{Z}^d$.
5. **Open-circuit decoupling, variational minimum, and exact stretch spectrum (`Heat/Projection.lean`–`Heat/WholeStretch.lean`, `Heat/ThermalWeight.lean`, `Heat/VelocityWeight.lean`).**
   Phase averaging over $\varphi_i$ decouples heat and stretch currents at all
   lags; finite-volume Einstein identities and quarter-turn oscillator averages
   establish the exact open-circuit minimum, nonlocal orthogonality, and exact
   strictly positive excess cost $\widehat{v}(s) > 0$ of any nonzero stretch
   compensation.
6. **Finite-time corrector, ordinary Green–Kubo integrals, and real-frequency limits (`Heat/Corrector.lean`–`Heat/RealAxis.lean`).**
   A sitewise martingale corrector $\Psi$ expresses the integrated heat current
   $Q_h(t)$ as a sum of orthogonal scattering innovations $M_h(t)$ plus bounded
   endpoint errors, yielding the volume-uniform $35\sqrt{s}/2$ Laplace rate.
   Backward finite-layer recursions, discrete parabolic barriers, and a
   frequency-scaled cosine system then establish ordinary non-Abel Green–Kubo
   integrals and uniform real-frequency convergence on $\omega \in [0, 1/2]$.
7. **Adjoint heat kernel and diffusive scaling (`Heat/Tree.lean`–`Heat/FixedHeat.lean`).**
   Each full cycle of intracell and intercell scatterings acts on conditional
   expectations by the product of 1D kernels $(1, 2, 1)/4$ with Fourier symbol
   $\prod_{j=1}^d \cos^2(k_j/2)$. Stopping-time binary trees, harmonic
   displacement polynomials, and Lévy's continuity theorem prove convergence to
   the Gaussian heat kernel, and an exact time-reversed adjoint identity proves
   convergence of the connected full-energy structure factor (including separate
   inner volume limits at every $R, t \ge 0$).
8. **Local Gibbs diffusion, 1D/2D physical Fourier currents, and separate inner volume limits (`Heat/InitialGibbs.lean`–`Heat/CutoffLimits.lean`).**
   Exact block-replacement covariance bounds propagate initial local Gibbs
   errors across the diffusive horizon; discrete delayed random walks convert
   macroscopic secants to single-bond gradients; exact crossing enumerations
   handle arbitrary oriented 2D segments; and exterior-weight factorization
   proves separate inner volume limits for compact perturbations and smooth
   width-1 cutoff regularizations.

## Scope and background

To keep the mathematical scope explicit, the following questions lie outside
the claims of this repository:

* **Singular walls and smooth potential crystals:** we do not claim global
  completeness for trajectories hitting the singular partition walls, nor do we
  construct a constant-mass potential-only anharmonic crystal without canonical
  chart transitions or static edge coordinates.
* **Stability, boundary reservoirs, and local Gibbsification:** we do not prove
  stability under general perturbations of the scattering map, nonequilibrium
  steady states driven by boundary heat baths, or convergence of general
  nonlinear local observables to local Gibbs distributions at positive
  macroscopic time.
* **Uncut fixed-scale angular uniqueness and spectral measures:** for arbitrary
  uncut non-constant profiles $T_0$, we do not assert uniqueness of fixed-scale
  angular Gibbs states at a given $R > 0$ (instead proving nested volume-first convergence and
  separate inner volume limits for compact perturbations and width-1 cutoffs);
  real-frequency boundary values on $[0, 1/2]$ are proved directly without
  assuming a spectral-measure representation or optimal convergence rate in
  $\omega$.

Background references consulted for context (no external result is assumed as
an axiom):

* **M. S. Green (1954)**, *Markoff Random Processes and the Statistical
  Mechanics of Time-Dependent Phenomena. II. Irreversible Processes in Fluids*,
  J. Chem. Phys. **22**, 398–413
  ([DOI](https://doi.org/10.1063/1.1740082)).
* **R. Kubo, M. Yokota, and S. Nakajima (1957)**, *Statistical-Mechanical
  Theory of Irreversible Processes. II. Response to Thermal Disturbance*,
  J. Phys. Soc. Jpn. **12**, 1203–1211
  ([DOI](https://doi.org/10.1143/JPSJ.12.1203)).
* **C. Kipnis, C. Marchioro, and E. Presutti (1982)**, *Heat flow in an
  exactly solvable model*, J. Stat. Phys. **27**, 65–74
  ([DOI](https://doi.org/10.1007/BF01011740)).
* **F. Bonetto, J. L. Lebowitz, and L. Rey-Bellet (2000)**, *Fourier's Law: A
  Challenge to Theorists*, in *Mathematical Physics 2000*, pp. 128–150
  ([DOI](https://doi.org/10.1142/9781848160224_0008),
  [arXiv:math-ph/0002052](https://arxiv.org/abs/math-ph/0002052)).
* **S. Lepri, R. Livi, and A. Politi (2003)**, *Thermal conduction in classical
  low-dimensional lattices*, Phys. Rep. **377**, 1–80
  ([DOI](https://doi.org/10.1016/S0370-1573(02)00558-6)).
* **C. Bernardin and S. Olla (2005)**, *Fourier's Law for a Microscopic Model
  of Heat Conduction*, J. Stat. Phys. **121**, 271–289
  ([DOI](https://doi.org/10.1007/s10955-005-7578-9)).
* **C. B. Mendl and H. Spohn (2015)**, *Current fluctuations for anharmonic
  chains in thermal equilibrium*, J. Stat. Mech. **2015**, P03007
  ([DOI](https://doi.org/10.1088/1742-5468/2015/03/P03007),
  [arXiv:1412.4609](https://arxiv.org/abs/1412.4609)).
* **R. Bertossa, F. Grasselli, L. Ercole, and S. Baroni (2019)**, *Theory and
  Numerical Simulation of Heat Transport in Multicomponent Systems*,
  Phys. Rev. Lett. **122**, 255901
  ([DOI](https://doi.org/10.1103/PhysRevLett.122.255901),
  [arXiv:1808.03341](https://arxiv.org/abs/1808.03341)).

## Verification

Offline source, metadata, and manifest verification requires only Python 3.12+:

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full clean verification and dual-kernel Lake Comparator replay on a Linux
x86-64 host with Lean 4.36.0, `bubblewrap`, and Palomar's `con-ron` binary:

```sh
export PATH="/opt/palomar/bin:$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
lake build Solution Challenge
VERIFY_JOBS=4 python3 -B scripts/profile.py
```

A single invocation of [`scripts/verify.sh`](scripts/verify.sh) (invoked once
by [`scripts/profile.py`](scripts/profile.py)) performs the static source and
metadata audit, compiles all 617 buildable modules (`Challenge`, 615 solution
modules, and `scripts/Inventory`) cleanly into a fresh output directory with
zero warnings outside the 40 intentional `sorry` slots in `Challenge.lean`,
audits `#print axioms` on all 40 targets and all 6,909 local logical
declarations in `Solution` plus 544 model declarations in `Challenge` via
[`scripts/Interface.lean`](scripts/Interface.lean), and invokes
[`scripts/compare.sh`](scripts/compare.sh) so that both
`con-ron --jobs=2 --verified` (71,074 exported declarations) and Lean's default
kernel independently accept the solution. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory
profiles, fingerprints, and Palomar static-check logs.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The local
Lake declaration-comparison diagnostic layout in
[`scripts/Inventory.lean`](scripts/Inventory.lean) and
[`scripts/Interface.lean`](scripts/Interface.lean) is adapted from the author's
companion Apache-2.0 repository
[`kagome-plateau-lean`](https://github.com/takkyu2/kagome-plateau-lean); all
mathematical definitions and proofs in `Challenge.lean`, `Solution.lean`, and
`Heat/` are original to this repository. The checks recorded here constitute a
local self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout. The
manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` for a
mechanical preflight check once the repository is public.
