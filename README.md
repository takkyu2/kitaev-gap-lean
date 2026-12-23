# Stability of the Gapped $\mathbb Z_2$ Spin-Liquid Phase in the Anisotropic Kitaev Honeycomb Model under Heisenberg Exchange and Uniform Magnetic Fields

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves fourteen
closed theorems establishing quantitative stability of the gapped $\mathbb Z_2$
spin-liquid phase across the open $z$-dominant anisotropic regime
$|K_x| + |K_y| < K_z$ ($K_x K_y \ne 0$) of the microscopic spin-1/2 Kitaev
honeycomb model on even $L \times L$ periodic tori under simultaneous isotropic
Heisenberg exchange $J$ and a uniform magnetic field $\mathbf h$ of arbitrary
direction. Both perturbations break conservation of every individual hexagonal
plaquette operator, mixing flux sectors and invalidating free-Majorana
static-gauge reductions, while in its microscopic bond decomposition the
unperturbed Kitaev Hamiltonian (and the combined Kitaev–Heisenberg bond terms
whenever $|J| < \min\lbrace |K_x|, |K_y|, K_z \rbrace / 2$) is neither
commuting-projector nor frustration-free, and its dimer and flux scales separate
as $K_x K_y \to 0$. Acting directly on the full $2^{2L^2}$-dimensional spin
Hilbert space, the proofs establish a volume-independent asymptotic gap lower
limit above the lowest four states (with transverse magnetic fields entering
only quadratically via an exact dimer-parity selection rule), exponential decay
of the four-state splitting, local indistinguishability, exponential decay of
connected spin correlations for every density matrix in the four-state band, and
a continuous finite-range gapped path to a commuting reference model carrying
two pairs of logical Pauli string operators. All fourteen theorems depend solely
on Lean's three standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`) and are independently verified by both Lean's default kernel and
`con-ron`.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Model and normalization

We place two spin-1/2 sites $A_r$ and $B_r$ in each unit cell
$r \in (\mathbb Z / L\mathbb Z)^2$ of a periodic $L \times L$ honeycomb torus,
connecting $A_r$ to $B_{r+e_1}$, $B_{r+e_2}$, and $B_r$ by an $x$, $y$, and $z$
bond, respectively. Each undirected bond is counted once, and the Pauli matrices
$\sigma_i^x, \sigma_i^y, \sigma_i^z$ have eigenvalues $\pm 1$. On the full
$2^{2L^2}$-dimensional spin Hilbert space, the microscopic Hamiltonian
[`H`](Challenge.lean#L53) is

```math
H_L(K, J, \mathbf h)
  = -\sum_{\gamma \in \{x,y,z\}} \sum_{\langle i, j \rangle_\gamma}
      K_\gamma \sigma_i^\gamma \sigma_j^\gamma
    + J \sum_{\langle i, j \rangle} \sum_{\alpha \in \{x,y,z\}}
      \sigma_i^\alpha \sigma_j^\alpha
    - \sum_i \sum_{\alpha \in \{x,y,z\}} h_\alpha \sigma_i^\alpha.
```

For $L \ge 2$, the Hilbert-space dimension is $2^{2L^2} \ge 5$, so the ordered
eigenvalues $E_1 \le E_2 \le \cdots \le E_{2^{2L^2}}$ (counted with algebraic
multiplicity) always include $E_1, \ldots, E_5$. For any ordered orthonormal
eigenbasis of $H_L$, let $P$ denote the orthogonal projector onto its first four
vectors. Any positive semidefinite matrix $R$ with $\mathrm{Tr}(R) = 1$ and
$PR = R$ is an admissible density matrix in the four-state band, including both
pure superpositions and mixed states.

Throughout the anisotropic regime we assume $K_z > 0$ with nonzero transverse
couplings $K_x, K_y \ne 0$, leaving the signs of $K_x$, $K_y$, and $J$ and the
direction of $\mathbf h = (h_x, h_y, h_z)$ completely unrestricted. We introduce
the dimensionless coupling ratios and perturbation scale

```math
x = \frac{K_x}{K_z}, \qquad
y = \frac{K_y}{K_z}, \qquad
xy \ne 0, \qquad
v = \frac{x^2 y^2}{8},
```

```math
j = \frac{J}{K_z}, \qquad
b = \frac{h_z}{K_z}, \qquad
u = \frac{|h_x| + |h_y|}{K_z}, \qquad
q = |j| + |b| + u^2.
```

## Main quantitative stability theorem and order of quantifiers

Fix a subregion radius $0 < \rho < 1$ (reaching arbitrarily close to the gapless
boundary $|x| + |y| = 1$). The main theorem
[`quantitative_stability`](Challenge.lean#L249) establishes the existence of
positive constants $\varepsilon_\rho > 0$ and $c_\rho > 0$, depending only on
$\rho$ (independent of the coupling ratio $x/y$), such that for all couplings
satisfying $|x| + |y| \le \rho$ and $q \le \varepsilon_\rho v$ (so transverse
fields $h_x, h_y$ enter only quadratically, reaching
$|h_x| + |h_y| = \sqrt{\varepsilon_\rho v} K_z$ when $J = h_z = 0$), defining
the plaquette flux tension $\tau(x, y)$ and asymptotic gap margin $m$ by

```math
\tau(x, y) =
\begin{cases}
  7v/40 & \text{if } |x| + |y| \le 2/3, \\
  v/625 & \text{if } 2/3 < |x| + |y| \le \rho,
\end{cases}
\qquad
m = \frac{99}{50}\, K_z \min\{1 - \rho,\, \tau(x, y)\} > 0,
```

yields the following three simultaneous conclusions at fixed couplings.

### 1. Asymptotic lower limit along even tori

Taking the lower limit over all positive even periods $L = 2(n + 1)$ at fixed
$(K, J, \mathbf h)$,

```math
\liminf_{n \to \infty}\bigl(E_5(H_{2(n+1)}) - E_4(H_{2(n+1)})\bigr) \ge m > 0.
```

The lower limit is evaluated in the extended reals `EReal`, so neither
convergence of the finite-volume gap nor an implicit upper bound is assumed.
The margin $m$ equals 99% of the unperturbed analytical lower bound
$2 K_z \min\lbrace 1 - \rho, \tau(x, y) \rbrace$ obtained from
[`kitaev_finite`](Solution.lean#L163) as the finite-size error vanishes; this
compares the two proved lower bounds rather than the exact unknown gap of the
unperturbed model.

### 2. Path-uniform exponential error from a commuting reference model

Consider the explicit continuous finite-range interpolation
[`interpolate`](Challenge.lean#L147), $H_L(t)$ for $t \in [0, 1]$, which
starts at $H_L(0) = K_z\bigl(\mathrm{penalty}_L(2, v) - L^2 I\bigr)$, ramps
up the transverse bonds $K_x, K_y$ while turning off the plaquette penalty on
$t \in [0, 1/2]$, and switches on $J$ and $\mathbf h$ simultaneously on
$t \in [1/2, 1]$ to reach $H_L(1) = H_L(K, J, \mathbf h)$. For every fixed
$0 < g < m$, there exists an onset size $N$ (which may depend on the fixed
couplings and $g$) such that for every even $L \ge \max(2, N)$ and every
$t \in [0, 1]$ simultaneously,

```math
r_L = K_z e^{-c_\rho L}, \qquad
E_4(H_L(t)) - E_1(H_L(t)) \le r_L, \qquad
E_5(H_L(t)) - E_4(H_L(t)) \ge \max\{g,\, m - r_L\}.
```

In particular, evaluating at $t = 1$ eliminates the polynomial prefactor
$L^2$ from the four-state energy splitting at the physical endpoint.

### 3. Local indistinguishability and exponential clustering throughout the band

For every $0 < g < m$, the physical endpoint also satisfies the predicate
[`Stable`](Challenge.lean#L95) with decay rate $c = c_\rho$: there exist
coupling- and $g$-dependent constants $N$, $D > 0$, and
$F : \mathbb N \to (0, \infty)$ such that for every even $L \ge \max(2, N)$ and
every ordered orthonormal eigenbasis of $H_L$ (with band projector $P$), both
local bounds below hold simultaneously.

**Local indistinguishability.** For any operator $O$ commuting with all one-site
Pauli matrices outside a dimer-cell ball of radius $r$ (the predicate `Local`),
there exists $z \in \mathbb C$ such that

```math
\lVert P O P - z P \rVert_{\mathrm{op}} \le F(r)\,\lVert O \rVert_{\mathrm{op}}\, e^{-c_\rho L}.
```

**Exponential decay of connected spin correlations.** For every density matrix
$R$ in the four-state band ($R \ge 0$, $\mathrm{Tr}(R) = 1$, $PR = R$),
every pair of sites $i, k$, and all spin components
$\alpha, \beta \in \lbrace x, y, z \rbrace$,

```math
\bigl|\mathrm{Tr}(R \sigma_i^\alpha \sigma_k^\beta)
  - \mathrm{Tr}(R \sigma_i^\alpha)\,\mathrm{Tr}(R \sigma_k^\beta)\bigr|
  \le D e^{-c_\rho d(i, k)},
```

where $d(i, k)$ is the periodic $\ell^\infty$ distance between the dimer cells
containing $i$ and $k$.

### Explicit finite-volume gap corollaries

Specializing `quantitative_stability` provides explicit rational gap bounds
without needing to evaluate $m$ explicitly:

| Region | Perturbation hypothesis | Sharpened explicit bound | Simple rational bound |
| --- | --- | --- | --- |
| Strongly anisotropic ($\lvert x \rvert + \lvert y \rvert \le 2/3$) | $q / v \le \varepsilon_{2/3}$ | [`theorem_A_strong`](Solution.lean#L222): $173 K_z v / 500$ | [`theorem_A`](Solution.lean#L246): $K_z v / 3$ |
| Fixed subregion ($\lvert x \rvert + \lvert y \rvert \le \rho < 1$) | $q \le \varepsilon_\rho v$ | [`theorem_E_strong`](Solution.lean#L234): $K_z \min\lbrace 1 - \rho, v / 320 \rbrace$ | [`theorem_E`](Solution.lean#L258): $K_z \min\lbrace (1 - \rho)/2, v / 1{,}200{,}000 \rbrace$ |

In the strongly anisotropic region ($\rho = 2/3$), $v \le 1/8$ implies
$7v/40 < 1/3 = 1 - \rho$, so $m = 693 K_z v / 2000 > 173 K_z v / 500 > K_z v / 3$.
Across any fixed subregion $0 < \rho < 1$, we have $99/50 > 1$ and
$99/(50 \cdot 625) = 99/31250 > 1/320 > 1/1{,}200{,}000$. In all four
corollaries, the perturbation threshold and spatial decay rate precede the
choice of couplings within the fixed region, while the finite-volume onset size
and local prefactors may depend on the fixed couplings.

## Verified theorems

All fourteen comparison targets listed in [comparator.json](comparator.json) are
closed theorems in the `Kitaev` namespace. The independent specification in
[Challenge.lean](Challenge.lean) imports only `Mathlib`, defines the 44 model
constants, and places one intentional `by sorry` placeholder at each target
theorem. The proof side starts from an independent copy of the same model in
[Kitaev/Model.lean](Kitaev/Model.lean), assembles the proofs in
[Solution.lean](Solution.lean), and never imports `Challenge.lean`.

| Theorem | Specification | Proof | Verified content |
| --- | --- | --- | --- |
| `Kitaev.model_faithfulness` | [Challenge](Challenge.lean#L153) | [Solution](Solution.lean#L24) | For $L \ge 2$: site count $2L^2$, Hilbert-space dimension $2^{2L^2} \ge 5$, distinct non-self-loop bonds, Pauli algebra, Hermiticity of $H$, ordered spectrum with multiplicity, existence of ordered eigenbases, rank-4 band projector, existence of band states, expectation norm bound, on-site variance identity, and uniform connected-correlation bound $2$. |
| `Kitaev.nonvacuity` | [Challenge](Challenge.lean#L174) | [Solution](Solution.lean#L55) | Every anisotropic subregion $0 < \rho < 1$ is nonempty; at every $K \in \mathrm{Region}(\rho)$, both rational gap bounds ($K_z v / 3$ and $K_z \min\lbrace (1-\rho)/2, v/1{,}200{,}000 \rbrace$) are strictly positive, and for any positive threshold and nonzero field direction $d$, simultaneous perturbations $J = t$ and $\mathbf h = t d$ satisfy both smallness conditions for all sufficiently small $t > 0$. |
| `Kitaev.flux_conservation_iff` | [Challenge](Challenge.lean#L182) | [Solution](Solution.lean#L66) | For $L \ge 2$ and every face $r$, the six-spin hexagonal plaquette operator $W_r$ is a Hermitian involution that commutes with $H_L(K, J, \mathbf h)$ if and only if $J = 0$ and $\mathbf h = 0$. |
| `Kitaev.reference_band` | [Challenge](Challenge.lean#L188) | [Solution](Solution.lean#L76) | For even $L \ge 2$ and $a \ge 2b > 0$, the commuting reference model $\mathrm{penalty}_L(a, b)$ has exact fourfold zero ground energy and fifth level $E_5 = 2b$, two commuting pairs of anticommuting logical Pauli string operators placeable on any chosen row and column, exact scalar local compressions for $2k + 3 \le L$, vanishing one-site spin compressions, exact factorization for $2k + 3 \le L$ and $k + m + 2 < d(i, j)$, and vanishing connected spin correlations for $d(i, j) > 2$. |
| `Kitaev.dimer_reduction` | [Challenge](Challenge.lean#L210) | [Solution](Solution.lean#L121) | For $L \ge 2$, the aligned-dimer projector $\Pi$ has rank $2^{L^2}$, satisfies the exact compression $\Pi H \Pi = H_\tau \Pi$ (including the scalar shift), and admits a global dimer-parity involution $S$ that eliminates all projected transverse one-site spin components in every parity-preserving frame. |
| `Kitaev.signed_flux_cost` | [Challenge](Challenge.lean#L220) | [Solution](Solution.lean#L137) | For every $L \ge 1$, arbitrary signed dimer-lattice shifts (verified unitary), and $\lvert x \rvert + \lvert y \rvert < 1$, the two-phase averaged singular-value loss vanishes for flat flux configurations and is at least $v/625$ per negative face throughout $\lvert x \rvert + \lvert y \rvert < 1$ (and at least $7v/40$ per negative face when $\lvert x \rvert + \lvert y \rvert \le 2/3$). |
| `Kitaev.kitaev_finite` | [Challenge](Challenge.lean#L232) | [Solution](Solution.lean#L163) | Explicit unperturbed finite-volume bounds for even $L \ge 6$ with a $\rho$-dependent decay rate $c > 0$: four-state splitting at most $w_L = 8 K_z L^2 e^{-c L}$ and gap at least $K_z \min\lbrace 2(1 - \rho), 2\tau \rbrace - w_L$. |
| `Kitaev.kitaev_stability` | [Challenge](Challenge.lean#L242) | [Solution](Solution.lean#L176) | Full spectral and local stability (`Stable` with $C = 1$ and $\rho$-dependent $c > 0$) of the unperturbed anisotropic Kitaev model for any fixed gap strictly below $K_z \min\lbrace 2(1 - \rho), 2\tau \rbrace$. |
| `Kitaev.quantitative_stability` | [Challenge](Challenge.lean#L249) | [Solution](Solution.lean#L184) | Main theorem: with $\rho$-dependent $\varepsilon_\rho, c_\rho > 0$, even-volume gap lower limit $\liminf_{n \to \infty}(E_5 - E_4) \ge m$ in `EReal`, full local stability for every $0 < g < m$, and path-uniform splitting $\le r_L$ and gap $\ge \max\lbrace g, m - r_L \rbrace$ with a single onset size. |
| `Kitaev.theorem_A_strong` | [Challenge](Challenge.lean#L266) | [Solution](Solution.lean#L222) | Strengthened strong-anisotropy stability (`C = 1`) on $\lvert x \rvert + \lvert y \rvert \le 2/3$ with gap lower bound $173 K_z v / 500$. |
| `Kitaev.theorem_E_strong` | [Challenge](Challenge.lean#L271) | [Solution](Solution.lean#L234) | Strengthened subregion stability (`C = 1`) on every fixed $\lvert x \rvert + \lvert y \rvert \le \rho < 1$ with gap lower bound $K_z \min\lbrace 1 - \rho, v / 320 \rbrace$. |
| `Kitaev.theorem_A` | [Challenge](Challenge.lean#L276) | [Solution](Solution.lean#L246) | Strong-anisotropy stability (existential $C > 0$) on $\lvert x \rvert + \lvert y \rvert \le 2/3$ with gap lower bound $K_z v / 3$. |
| `Kitaev.theorem_E` | [Challenge](Challenge.lean#L282) | [Solution](Solution.lean#L258) | Subregion stability (existential $C > 0$) on every fixed $\lvert x \rvert + \lvert y \rvert \le \rho < 1$ with gap lower bound $K_z \min\lbrace (1 - \rho)/2, v / 1{,}200{,}000 \rbrace$. |
| `Kitaev.topological_path` | [Challenge](Challenge.lean#L288) | [Solution](Solution.lean#L270) | Explicit continuous finite-range gapped path from $K_z(\mathrm{penalty}_L(2, v) - L^2 I)$ to $H_L(K, J, \mathbf h)$ with splitting $\le K_z L^2 e^{-cL}$, gap at least $K_z v/3$ ($\rho \le 2/3$) or $K_z \min\lbrace (1-\rho)/2, v/1{,}200{,}000 \rbrace$ ($\rho > 2/3$), and a single onset size along $t \in [0, 1]$. |

See [docs/Proof.md](docs/Proof.md) for a self-contained mathematical guide
mapping each stage of the argument to the twenty-two Lean implementation modules
under `Kitaev/`.

## Scope and limitations

No floating-point diagonalization, numerical extrapolation, or external table
enters any proof; all bounds are derived analytically over Mathlib and checked
by the Lean kernel. The formalization leaves the following questions outside its
scope:

* **Order of limits and spectral margins:** the onset size $N$ and local
  prefactors $D, F(r)$ may depend on the fixed couplings $(K, J, \mathbf h)$
  and on the chosen gap $g < m$, so these theorems do not assert uniformity
  under simultaneous limits $xy \to 0$ or $\rho \uparrow 1$ as $L \to \infty$,
  nor do they claim that $g = m$ holds at finite volume without slack. The
  factor $99/100$ in $m$ compares two proved lower bounds rather than exact
  spectral gaps, and we neither assume nor assert that $E_4 - E_1 = 0$
  identically or that $E_2 - E_1$ admits a positive lower bound at finite
  volume.
* **Thermodynamic-limit state structure:** infinite-plane ground-state
  uniqueness, equality with a GNS spectral gap, existence of the limit
  $\lim_{n \to \infty} (E_5 - E_4)$ itself, and convergence of the finite-volume
  local conjugations as $L \to \infty$ are not formalized here.
* **Other parameter regimes and observables:** explicit numerical values for
  the perturbation thresholds $\varepsilon_\rho$, odd torus periods, couplings
  outside the $z$-dominant domain ($|x| + |y| \ge 1$, including the isotropic
  Kitaev point $K_x = K_y = K_z$), anyonic braiding statistics, and dynamical
  structure factors are not treated. The topological content established here
  consists concretely of the two pairs of logical Pauli string operators on the
  commuting reference band, the continuous finite-range gapped path to $H_L$,
  and the endpoint local indistinguishability and exponential clustering.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.9 or newer. From the repository
root, fetch the pinned Mathlib cache once and run the verification and
dual-kernel comparison scripts:

```bash
python3 -B scripts/check.py --manifest
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 BLIS_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

The offline command `python3 -B scripts/check.py --manifest` verifies the
SHA-256 fingerprints of all Lean sources and support files against
[docs/verification/sources.sha256](docs/verification/sources.sha256) without
building. [`scripts/verify.sh`](scripts/verify.sh) audits package metadata,
license text, dependency revisions, `module` headers, prohibited tokens, and
import-graph structure, performs a single clean parallel build from an empty
output directory, checks all fourteen public theorems together with fourteen
independently restated declarations in a fresh namespace, and runs
[`scripts/Interface.lean`](scripts/Interface.lean) to audit every local kernel
declaration and compare all 44 model definitions body-for-body.
[`scripts/compare.sh`](scripts/compare.sh) validates the committed
[comparator.json](comparator.json) (which omits `external_kernels`, as required
for Palomar submission), writes a temporary configuration enabling only
`con-ron --jobs=2 --verified`, and runs Lake Comparator so that both `con-ron`
and Lean's default kernel independently accept all fourteen targets. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory usage,
and platform details.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The
background physics of the unperturbed honeycomb model is due to A. Kitaev,
[*Anyons in an exactly solved model and beyond*](https://arxiv.org/abs/cond-mat/0506438v3)
(Sections 1 and 5, equations (4)–(6) and (37)); no theorem or perturbative
expansion from that paper is assumed as an external dependency. The checks
recorded here constitute a local self-assessment rather than independent peer
review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
