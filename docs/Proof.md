# Proof Guide: Stability of the Four-State Band on the Anisotropic Kitaev Honeycomb Torus

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md)

This guide outlines the complete mathematical argument proved in Lean 4 and maps
each stage to its corresponding declarations under `Kitaev/`. We follow the
notation of the [overview](../README.md) and normalize the strong bond
coupling to $K_z = 1$ throughout the intermediate analysis, restoring the
energy unit $K_z > 0$ at the final assembly. The perturbation thresholds
$\varepsilon_\rho > 0$ are obtained by constructive existence arguments rather
than numerical optimization, and no floating-point diagonalization or external
table enters any step.

Three distinct scales are tracked separately across the proof: the dimer
excitation scale $1 - \rho$, the plaquette flux scale $v = x^2 y^2 / 8$, and
exponentially small wrapping terms that are allowed to carry a volume factor
$L^2$. Separating these three scales is what allows a single perturbation
threshold $\varepsilon_\rho$ to hold uniformly across extreme ratios $x/y$
within $|x| + |y| \le \rho$ while keeping the transverse magnetic field
quadratic in $(|h_x| + |h_y|)/K_z$.

## Background literature and module architecture

The unperturbed spin-1/2 honeycomb model, its conserved hexagonal plaquette
operators, and its fourth-order strongly anisotropic effective Hamiltonian were
introduced in A. Kitaev,
[*Anyons in an exactly solved model and beyond*](https://arxiv.org/pdf/cond-mat/0506438v3)
(Sections 1 and 5, equations (4)–(6) and (37)), whose full text was consulted
for background conventions. We write $K_\alpha$ for the Kitaev bond couplings
and reserve $J$ for the added isotropic Heisenberg exchange. In our Pauli
convention, the fourth-order plaquette term has coefficient magnitude $K_z v / 2$,
so flipping a single plaquette carries an energy scale of order $K_z v$. No
perturbative expansion or theorem from that paper is assumed as an external
dependency; every bound used in the formalization is proved from first
principles over Mathlib.

The twenty-two implementation modules under `Kitaev/` organize the proof into
the stages below (in dependency order):

| Mathematical stage | Lean modules |
| --- | --- |
| Microscopic spin model, Pauli algebra, spectrum, and flux non-conservation | [`Kitaev/Model.lean`](../Kitaev/Model.lean) $\to$ [`Kitaev/Spin.lean`](../Kitaev/Spin.lean) |
| Commuting four-state reference code, logical strings, and dimer compression | [`Kitaev/Reference.lean`](../Kitaev/Reference.lean) $\to$ [`Kitaev/PhysicalBand.lean`](../Kitaev/PhysicalBand.lean) |
| Two-phase determinant comparison and quantitative flux penalty per negative face | [`Kitaev/PhaseAverage.lean`](../Kitaev/PhaseAverage.lean) $\to$ [`Kitaev/FluxCost.lean`](../Kitaev/FluxCost.lean) |
| Physical spin lift, polar rotation, and finite-volume winding error | [`Kitaev/SpinLift.lean`](../Kitaev/SpinLift.lean) $\to$ [`Kitaev/FreeSpectrum.lean`](../Kitaev/FreeSpectrum.lean) |
| Weighted local decompositions, sparse polar expansions, and fourth-order flux bounds | [`Kitaev/Supports.lean`](../Kitaev/Supports.lean) $\to$ [`Kitaev/RotationBounds.lean`](../Kitaev/RotationBounds.lean) $\to$ [`Kitaev/LocalControl.lean`](../Kitaev/LocalControl.lean) |
| Iterative local conjugation, commutator inversion, and two-scale elimination | [`Kitaev/Iteration.lean`](../Kitaev/Iteration.lean) $\to$ [`Kitaev/Interactions.lean`](../Kitaev/Interactions.lean) $\to$ [`Kitaev/LocalInverse.lean`](../Kitaev/LocalInverse.lean) $\to$ [`Kitaev/Elimination.lean`](../Kitaev/Elimination.lean) |
| Spectral no-crossing transfer, relative form margin, and short-range flux truncation | [`Kitaev/Sector.lean`](../Kitaev/Sector.lean) $\to$ [`Kitaev/Bridge.lean`](../Kitaev/Bridge.lean) $\to$ [`Kitaev/FluxBounds.lean`](../Kitaev/FluxBounds.lean) |
| Finite auxiliary registers, tent-profile kinetic splitting, and rotated spin bounds | [`Kitaev/Registers.lean`](../Kitaev/Registers.lean) $\to$ [`Kitaev/Patches.lean`](../Kitaev/Patches.lean) $\to$ [`Kitaev/SpinBounds.lean`](../Kitaev/SpinBounds.lean) |
| Microscopic stability assembly, even-volume lower limit, and continuous gapped path | [`Kitaev/Stability.lean`](../Kitaev/Stability.lean) $\to$ [`Solution.lean`](../Solution.lean) |

## 1. Full spin Hilbert space and the four-state reference code

In [`Kitaev/Spin.lean`](../Kitaev/Spin.lean), the Pauli relations are derived
directly from bit flips and phase factors in the computational basis (with
columns as inputs and rows as outputs, so that $Y|\uparrow\rangle = i|\downarrow\rangle$).
Matching the eigenvalues of any Hermitian matrix against the multiset of roots
of its characteristic polynomial produces an
[ordered orthonormal eigenbasis](../Kitaev/Spin.lean#L170) and proves that the
[four-state band projector has rank 4](../Kitaev/Spin.lean#L278). Because
$2^{2L^2} \ge 5$ whenever $L \ge 2$, none of the spectral bounds ever access an
out-of-range fallback value of `E`.

Write $\zeta_r = Z_{A_r} Z_{B_r}$ for the dimer sign on cell $r$ and $W_r$ for
the [six-spin hexagonal plaquette operator](../Kitaev/Spin.lean#L979). Every
pure Kitaev bond commutes with $W_r$. By contrast, each magnetic-field component
contains a one-site Pauli operator anticommuting with $W_r$, and the Heisenberg
exchange contains a two-site Pauli bond anticommuting with $W_r$. Using trace
orthogonality of distinct Pauli products to isolate each coefficient rules out
any cancellation between the exchange and field contributions on the same face;
[`flux_iff`](../Kitaev/Spin.lean#L1234) proves that $[H, W_r] = 0$ if and only
if $J = 0$ and $\mathbf h = 0$, including at $L = 2$.

Define the dimer and flux defect counters and the commuting reference
Hamiltonian by

```math
Q = \sum_r \frac{1 - \zeta_r}{2}, \qquad
F = \sum_r \frac{1 - W_r}{2}, \qquad
H_{\mathrm{ref}} = a Q + b F.
```

When $L$ is even, the parity of $r_1 + r_2$ partitions the faces into two
checkerboard sublattices. On the aligned-dimer subspace, $W_r$ acts as a
four-body operator placing effective $Z$ on two opposite cells and effective $Y$
on the other two. Using the [two global color-product relations](../Kitaev/Reference.lean#L181)
(the product of all faces of each color equals $1$), we remove one face of each
color and test independence of the remaining $2L^2 - 2$ checks via the trace of
their products. This proves that the simultaneous code projector $P_0$ has
[rank 4](../Kitaev/Reference.lean#L432). Because $\prod_r W_r = 1$ holds on the
full spin Hilbert space, every eigenstate has an even number of flux defects, so

```math
a Q + b F \ge \min(a, 2b)\,(1 - P_0) \qquad (a, b > 0).
```

When $a \ge 2b$, applying $Z_{A_r}$ to a code state flips exactly two adjacent
faces while preserving all dimers, showing that the
[fifth energy level](../Kitaev/Reference.lean#L1150) equals $2b$. Two pairs of
[logical Pauli string operators](../Kitaev/Reference.lean#L1517) can be
constructed along any chosen row and column, anticommuting within each pair and
commuting across pairs. Choosing the row and column outside a cell ball of
radius $k$ satisfying $2k + 3 \le L$ forces every operator supported in the ball
to have [scalar compression on the code](../Kitaev/Reference.lean#L1454) (and in
particular $P_0 \sigma_i^\alpha P_0 = 0$ for every one-site spin at any even
$L \ge 2$). Likewise, when two balls of radii $k$ and $m$ satisfy
$2k + 3 \le L$ and $k + m + 2 < d(i, j)$, no single dimer or plaquette check
touches both, so violations created in one ball cannot be cancelled in the
other, yielding exact factorization for all mixed band states in
[`code_clustering`](../Kitaev/PhysicalBand.lean#L174) and exact vanishing of
connected spin correlations whenever $d(i, j) > 2$.

Let $\Pi$ denote the projector onto the aligned-dimer subspace ($\zeta_r = 1$
for all $r$), which has rank $2^{L^2}$. Under compression by $\Pi$, the $XX + YY$
terms on $z$-bonds cancel, while transverse-bond $XX, YY$ terms and transverse
magnetic fields break dimers. Consequently,

```math
\Pi H \Pi = \sum_r \bigl[(j - 1)I
  + j Z_{A_r}(Z_{A_{r+e_1}} + Z_{A_{r+e_2}})
  - 2 b Z_{A_r}\bigr] \Pi,
\qquad b = \frac{h_z}{K_z}.
```

From here onward, $b$ denotes the dimensionless longitudinal field $h_z / K_z$.
Since the global dimer parity $\prod_r \zeta_r$ equals $+1$ on $\Pi$, conjugating
any transverse one-site spin operator by a parity-commuting operator still
vanishes under compression by $\Pi$. Theorem
[`dimer_reduction`](../Solution.lean#L121) states both identities in physical
energy units.

## 2. Quantitative flux penalty per negative plaquette

The core of [`signed_flux_cost`](../Solution.lean#L137) is a lower bound valid
for any pair of unitary matrices $X, Y$ of the same finite dimension. Averaging
two independent phases $z, w$ over the unit circle, set

```math
M = I + z x X + w y Y, \qquad
\mathcal E(X, Y; x, y) = \mathbb E_{z, w}\bigl[\mathrm{Tr}\,|M|\bigr], \qquad
D = \mathcal E(I, I; x, y) - \mathcal E(X, Y; x, y),
```

using the unnormalized trace. By phase invariance and symmetry between $X$ and
$Y$, we may assume $0 \le x \le y$. For $p = t^2 > 0$, let $D_p$ denote the
analogous difference obtained by replacing $\operatorname{Tr}\lvert M \rvert$ with
$\log\det(p I + M^\dagger M)$.

### Integrating out the first phase with a strict loss

Diagonalize $Y$ with eigenvalues $\lambda_i$, keeping the same notation $X$ in
that eigenbasis. Setting $a_i = 1 + w y \lambda_i$, $d_i = |a_i|^2$, and
$s = x^2$, the condition $x + y < 1$ ensures $d_i > s$. Define the diagonal
entries

```math
R_i = \sqrt{(d_i + p - s)^2 + 4ps}, \qquad
H_i^\pm = \frac{d_i + p + s \pm R_i}{2}, \qquad
h_i = \frac{1}{R_i}, \qquad
r_i = \frac{x\sqrt{d_i}}{H_i^+}.
```

Put $B = \mathrm{diag}(\sqrt{H_i^+})$ and $U = \mathrm{diag}(\bar a_i / |a_i|) X$,
viewing $r, h, H^-$ as diagonal matrices. Writing $T = B(I + z r U)$, the
matrix pencil factors as

```math
p I + M^\dagger M = T^\dagger T + H^- - U^\dagger H^- U.
```

Because $\lVert r U \rVert < 1$, the $z$-average of $\log\det(T^\dagger T) = 2\log|\det T|$
equals $2\log\det B$. Applying the supporting-hyperplane inequality for $\log\det$
leaves the linear term $\mathrm{Tr}\bigl(H^-(G - Z)\bigr)$, where
$G = \mathbb E_z (T^\dagger T)^{-1}$ and $Z = U G U^\dagger$, satisfying the
fixed-point relation $G = (I - r^2) h + r Z r$.

Lemma [`Mix.cuts`](../Kitaev/PhaseAverage.lean#L214) proves that
$\sum_{h_i \le a} (G - Z)_{ii} \le 0$ for every real threshold $a$, by comparing
the minimum trace of a positive semidefinite majorant of $a I - G$ with its
unitary conjugate. Because $H_i^- + p s h_i$ is a nonnegative nonincreasing
function of $h_i$, the [lower-cut summation lemma](../Kitaev/PhaseAverage.lean#L32)
applies directly. Retaining the squared-norm deficit in
[`Mix.loss`](../Kitaev/PhaseAverage.lean#L364) and
[`diagonal_loss`](../Kitaev/PhaseAverage.lean#L1149), whenever
$r_i^2 \le \ell \le 1$, the phase-averaged logarithmic loss relative to $X = I$
is bounded below by

```math
\frac{p s}{2}\,\frac{1 - \ell}{1 + \ell} \sum_{i, j} |X_{ij}|^2 (h_i - h_j)^2.
```

The commuting case is independently verified to achieve
[exact equality](../Kitaev/FluxCost.lean#L1119) $D = 0$.

### Averaging the second phase and integrating over frequency

Applying the [divided-difference secant lower bound](../Kitaev/PhaseAverage.lean#L901)
across the four rotated phases $w, -w, i w, -i w$ cancels the cubic terms and
reduces the average of $(d_i - d_j)^2$ to $2 y^2 |\lambda_i - \lambda_j|^2$.
Writing $B_2 = \lVert X Y - Y X \rVert_{\mathrm{HS}}^2$, the doubly averaged
bounds for the [strong-anisotropy regime](../Kitaev/FluxCost.lean#L509) and the
[high-frequency general regime](../Kitaev/FluxCost.lean#L517) are

```math
D_p \ge x^2 y^2 B_2
\begin{cases}
  \displaystyle \frac{9}{20}\,\frac{p}{(13/9 + p)^4} & (x + y \le 2/3), \\[6pt]
  \displaystyle \frac{3}{10}\,\frac{p}{(2 + p)^4} & (x + y < 1,\ p \ge 1).
\end{cases}
```

Across the entire anisotropic region,
[nonnegativity](../Kitaev/FluxCost.lean#L502) $D_p \ge 0$ holds for every
$p > 0$. From $\int_0^\infty \log(1 + \lambda/t^2)\thinspace dt = \pi\sqrt\lambda$,
we obtain the [frequency integral identity](../Kitaev/FluxCost.lean#L876)
$\pi D = \int_0^\infty D_{t^2}\thinspace dt$. Evaluating the
[rational integral](../Kitaev/FluxCost.lean#L662)
$\int_0^\infty t^2 (t^2 + a^2)^{-4}\thinspace dt = \pi / (32 a^5)$ in the strongly
anisotropic region and keeping the interval $1 < t \le 2$ in the general region
yields

```math
D \ge \frac{7}{1280}\, x^2 y^2 B_2 \quad (x + y \le 2/3), \qquad
D \ge \frac{1}{20000}\, x^2 y^2 B_2 \quad (x + y < 1).
```

For signed lattice shifts, a negative plaquette creates a matrix entry
difference of $\pm 2$ between the two length-2 paths, so
[`shift_comm`](../Kitaev/FluxCost.lean#L1047) gives $B_2 = 4 N_-$. Since
$v = x^2 y^2 / 8$, the loss per negative face is at least $\tau = 7v/40$ for
$|x| + |y| \le 2/3$ and at least $\tau = v/625$ throughout $|x| + |y| < 1$.

## 3. From phase averages to the physical spin spectrum

Fix a spanning route from each unit cell to a chosen basepoint. Simultaneously
decomposing the commuting closed-loop signs formed by these routes yields joint
spectral projectors $P_g$ indexed by loop-sign assignments $g$ (with $P_g = 0$
for unrealized assignments). Denoting by $S_{ij}$ the physical spin path
operator connecting cell $i$ to cell $j$, the map

```math
\mathcal R_{ij}(M) = \left(\sum_g M_{ij}(g)\, P_g\right) S_{ij}
```

defines a $*$-algebra [representation](../Kitaev/SpinLift.lean#L687). For
$M(g) = I + x X(g) + y Y(g)$, the operator
$-\sum_{ij} \mathcal R_{ij}(M)\thinspace \zeta_j$ coincides with the unperturbed Kitaev
Hamiltonian on the full spin space. Take the polar decomposition $M = U G$ with
$G = \sqrt{M^\dagger M}$, which satisfies $1 - \rho \le G \le 2$. Since
$I - \beta U$ is a uniform contraction for $\beta = (1 - \rho)/2$, the
[logarithm power series](../Kitaev/FreeSpectrum.lean#L254) constructs an
antisymmetric generator for the polar rotation.

By [quadratic conjugation](../Kitaev/SpinLift.lean#L945) and the
[polar rotation identity](../Kitaev/FreeSpectrum.lean#L426), with
$q_i = (1 - \zeta_i)/2$, the unperturbed Hamiltonian is unitarily equivalent to

```math
2 \sum_{ij} q_i \mathcal R_{ij}(G) q_j - \sum_g \mathrm{Tr}\bigl(G(g)\bigr)\, P_g.
```

The first term is a [positive quadratic form](../Kitaev/SpinLift.lean#L1001)
bounded below by $2(1 - \rho) Q$. Replacing the trace in the second term by its
two-phase average and re-centering by the flat-sector constant
$-\mathcal E(I, I; x, y) I$ produces a nonnegative flux potential
$\Phi_{\mathrm{flux}} \ge \tau F$ together with the scalar energy shift
$-\mathcal E(I, I; x, y) I$. Both $2\sum_{ij} q_i \mathcal R_{ij}(G) q_j$ and
$\Phi_{\mathrm{flux}}$ vanish on the four-dimensional reference code $P_0$.

### Controlling the finite-period winding error

Put $D_M = I - M^\dagger M / 4$ and $q_\rho = 1 - (1 - \rho)^2 / 4 < 1$. Since
$\lVert D_M \rVert \le q_\rho$, we approximate $G$ by a polynomial using the
inverse square-root coefficients $\prod_{k<n} (k + 1/2)/(k + 1)$; the
[relative remainder bound](../Kitaev/FreeSpectrum.lean#L567) avoids any
polynomial factor in the truncation degree $n$. Whenever $2 + 2n < L$, closed
walks of length at most $2n$ cannot wind around the torus, so the boundary
phases drop out of the trace of the polynomial approximation. Substituting
$n = \lfloor L/4 \rfloor$ into [`twist_error`](../Kitaev/FreeSpectrum.lean#L949)
bounds the remaining operator norm for all $L \ge 6$ by

```math
4 L^2 e^{-\alpha_0 L}, \qquad \alpha_0 = -\tfrac{1}{4}\log q_\rho > 0.
```

Combining a variational bound on the four-dimensional kernel with Weyl-type
norm perturbation inequalities yields
[`free_estimate`](../Kitaev/FreeSpectrum.lean#L1046): splitting at most
$8 K_z L^2 e^{-\alpha_0 L}$ and gap above four states at least
$K_z g_0 - 8 K_z L^2 e^{-\alpha_0 L}$, where

```math
g_0 = \min\{2(1 - \rho),\, 2\tau\}.
```

## 4. Uniform local decompositions without fixing $x/y$

[`Kitaev/Supports.lean`](../Kitaev/Supports.lean) extends weighted finite-sum
cost bounds for local operators to their norm closures at each fixed finite
volume. Translation families drop the explicit volume factor and weight each
term by an integer $n$ dominating both support cardinality and diameter, while
tracking overlap counts when multiplying supports. In
[`Kitaev/RotationBounds.lean`](../Kitaev/RotationBounds.lean), the predicate
`Thin` controls sparse expansions of short-path matrices, preserving a positive
exponential decay rate for both the inverse square root and the
[rotation generator](../Kitaev/RotationBounds.lean#L730). Applying path
commutation relations to one-site spins and extending to arbitrary fixed balls
yields [`spinRot_local`](../Kitaev/LocalControl.lean#L386).

If one bounded the flux interaction by a coupling-independent constant and then
divided by $v$, the estimate would blow up as $xy \to 0$. Instead, for
$f(x, y) = G(x, y)$, let $\Delta_d f(p) = f(p + d) - f(p)$ and estimate the
fourth-order mixed difference

```math
\mathcal D f = \Delta_{(0, -y)} \Delta_{(0, y)} \Delta_{(-x, 0)} \Delta_{(x, 0)} f(0).
```

Every intermediate corner lies inside $|x| + |y| \le \rho$, and finite
differences of matrix products expand via shifted factors and telescoping sums;
relaxing the geometric decay rate slightly extracts a displacement factor from
each difference. Theorem [`mixed_thin`](../Kitaev/FluxBounds.lean#L455)
therefore gives a weighted cost proportional to $C_2 x^2 y^2$ for a
$\rho$-dependent constant $C_2 > 0$.

Up to the exponentially small winding error, summing the trace over the four
sign choices equals four times the phase average, and whenever either $x = 0$ or
$y = 0$ the phase average is independent of the flux signs. Hence, after a
scalar shift, $-\mathrm{Tr}(\mathcal D f)/4$ approximates $\Phi_{\mathrm{flux}}$.
Truncating long supports in [`Placement.short`](../Kitaev/FluxBounds.lean#L896)
bounds the local interaction divided by $v$ in terms of $\rho$ alone, leaving a
physical-unit norm remainder of at most $C' L^2 e^{-\alpha L}$ (with
$C' = e^{2\mu} C_2 + 64$). Requiring
this remainder to be small relative to $v$ is where the onset volume becomes
coupling-dependent.

## 5. Finite auxiliary registers and the enlarged reference Hamiltonian

[`Kitaev/Registers.lean`](../Kitaev/Registers.lean#L554) attaches to each cell a
finite auxiliary register that is either empty or occupied by one of finitely
many mutually exclusive modes $p$ carrying displacement $o(p)$. Writing $c_{ip}$
for the transition matrix unit to the empty state and $P_i^{\mathrm{empty}}$ for
the empty-register projector, the operator
$G_i = (1 - \zeta_i (2 P_i^{\mathrm{empty}} - I))/2$ detects mismatch between
the dimer sign and register occupancy. The particle number assigned to patch
center $b$ is

```math
N_b = G_b + \sum_p c_{b - o(p), p}^\dagger c_{b - o(p), p}.
```

Given a normalized real profile $\chi$, set $c_i^\chi = \sum_p \chi_p c_{ip}$.
Applying the [local on-site gate](../Kitaev/Registers.lean#L1025) that swaps the
empty state with $\chi$ whenever $\zeta_i = -1$ across all cells defines an
isometric embedding $V$ of the physical spin space (paired with empty registers)
into the enlarged Hilbert space.

Writing $B(d, G) = \sum_{ij} d_i^\dagger \mathcal R_{ij}(G) d_j$, let $T(G)$ be
the sum of $B(c^\chi, G)$ and the positive forms built from the orthogonal
combinations $c_{ip} - \chi_p c_i^\chi$ grouped by target center $i + o(p) = b$.
Each summand is positive semidefinite, and $T(I)$ equals the total register
occupancy. Consequently,

```math
R = 2\left(\sum_i G_i + T(G)\right) + \Phi_{\mathrm{flux}}
```

satisfies two key properties:

* [`ideal_V`](../Kitaev/Patches.lean#L50) shows that
  $R V = V\bigl(2 \sum_{ij} q_i \mathcal R_{ij}(G) q_j + \Phi_{\mathrm{flux}}\bigr)$,
  so the physical spin sector is an exact reducing summand of $R$ agreeing with
  the rotated bulk Hamiltonian up to the flat-sector scalar shift;
* [`ideal_gap`](../Kitaev/Patches.lean#L130) shows that
  $R \ge g_0 (1 - \widetilde P_0)$, where $\widetilde P_0$ is the tensor product
  of $P_0$ with the all-empty register projector.

To enable local conjugation, $\chi$ is chosen as the normalized tent function
$\max(2k - d(0, i), 0)$ on a box of radius $2k$. In
[`Profile`](../Kitaev/Patches.lean#L314), its maximum value is at most $2/k$ and
its variation under a shift $a$ is at most $d(0, a)/k^2$. Grouping hopping terms
by center differences and estimating columns via occupancy operators separates
the extended kinetic operator into strictly local positive patch Hamiltonians
$H_b$ plus a hopping remainder (allowing zero center displacement) whose sector
coefficients scale as $O(1/k)$ and grow only linearly in the local occupation
numbers, avoiding any register-dimension blowup. Because this splitting is an
exact identity, [`base_bound`](../Kitaev/Patches.lean#L1517) cancels the kinetic
difference identically, leaving only the exponentially small flux-truncation
remainder from Section 4. Theorem [`plan_exists`](../Kitaev/Patches.lean#L1566)
chooses the box radius $k$, decay exponents, and iteration slacks simultaneously
for each fixed $\rho \in (0, 1)$.

## 6. Two-scale elimination of transitions out of the vacuum

The conjugation argument tracks local interaction costs without a volume factor,
bounding one representative per translation family and summing over translations
only at the end.

### Local commutator inversion

[`Label`](../Kitaev/Interactions.lean#L161) records the integer particle-number
change $p_b \in \mathbb Z$ at each patch center together with flipped plaquette
and loop signs. At the first stage the vacuum is the zero-particle subspace; at
the second stage it is the simultaneous zero-particle, zero-flux subspace. Let
$P$ be the corresponding vacuum projector. Each short-range interaction is split
into transitions coupling $P$ to $I - P$ and terms preserving the block
structure. At the dimer scale, terms annihilating the particle vacuum from both
sides may be retained; at the flux scale, vacuum scalars are also separated out.
[`Kept` and `Maker`](../Kitaev/Interactions.lean#L301) assign separate weighted
budgets to retained interactions and conjugation generators.

For a nontrivial transition $X P \ne 0$, set $m = \sum_b \max(p_b, 0)$ and
$\ell = M m + N_{\mathrm{flip}}$ (where $N_{\mathrm{flip}}$ is the number of
flipped faces), taking $M = 1$ (without counting
faces) at the first stage and $M = 1/v$ at the second stage. Letting $H_b$
denote the local kinetic Hamiltonian on active centers and $\psi$ the diagonal
flux excitation energy of the transition, choosing $\gamma > 0$ sufficiently
small yields

```math
D = \sum_{b\ \mathrm{active}} (H_b - 2\gamma M N_b) + (2\gamma M m + \psi) I
  \ge \gamma \ell\, I
```

across the entire enlarged Hilbert space via
[`Patches.adjusted_lower`](../Kitaev/LocalInverse.lean#L1078). Multiplying the
locally projected input term $R_X$ by $D^{-1}$ produces a solution $Y$ without
enlarging supports such that $\lVert Y \rVert \le \lVert X \rVert / (\gamma \ell)$,
$R_X P = X P$, and $(\sum H_b) Y + \psi Y = R_X$;
[`Patches.response`](../Kitaev/LocalInverse.lean#L1138) handles $X P = 0$
separately so zero denominators never arise.

Secondary transitions produced by commuting $Y$ with the residual hopping and
retained interactions are inverted in the same way, with the active-center
multiplicity cancelled by $\ell$. Denoting the hopping bound by $\delta$, the
retained-interaction bound by $\eta$, and the overlap constant by $Z_D$,
[`gain_growth`](../Kitaev/LocalInverse.lean#L1382) requires
$3\delta + 2 Z_D \eta \le \gamma/2$, which contracts each generation by at least
a factor of $1/2$ and allows [`Generation.resolve`](../Kitaev/Interactions.lean#L974)
to sum the series. Weighting local terms by $n^p e^{\mu n}$ ($p = 0$ for active
terms, $p = 2$ for generators and retained terms) and trading a slack $\xi$ in
the exponent to absorb polynomials yields
[`Background.linear`](../Kitaev/Elimination.lean#L116): any perturbation $X$ of
local cost $u_0$ admits an anti-Hermitian generator $Y$ and retained residual
$X - [H_{\mathrm{base}} + A, Y]$ both bounded in cost by
$B_{\mathrm{loss}} u_0 / \xi^3$, where $B_{\mathrm{loss}}$ depends on the
interaction range $D$, the background budget bound $B$, and $\gamma$.

### Why the transverse magnetic field enters quadratically

[`Kitaev/SpinBounds.lean`](../Kitaev/SpinBounds.lean#L990) decomposes every
rotated one-site spin into components whose translates share common support
sizes. Reading the dimer sign and register occupancy jointly shows that every
transverse spin component changes total particle parity by an odd integer.
Combining [`control_exists`](../Kitaev/SpinBounds.lean#L1084) with
[`Spins.raw`](../Kitaev/Stability.lean#L228) bounds the transverse-field
perturbation $W$ and the remaining exchange plus longitudinal-field perturbation
$Z$, uniformly along the scaled segment $s \in [0, 1]$, by

```math
\mathrm{cost}(W) \le C_0 u, \qquad
\mathrm{cost}(Z) \le C_0 (|j| + |b|), \qquad
C_0 = 36 U^2, \quad U \ge 1,
```

where $U$ depends only on $\rho$.

1. The [first conjugation stage](../Kitaev/Elimination.lean#L323) acts on $W$ at
   the dimer energy scale (with background kinetic cost $f = e B + 2 B$ and
   linear rate constant $R_1$). Writing $r_1 = R_1 C_0 u$, its linear retained
   part $A_{\mathrm{I}}$ has short atoms ($100 D n < L$) that annihilate the
   extended aligned-dimer vacuum $\widetilde\Pi$ on both sides (while wrapping
   atoms with $100 D n \ge L$ are controlled by their exponential weight), its
   nonlinear remainder has cost at most $2 r_1^2 f + 2 r_1 C_0 u$, and
   conjugating the diagonal flux term $v \Phi$ produces a shift of cost at most
   $2 r_1 v B$.
2. The [second conjugation stage](../Kitaev/Elimination.lean#L426) rescales
   energies by $M = 1/v$ and feeds the first-stage remainder, the shifted flux
   term, and the conjugated $Z$ into the full iteration. Whenever $C_0 u \le a$,
   $(C_0 u)^2 \le a v$, and $C_0(|j| + |b|) \le a v$ for a sufficiently small
   $\rho$-dependent constant $a > 0$, all iteration hypotheses hold; the short
   atoms of $A_{\mathrm{I}}$ annihilate $\widetilde\Pi$ on both sides and
   therefore embed directly as large Stage 2 terms at weight $M = 1/v$ without
   blowup, while wrapping atoms remain automatically kept at exponentially small
   norm.

Using $v \le 1/8$, [`choose_field`](../Kitaev/Bridge.lean#L431) sets the
coupling-independent threshold

```math
\varepsilon_\rho = \min\left\{\frac{a}{C_0},\ \frac{a}{C_0^2},\ \frac{a^2}{C_0^2}\right\} > 0,
```

which suffices for all three conditions without assuming conservation or
commutativity of the perturbations.

### Convergence of the iteration and relative form bound

At step $n$, [`Iteration.run`](../Kitaev/Iteration.lean#L403) sets $s = t 2^{-n}$
and, above the floor exponent $\mu_0 = \mu/4$, maintains exponent $\mu_0 + 4s$,
active residual cost $s^{10}$, and retained
cost $\eta - 2s$. Linear cancellation has cost $O(s^7)$, and the commutator
series drives the next active residual below $(s/2)^{10}$. At each fixed finite
volume, compactness of the unitary group and norm closure of the weighted
budgets allow [`Iteration.finish`](../Kitaev/Iteration.lean#L463) to extract a
limiting unitary that eliminates the active residual while preserving the local
observable conjugation bounds.

Short-range retained terms annihilating the vacuum are dominated by nearby
defect counters via the [local vacuum criterion](../Kitaev/LocalControl.lean#L717),
while long supports with $100 D n \ge L$ are exponentially suppressed by the
weighted norm. Theorem [`Done.release`](../Kitaev/Elimination.lean#L761) splits
the conjugated Hamiltonian into a scalar, a vacuum-annihilating term $V$, and
a wrapping-scale norm remainder, where the weighted total defect counter
$\mathrm{total} = \sum_b \bigl(M N_b + \frac{I - \widetilde W_b}{2}\bigr)$
satisfies both $R \ge \gamma v \thinspace \mathrm{total}$ and
$-V \le 2 Z_D \eta \thinspace \mathrm{total}$. Choosing $2 Z_D \eta \le \gamma/100$,
[`Anchor.retain`](../Kitaev/Bridge.lean#L41) proves that $R + v V$ retains a
spectral gap of at least $99 g_0 / 100$ above the vacuum, and
[`Background.solve`](../Kitaev/Bridge.lean#L121) bounds the operator-norm
distance between the conjugated enlarged Hamiltonian and this normal form by a
polynomial in $L$ times $e^{-\alpha L}$.

## 7. Spectral transfer back to the physical spin Hilbert space

Restoring the energy unit $K_z$, the wrapping correction, and the scalar shift,
[`action_reduces`](../Kitaev/Bridge.lean#L209) proves that for every
$s \in [0, 1]$, the enlarged Hamiltonian $X_s$ contains an exact reducing copy of
the physical Hamiltonian $B_s = H(K, s J, s \mathbf h)$ on the same subspace,
with distance at most $e_L = C_{\mathrm{tot}} K_z L^2 e^{-\alpha L}$ from its
normal form. Set $m = K_z \cdot (99 g_0 / 100)$.

At $s = 0$ (the unperturbed model), taking $L \ge \max\lbrace 6, k \rbrace$ large enough that
both the Stage 2 domination condition $C' L^2 e^{-\alpha L} \le \gamma v$ and
$2 e_L < m$ hold ensures $E_4(B_0) < E_5(X_0)$ and $E_5(X_s) - E_4(X_s) \ge m - 2 e_L > 0$
for all $s \in [0, 1]$. While this gap remains positive, the fourth eigenvalue
of the reducing summand $B_s$ must either coincide with $E_4(X_s)$ or be at
least $E_5(X_s)$. By continuity of ordered eigenvalues,
[`no_crossing`](../Kitaev/Sector.lean#L175) applies the intermediate value
theorem to prevent switching branches across the gap of width $m - 2 e_L$.
Consequently, [`Extension.conclusion`](../Kitaev/Sector.lean#L405) gives at the
physical endpoint

```math
E_4 - E_1 \le 2 e_L, \qquad E_5 - E_4 \ge m - 2 e_L,
```

and bounds the operator norm of the component of the embedded physical band
outside the conjugated reference code by $\sqrt{2 e_L / m}$.

For local indistinguishability, truncating a conjugated local observable at
radius $\lfloor L/4 \rfloor$ reduces it to scalar compression on the reference
code. For two-point spin correlations at distance $d \ge 8$, truncating each
factor at radius $\lfloor d/4 \rfloor$ applies exact reference-code
factorization (while $d < 8$ is covered by the trivial bound $2$). Lemmas
[`NearBand.li_rate`](../Kitaev/Sector.lean#L322) and
[`NearBand.corr_rate`](../Kitaev/Sector.lean#L333) hold for every density
matrix in the four-state band with common decay rate $c_\rho = \alpha / 8$.

## 8. Asymptotic lower limit and explicit finite-volume constants

In [`quantitative_stability`](../Solution.lean#L184),
[`control_exists`](../Kitaev/SpinBounds.lean#L1084) and
[`choose_field`](../Kitaev/Bridge.lean#L431) fix $\varepsilon_\rho$ and $c_\rho$
once per $\rho \in (0, 1)$. Simplifying $m = K_z \cdot (99/100) g_0$ via
[`margin_eq`](../Kitaev/Stability.lean#L611) gives

```math
m = \frac{99}{50}\, K_z \min\{1 - \rho,\, \tau(x, y)\},
```

where $\tau$ is the [flux tension](../Kitaev/SpinLift.lean#L1180) evaluated at
the actual coupling ratios $(x, y)$ (using $7v/40$ whenever $|x| + |y| \le 2/3$,
while the dimer term remains $1 - \rho$).

### Even-volume lower limit

For fixed couplings and any $0 < g < m$, combining
[`ControlledPlan.stable`](../Kitaev/Stability.lean#L269) with
[`Uniform.stable`](../Kitaev/Sector.lean#L456) supplies an onset size $N(g)$
above which every even torus satisfies $E_5 - E_4 \ge g$ along with the local
bounds at rate $c_\rho$. Applying [`even_liminf`](../Kitaev/Stability.lean#L638)
to the `EReal`-valued sequence $d_n = E_5(H_{2(n+1)}) - E_4(H_{2(n+1)})$: for
any extended real $b < m$, pick a real number $g$ with $\max\lbrace 0, b \rbrace < g < m$;
then $n \ge N(g)$ implies $2(n + 1) \ge N(g)$ and hence $b < g \le d_n$, proving

```math
\liminf_{n \to \infty} d_n \ge m
```

without assuming convergence of $d_n$ or an upper bound on $N(g)$ as $g \uparrow m$.

### Explicit rational gap bounds

* For $\rho = 2/3$, [`rounded_strong`](../Kitaev/Stability.lean#L616) uses
  $v \le 1/8$ to verify $7v/40 < 1/3$, giving $m / K_z = 693 v / 2000$.
  [`theorem_A_strong`](../Solution.lean#L222) chooses
  $g / K_z = 173 v / 500 = 692 v / 2000$, leaving strict slack $K_z v / 2000$.
* For arbitrary $0 < \rho < 1$, [`rounded_general`](../Kitaev/Stability.lean#L625)
  uses $\tau \ge v/625$ together with $99/50 > 1$ and $99 \cdot 320 > 50 \cdot 625$
  to verify $g = K_z \min\lbrace 1 - \rho, v / 320 \rbrace < m$, yielding
  [`theorem_E_strong`](../Solution.lean#L234).
* [`theorem_A`](../Solution.lean#L246) and [`theorem_E`](../Solution.lean#L258)
  similarly pass the explicit targets $K_z v / 3$ and
  $K_z \min\lbrace (1 - \rho)/2, v / 1{,}200{,}000 \rbrace$ via
  [`Bridge.strong`](../Kitaev/Bridge.lean#L395),
  [`Bridge.general`](../Kitaev/Bridge.lean#L404), and
  [`Patch.stability`](../Kitaev/Stability.lean#L283).

## 9. Path-uniform exponential error

For $t \in [0, 1]$, set $s = \min(1, 2t)$ and $a = \max(0, 2t - 1)$, and define
the finite-range interpolation

```math
H_t = H\bigl((s K_x, s K_y, K_z),\, a J,\, a \mathbf h\bigr)
  + (1 - s) K_z v F.
```

On the first half ($t \in [0, 1/2]$, where $a = 0$), the polar rotation commutes
with the flux operator $F$. Using $1 - s^4 \le 4(1 - s)$ and $4\tau \le v$,
[`tuning_tension`](../Kitaev/Stability.lean#L361) establishes
$\tau(x, y) \le \tau(s x, s y) + (1 - s) v$; at $s = 0$ the explicit penalty
$K_z v F$ remains active, so no extrapolation to $xy = 0$ is needed. On the
second half ($t \in [1/2, 1]$, where $s = 1$), every intermediate point $a$ is
covered by the no-crossing argument of Section 7. Theorem
[`Interpolation.uniform`](../Kitaev/Stability.lean#L571) joins both segments
under a single volume threshold, connecting
$H_0 = K_z(2Q + v F - L^2 I)$ continuously to $H_1 = H$.

Across the entire interval $t \in [0, 1]$,
[`path_windows`](../Kitaev/Stability.lean#L535) bounds both the band splitting
and the gap error by $2 e_L = 2 K_z (5 + 2 C') L^2 e^{-\alpha L}$. Putting
$c_\rho = \alpha / 8$ and $d = \min\lbrace K_z, m - g \rbrace > 0$,
[`eventually_small`](../Kitaev/PhysicalBand.lean#L706) uses
$\alpha - 2 c_\rho > 0$ to guarantee for all sufficiently large $L$ that

```math
2 e_L \le d e^{-2 c_\rho L} \le \min\{K_z e^{-c_\rho L},\, m - g\}.
```

In particular, $2 e_L < m$ preserves the strict gap needed for eigenvalue
transfer, and writing $r_L = K_z e^{-c_\rho L}$ absorbs the polynomial factor
$L^2$ into the exponential slack while preserving the same decay rate $c_\rho$
as the local estimates:

```math
E_4(H_t) - E_1(H_t) \le r_L, \qquad
E_5(H_t) - E_4(H_t) \ge \max\{g,\, m - r_L\} \qquad (t \in [0, 1]).
```

Theorem [`topological_path`](../Solution.lean#L270) follows immediately as a
specialization using the rational target gaps and $r_L \le L^2 r_L$.
