module

public import Mathlib

/-!
# The microscopic honeycomb spin model

Each cell contains spin-1/2 sites A and B, with axes 0, 1, 2 for x, y, z and Pauli eigenvalues ±1.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

abbrev Axis := Fin 3
abbrev Triple := Axis → ℝ
abbrev Cell (L : ℕ) := ZMod L × ZMod L
abbrev Site (L : ℕ) := Cell L × Bool
abbrev Spin (ι : Type) := ι → Bool
abbrev Op (d : Type) := Matrix d d ℂ
abbrev Space (L : ℕ) := Spin (Site L)

/-- With sublattice A labelled false, the B endpoints of the x, y, and z bonds are B(r+e₁), B(r+e₂), and B(r). -/
def bond (L : ℕ) (r : Cell L) (a : Axis) : Site L × Site L :=
  ((r, false), (r + ![(1,0), (0,1), (0,0)] a, true))

/-- Minimum-image distance in a single periodic coordinate. -/
def ringDist {L : ℕ} (s t : ZMod L) := min (s - t).val (t - s).val
/-- Periodic sup-norm distance between two dimer cells. -/
def separation {L : ℕ} (i j : Site L) :=
  max (ringDist i.1.1 j.1.1) (ringDist i.1.2 j.1.2)

variable {ι : Type} [DecidableEq ι]

/-- Basis bit string produced by acting with a one-site Pauli matrix on a spin ket. -/
def turn (i : ι) (a : Axis) (s : Spin ι) : Spin ι :=
  if a = 2 then s else Function.update s i (!s i)
/-- Phase factor for a one-site Pauli action, with false denoting spin up (so Y|↑⟩ = i|↓⟩). -/
def phase (a : Axis) (b : Bool) : ℂ :=
  ![1, if b then -Complex.I else Complex.I, if b then -1 else 1] a
def σ [Fintype ι] (i : ι) (a : Axis) : Op (Spin ι) :=
  Matrix.of fun t s => if t = turn i a s then phase a (s i) else 0

/-- Product of the same Pauli component at the two endpoints of a bond. -/
def pair [Fintype ι] (e : ι × ι) (a : Axis) : Op (Spin ι) :=
  σ e.1 a * σ e.2 a

/-- Full microscopic spin-1/2 Hamiltonian on the 2^(2L²)-dimensional Hilbert space. -/
def H (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] : Op (Space L) :=
  -(∑ r : Cell L, ∑ a, (K a : ℂ) • pair (bond L r a) a)
  + (J : ℂ) • (∑ r : Cell L, ∑ a, ∑ b, pair (bond L r a) b)
  - (∑ i : Site L, ∑ a, (h a : ℂ) • σ i a)

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Eigenvalues of a Hermitian matrix listed in nondecreasing order with algebraic multiplicity. -/
def levels (A : Op d) : List ℝ := ((A.charpoly.roots.map Complex.re).sort (· ≥ ·)).reverse
/-- One-based eigenvalue lookup; all spectral estimates use indices within the matrix dimension. -/
def E (A : Op d) (k : ℕ) := (levels A)[k - 1]?.getD 0

abbrev Frame (d : Type) [Fintype d] :=
  OrthonormalBasis (Fin (Fintype.card d)) ℂ (EuclideanSpace ℂ d)
def Diagonalizes (A : Op d) (B : Frame d) : Prop :=
  ∀ i, A *ᵥ (B i).ofLp = (E A (i.val + 1) : ℂ) • (B i).ofLp
def pure (v : EuclideanSpace ℂ d) : Op d := vecMulVec v.ofLp (star v.ofLp)

/-- Orthogonal projector onto the first four vectors of an ordered eigenbasis. -/
def band (B : Frame d) : Op d := ∑ i, if i.val < 4 then pure (B i) else 0

def State (R : Op d) : Prop := R.PosSemidef ∧ R.trace = 1
def InBand (B : Frame d) (R : Op d) : Prop := State R ∧ band B * R = R
def mean (R A : Op d) : ℂ := (R * A).trace
def connected [Fintype ι] (R : Op (Spin ι)) (i j : ι) (a b : Axis) : ℂ :=
  mean R (σ i a * σ j b) - mean R (σ i a) * mean R (σ j b)

/-- Local operators commuting with every one-site Pauli matrix outside a cell ball of radius r. -/
def Local {L : ℕ} [NeZero L] (i : Site L) (r : ℕ) (O : Op (Space L)) : Prop :=
  ∀ j, r < separation i j → ∀ a, Commute O (σ j a)

def x (K : Triple) := K 0 / K 2
def y (K : Triple) := K 1 / K 2
def v (K : Triple) := (x K)^2 * (y K)^2 / 8
def j (K : Triple) (J : ℝ) := J / K 2
def b (K h : Triple) := h 2 / K 2
def u (K h : Triple) := (|h 0| + |h 1|) / K 2
def cost (K : Triple) (J : ℝ) (h : Triple) := |j K J| + |b K h| + (u K h)^2
def Region (ρ : ℝ) (K : Triple) : Prop :=
  0 < K 2 ∧ x K * y K ≠ 0 ∧ |x K| + |y K| ≤ ρ

/-- Finite-volume spectral and local stability of the four-state band, using operator norms. -/
def Stable (K : Triple) (J : ℝ) (h : Triple) (c C gap : ℝ) : Prop :=
  0 < gap ∧ ∃ (N : ℕ) (D : ℝ) (F : ℕ → ℝ), 0 < D ∧ (∀ r, 0 < F r) ∧
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → N ≤ L → Even L →
      let A := H K J h L
      E A 4 - E A 1 ≤ C * K 2 * (L : ℝ)^2 * Real.exp (-c * L) ∧
      gap ≤ E A 5 - E A 4 ∧
      (∃ B, Diagonalizes A B) ∧
      ∀ B, Diagonalizes A B →
        (∀ (r : ℕ) (i : Site L) (O : Op (Space L)), Local i r O →
          ∃ z : ℂ, ‖band B * O * band B - z • band B‖ ≤ F r * ‖O‖ * Real.exp (-c * L)) ∧
        ∀ R, InBand B R → ∀ i j a b,
          ‖connected R i j a b‖ ≤ D * Real.exp (-c * separation i j)

/-- Six-spin hexagonal plaquette operator built from the outward Pauli components around face r. -/
def hexagon {L : ℕ} [NeZero L] (r : Cell L) : Op (Space L) :=
  let x := r + (1,0)
  let y := r + (0,1)
  let z := r + ((1,0) + (0,1) : Cell L)
  (σ (r,false) 2 * (σ (x,true) 1 * σ (x,false) 0)) *
  (σ (z,true) 2 * (σ (y,false) 1 * σ (y,true) 0))

/-- Commuting reference Hamiltonian penalizing broken z-dimers and negative plaquette fluxes. -/
def penalty (L : ℕ) [NeZero L] (a b : ℝ) : Op (Space L) :=
  a • (∑ r : Cell L, (2 : ℂ)⁻¹ • (1 - σ (r,false) 2 * σ (r,true) 2)) +
  b • (∑ r : Cell L, (2 : ℂ)⁻¹ • (1 - hexagon r))

/-- Orthogonal projector onto the aligned z-dimer subspace before imposing flux constraints. -/
def locked (L : ℕ) [NeZero L] : Op (Space L) :=
  ((Finset.univ : Finset (Cell L)).toList.map fun r =>
    (2 : ℂ)⁻¹ • (1 + σ (r,false) 2 * σ (r,true) 2)).prod

/-- Exact compression of the microscopic Hamiltonian onto the aligned-dimer subspace, including the scalar shift. -/
def Hτ (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] : Op (Space L) :=
  let Z (r : Cell L) := σ (r,false) 2
  ∑ r : Cell L, (((J : ℂ) - K 2) • (1 : Op (Space L)) +
    (J : ℂ) • (Z r * Z (r+(1,0)) + Z r * Z (r+(0,1))) - (2 * (h 2 : ℂ)) • Z r)

/-- Sum of all singular values of a matrix, counted with algebraic multiplicity. -/
def sumSingular {d : Type} [Fintype d] [DecidableEq d] (A : Op d) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)
/-- Singular-value sum averaged independently over two boundary phase twists. -/
def twistEnergy {d : Type} [Fintype d] [DecidableEq d] (X Y : Op d) (x y : ℝ) : ℝ :=
  Real.circleAverage (fun w => Real.circleAverage (fun z =>
    sumSingular (1 + w • y • Y + z • x • X)) 0 1) 0 1

/-- Signed shift matrix on the dimer lattice, where true selects a minus sign. -/
def signedShift {L : ℕ} (e : Cell L) (u : Cell L → Bool) : Op (Cell L) :=
  Matrix.of fun r s => if s = r+e then (if u r then -1 else 1) else 0
def negativeFaces {L : ℕ} [NeZero L] (u w : Cell L → Bool) : ℕ :=
  ∑ r : Cell L, if (u r ^^ w (r+(1,0))) = (w r ^^ u (r+(0,1))) then 0 else 1

/-- Continuous finite-range path turning on the transverse bonds as the plaquette penalty turns off, then switching on J and h. -/
def interpolate (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] (t : ℝ) : Op (Space L) :=
  let s := min 1 (2*t)
  let a := max 0 (2*t-1)
  H ![s*K 0,s*K 1,K 2] (a*J) (a • h) L + ((1-s)*K 2) • penalty L 0 (v K)

end Kitaev
