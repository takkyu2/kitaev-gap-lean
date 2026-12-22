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

/-- Model faithfulness: lattice sizes, distinct bonds, Pauli algebra, Hermiticity, ordered spectrum, and rank-four band states. -/
theorem model_faithfulness (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    Fintype.card (Site L) = 2 * L^2 ∧ Fintype.card (Space L) = 2^(2 * L^2) ∧
    5 ≤ Fintype.card (Space L) ∧
    Function.Injective (fun t : Cell L × Axis => bond L t.1 t.2) ∧
    (∀ r a, (bond L r a).1 ≠ (bond L r a).2) ∧
    (∀ (i : Site L) (a : Axis), (σ i a).IsHermitian ∧ σ i a * σ i a = 1 ∧
      σ i a * σ i (a+1) = Complex.I • σ i (a+2) ∧ ‖σ i a‖ = 1) ∧
    (∀ i k : Site L, i ≠ k → ∀ a b, Commute (σ i a) (σ k b)) ∧
    let A := H K J h L
    A.IsHermitian ∧ (levels A).length = Fintype.card (Space L) ∧
    (∀ k l, 1 ≤ k → k ≤ l → l ≤ Fintype.card (Space L) → E A k ≤ E A l) ∧
    (∃ B, Diagonalizes A B) ∧
    (∀ B, Diagonalizes A B → (band B).IsHermitian ∧ band B * band B = band B ∧
      (band B).rank = 4 ∧ (∃ R, InBand B R) ∧
      (∀ i : Fin (Fintype.card (Space L)), i.val < 4 → InBand B (pure (B i)))) ∧
    ∀ R : Op (Space L), State R →
      (∀ O, ‖mean R O‖ ≤ ‖O‖) ∧
      (∀ i a, connected R i i a a = 1 - mean R (σ i a) ^ 2) ∧
      (∀ i k a b, ‖connected R i k a b‖ ≤ 2) := by sorry

/-- Nonvacuity of the anisotropic coupling region and existence of simultaneous nonzero J and h in every field direction. -/
theorem nonvacuity (ρ ε : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) (he : 0 < ε) :
    (∃ K, Region ρ K) ∧ ∀ K, Region ρ K →
      0 < K 2 * v K / 3 ∧ 0 < K 2 * min ((1-ρ)/2) (v K / 1200000) ∧
      ∀ d : Triple, d ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
        t ≠ 0 ∧ t • d ≠ 0 ∧ cost K t (t • d) / v K ≤ ε ∧
        cost K t (t • d) ≤ ε * v K := by sorry

/-- Every individual hexagonal plaquette operator is a Hermitian involution that commutes with H if and only if J = 0 and h = 0. -/
theorem flux_conservation_iff (K : Triple) (J : ℝ) (h : Triple)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) (r : Cell L) :
    (hexagon r).IsHermitian ∧ hexagon r * hexagon r = 1 ∧
    (Commute (H K J h L) (hexagon r) ↔ J = 0 ∧ h = 0) := by sorry

/-- Exact fourfold ground space, gap 2b, logical Pauli string operators, local indistinguishability, and clustering for the reference model. -/
theorem reference_band (L : ℕ) [NeZero L] (hL : 2 ≤ L) (hl : Even L)
    (a b : ℝ) (hb : 0 < b) (ha : 2*b ≤ a) :
    let A := penalty L a b
    E A 1 = 0 ∧ E A 4 = 0 ∧ E A 5 = 2*b ∧ (∃ B, Diagonalizes A B) ∧
    ∀ B, Diagonalizes A B →
      (band B).rank = 4 ∧ (∃ R, InBand B R) ∧
      (∀ x y : ZMod L, ∃ Z X : ZMod 2 → Op (Space L), ∀ p,
        (Z p).IsHermitian ∧ (X p).IsHermitian ∧ Z p * Z p = 1 ∧ X p * X p = 1 ∧
        Commute (Z p) (band B) ∧ Commute (X p) (band B) ∧
        Commute (Z p) A ∧ Commute (X p) A ∧
        (∀ (i : Site L) a, i.1.2 ≠ y → Commute (σ i a) (Z p)) ∧
        (∀ (i : Site L) a, i.1.1 ≠ x → Commute (σ i a) (X p)) ∧
        ∀ q, Commute (Z p) (Z q) ∧ Commute (X p) (X q) ∧
          Z p * X q = if p = q then -(X q * Z p) else X q * Z p) ∧
      (∀ i k O, 2*k+3 ≤ L → Local i k O → ∃ z : ℂ, band B * O * band B = z • band B) ∧
      (∀ i a, band B * σ i a * band B = 0) ∧
      ∀ R, InBand B R →
        (∀ i k X j m Y, 2*k+3 ≤ L → k+m+2 < separation i j →
          Local i k X → Local j m Y → mean R (X*Y) = mean R X * mean R Y) ∧
        ∀ i j, 2 < separation i j → ∀ a b, connected R i j a b = 0 := by sorry

/-- Exact compression of H onto the 2^(L²)-dimensional aligned-dimer subspace and parity selection rule for transverse fields. -/
theorem dimer_reduction (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    let P := locked L
    P.IsHermitian ∧ P * P = P ∧ P.rank = 2^(L^2) ∧
    (∀ K J h, P * H K J h L * P = Hτ K J h L * P) ∧
    ∃ S : Op (Space L), S.IsHermitian ∧ S*S = 1 ∧ S * P = P ∧
      (∀ K J h, S * H K J h L = H K J ![-h 0,-h 1,h 2] L * S) ∧
      ∀ U : Op (Space L), Commute S U →
        ∀ i : Site L, ∀ a : Axis, a ≠ 2 → P * (Uᴴ * σ i a * U) * P = 0 := by sorry

/-- Quantitative lower bound on the phase-averaged flux energy per negative plaquette for arbitrary signed shifts. -/
theorem signed_flux_cost (L : ℕ) [NeZero L] (u w : Cell L → Bool)
    (x y : ℝ) (ht : |x| + |y| < 1) :
    let X := signedShift (1,0) u
    let Y := signedShift (0,1) w
    let D := twistEnergy (1 : Op (Cell L)) 1 x y - twistEnergy X Y x y
    let v := x^2*y^2/8
    X ∈ unitary (Op (Cell L)) ∧ Y ∈ unitary (Op (Cell L)) ∧
    (negativeFaces u w = 0 → D = 0) ∧
    v/625 * negativeFaces u w ≤ D ∧
    (|x| + |y| ≤ 2/3 → 7*v/40 * negativeFaces u w ≤ D) := by sorry

/-- Explicit finite-volume splitting and spectral gap estimates for the unperturbed anisotropic Kitaev model. -/
theorem kitaev_finite (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Triple), Region ρ K →
      ∀ (L : ℕ) [NeZero L], 6 ≤ L → Even L →
        let A := H K 0 0 L
        let r := 8 * K 2 * (L : ℝ)^2 * Real.exp (-c*L)
        let b := if |x K| + |y K| ≤ 2/3 then 7 * v K / 40 else v K / 625
        E A 4 - E A 1 ≤ r ∧
        K 2 * min (2*(1-ρ)) (2*b) - r ≤ E A 5 - E A 4 := by sorry

/-- Full finite-volume spectral and local stability of the unperturbed anisotropic Kitaev model. -/
theorem kitaev_stability (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ K, Region ρ K →
      let b := if |x K| + |y K| ≤ 2/3 then 7 * v K / 40 else v K / 625
      ∀ g : ℝ, 0 < g → g < K 2 * min (2*(1-ρ)) (2*b) → Stable K 0 0 c 1 g := by sorry

/-- Main quantitative stability theorem: an even-volume gap lower limit, local stability,
and a path-uniform exponential error with a common onset size for each g below m. -/
theorem quantitative_stability (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
      let τ := if |x K| + |y K| ≤ 2/3 then 7 * v K / 40 else v K / 625
      let m := 99/50 * K 2 * min (1-ρ) τ
      0 < m ∧
      (m : EReal) ≤ Filter.liminf (fun n : ℕ =>
        let A := H K J h (2*(n+1))
        ((E A 5 - E A 4 : ℝ) : EReal)) Filter.atTop ∧
      ∀ g, 0 < g → g < m → Stable K J h c 1 g ∧
        ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → N ≤ L → Even L →
          let A := interpolate K J h L
          let r := K 2 * Real.exp (-c*L)
          Continuous A ∧ A 0 = K 2 • (penalty L 2 (v K) - (L:ℝ)^2 • 1) ∧
          A 1 = H K J h L ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, (A t).IsHermitian ∧
            E (A t) 4 - E (A t) 1 ≤ r ∧ max g (m-r) ≤ E (A t) 5 - E (A t) 4 := by sorry

/-- Strengthened finite-volume stability in the strongly anisotropic region |x| + |y| ≤ 2/3, with gap lower bound 173 K_z v / 500. -/
theorem theorem_A_strong :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ K J h, Region (2/3) K → cost K J h / v K ≤ ε →
      Stable K J h c 1 (173/500 * K 2 * v K) := by sorry

/-- Strengthened finite-volume stability on every fixed subregion |x| + |y| ≤ ρ < 1, with gap lower bound K_z min(1 - ρ, v / 320). -/
theorem theorem_E_strong (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
      Stable K J h c 1 (K 2 * min (1-ρ) (v K / 320)) := by sorry

/-- Strong-anisotropy stability with coupling-independent constants and explicit gap lower bound K_z v / 3. -/
theorem theorem_A :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      ∀ K J h, Region (2/3) K → cost K J h / v K ≤ ε →
        Stable K J h c C (K 2 * v K / 3) := by sorry

/-- Uniform stability on every fixed subregion |x| + |y| ≤ ρ < 1 with explicit gap lower bound K_z min((1 - ρ) / 2, v / 1200000). -/
theorem theorem_E (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
        Stable K J h c C (K 2 * min ((1-ρ)/2) (v K / 1200000)) := by sorry

/-- Continuous finite-range gapped path from the commuting reference model to the full microscopic Hamiltonian with a common onset size. -/
theorem topological_path (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
        let g := if ρ ≤ 2/3 then K 2 * v K / 3 else K 2 * min ((1-ρ)/2) (v K/1200000)
        0 < g ∧ ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → N ≤ L → Even L →
          let A := interpolate K J h L
          Continuous A ∧ A 0 = K 2 • (penalty L 2 (v K) - (L:ℝ)^2 • 1) ∧
          A 1 = H K J h L ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
            (A t).IsHermitian ∧ E (A t) 4 - E (A t) 1 ≤ K 2 * (L:ℝ)^2 * Real.exp (-c*L) ∧
            g ≤ E (A t) 5 - E (A t) 4 := by sorry

end Kitaev
