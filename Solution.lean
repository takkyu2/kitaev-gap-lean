module

public import Kitaev.Stability

/-!
# Public results for the anisotropic honeycomb model

All fourteen theorems below are stated directly on the full microscopic spin-1/2 Hilbert
space on a periodic honeycomb torus. They establish a quantitative spectral gap along a
continuous gapped path, an asymptotic lower limit over even torus sizes, and explicit
finite-volume stability bounds.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

/-- Model faithfulness: lattice sizes, distinct bonds, Pauli algebra, Hermiticity,
ordered spectrum, and rank-four band states for arbitrary couplings. -/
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
      (∀ i k a b, ‖connected R i k a b‖ ≤ 2) := by
  have hA := H_hermitian L K J h
  refine ⟨card_sites L, card_space L, five_le_dim L hL, bond_injective L hL, bond_ne L,
    fun i a => ⟨σ_hermitian i a, σ_sq i a, σ_cyclic i a, norm_σ i a⟩,
    fun _ _ hik a b => σ_commute hik a b, hA, ?_,
    fun _ _ hk hkl hl => E_mono hA hk hkl hl, eigenbasis_exists hA, ?_, ?_⟩
  · simp [levels_eq hA]
  · exact fun B _ => ⟨band_hermitian B, band_sq B, band_rank B (five_le_dim L hL),
      band_nonempty B, band_pure B⟩
  · exact fun _ hR => ⟨norm_mean_le hR, connected_same hR, connected_bound hR⟩

/-- Nonvacuity of every anisotropic coupling region and existence of simultaneous
nonzero exchange and magnetic-field perturbations in every field direction. -/
theorem nonvacuity (ρ ε : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) (he : 0 < ε) :
    (∃ K, Region ρ K) ∧ ∀ K, Region ρ K →
      0 < K 2 * v K / 3 ∧ 0 < K 2 * min ((1-ρ)/2) (v K / 1200000) ∧
      ∀ d : Triple, d ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
        t ≠ 0 ∧ t • d ≠ 0 ∧ cost K t (t • d) / v K ≤ ε ∧
        cost K t (t • d) ≤ ε * v K := by
  exact ⟨region_nonempty hr, fun _ hk =>
    ⟨hk.gap_A_pos, hk.gap_E_pos hr', simultaneous hk he⟩⟩

/-- Every individual hexagonal plaquette operator is a Hermitian involution that
commutes with the Hamiltonian if and only if both J = 0 and h = 0. -/
theorem flux_conservation_iff (K : Triple) (J : ℝ) (h : Triple)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) (r : Cell L) :
    (hexagon r).IsHermitian ∧ hexagon r * hexagon r = 1 ∧
    (Commute (H K J h L) (hexagon r) ↔ J = 0 ∧ h = 0) := by
  have hW : hexagon r = W r := (W_hexagon hL r).symm
  rw [hW]
  exact ⟨(W_reflect _).herm, (W_reflect _).sq, flux_iff hL K J h r⟩

/-- Exact fourfold ground space, gap 2b, logical Pauli string operators, local
indistinguishability, and factorization for all density matrices in the lowest band. -/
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
        ∀ i j, 2 < separation i j → ∀ a b, connected R i j a b = 0 := by
  rw [penalty_eq hL]
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have he := reference_energies hL hl hp hb
  refine ⟨he.1, he.2.1, pair_level hL hl hb ha, eigenbasis_exists (reference_herm _ _ _), ?_⟩
  intro B hB
  refine ⟨band_rank B (five_le_dim L hL), band_nonempty B, ?_⟩
  have hP := (reference_isolated hL hl hp hb).identify (five_le_dim _ hL) hB
  rw [hP]
  refine ⟨?_, fun _ _ _ hk hx => code_scalar hl hL hk hx, spin_code_zero hL, ?_⟩
  · intro x y
    refine ⟨fun p => line hl p (rowMask y),fun p => line hl (p+1) (colMask x),?_⟩
    intro p
    have hlp := row_col hl p (p+1) (by simp) y x
    exact ⟨hlp.zr.herm,hlp.xr.herm,hlp.zr.sq,hlp.xr.sq,hlp.zp,hlp.xp,
      line_ref hl _ (closed_row y) _ _,line_ref hl _ (closed_col x) _ _,
      fun i a hi => local_row hl (local_spin i a) p (ringDist_pos hi),
      fun i a hi => local_col hl (local_spin i a) _ (ringDist_pos hi),
      fun q => ⟨same_row hl p q _,same_col hl _ _ _,string_relation hl p q x y⟩⟩
  rintro R ⟨hr,hr'⟩
  rw [hP] at hr'
  exact ⟨fun _ _ _ _ _ _ hk hd hx hy => code_clustering hL hl hr hr' hx hy hd hk,
    fun _ _ hd => code_connected hL hl hr hr' hd⟩

/-- Exact microscopic compression onto the 2^(L²)-dimensional aligned-dimer subspace
and the parity selection rule that eliminates linear transverse fields. -/
theorem dimer_reduction (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    let P := locked L
    P.IsHermitian ∧ P * P = P ∧ P.rank = 2^(L^2) ∧
    (∀ K J h, P * H K J h L * P = Hτ K J h L * P) ∧
    ∃ S : Op (Space L), S.IsHermitian ∧ S*S = 1 ∧ S * P = P ∧
      (∀ K J h, S * H K J h L = H K J ![-h 0,-h 1,h 2] L * S) ∧
      ∀ U : Op (Space L), Commute S U →
        ∀ i : Site L, ∀ a : Axis, a ≠ 2 → P * (Uᴴ * σ i a * U) * P = 0 := by
  have hp := aligned_proj L
  refine ⟨hp.isSelfAdjoint, hp.isIdempotentElem.eq, aligned_rank L, pin_H hL, parity L,
    (parity_reflect _).herm, (parity_reflect _).sq, parity_aligned L, parity_H, ?_⟩
  intro U hu i a ha
  exact parity_kill hu (by simpa [ha] using parity_spin i a)

/-- Quantitative lower bound on the phase-averaged flux penalty per negative plaquette
for arbitrary signed shift configurations without fixing a preferred flux sector. -/
theorem signed_flux_cost (L : ℕ) [NeZero L] (u w : Cell L → Bool)
    (x y : ℝ) (ht : |x| + |y| < 1) :
    let X := signedShift (1,0) u
    let Y := signedShift (0,1) w
    let D := twistEnergy (1 : Op (Cell L)) 1 x y - twistEnergy X Y x y
    let v := x^2*y^2/8
    X ∈ unitary (Op (Cell L)) ∧ Y ∈ unitary (Op (Cell L)) ∧
    (negativeFaces u w = 0 → D = 0) ∧
    v/625 * negativeFaces u w ≤ D ∧
    (|x| + |y| ≤ 2/3 → 7*v/40 * negativeFaces u w ≤ D) := by
  have hX := FluxBound.shift_unit ex u
  have hY := FluxBound.shift_unit ey w
  refine ⟨hX,hY,?_,?_,?_⟩
  · intro hn
    exact sub_eq_zero.mpr (FluxBound.flat_exact hX hY ht
      ((FluxBound.comm2_zero _ _).mp (by rw [FluxBound.shift_comm, hn]; simp))).symm
  · have h := FluxBound.general_cost hX hY ht
    rw [FluxBound.shift_comm] at h
    exact le_trans (le_of_eq (by ring)) h
  intro hs
  have h := FluxBound.strong_cost hX hY hs
  rw [FluxBound.shift_comm] at h
  exact le_trans (le_of_eq (by ring)) h

/-- Explicit finite-volume splitting and spectral gap estimates for the unperturbed
anisotropic Kitaev model on even tori with L ≥ 6. -/
theorem kitaev_finite (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Triple), Region ρ K →
      ∀ (L : ℕ) [NeZero L], 6 ≤ L → Even L →
        let A := H K 0 0 L
        let r := 8 * K 2 * (L : ℝ)^2 * Real.exp (-c*L)
        let b := if |x K| + |y K| ≤ 2/3 then 7 * v K / 40 else v K / 625
        E A 4 - E A 1 ≤ r ∧
        K 2 * min (2*(1-ρ)) (2*b) - r ≤ E A 5 - E A 4 := by
  exact ⟨Winding.exponent ρ, Winding.exponent_pos hr.le hr',
    fun K hk L _ hL hl => Paths.free_estimate hk hr' hL hl⟩

/-- Full finite-volume spectral and local stability of the unperturbed anisotropic
Kitaev model for every ordered eigenbasis and every band density matrix. -/
theorem kitaev_stability (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ K, Region ρ K →
      let b := if |x K| + |y K| ≤ 2/3 then 7 * v K / 40 else v K / 625
      ∀ g : ℝ, 0 < g → g < K 2 * min (2*(1-ρ)) (2*b) → Stable K 0 0 c 1 g := by
  exact Paths.unperturbed hr.le hr'

/-- Main quantitative stability theorem: an even-volume gap lower limit, local stability
for every 0 < g < m, and a path-uniform exponential error with a common onset size. -/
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
            E (A t) 4 - E (A t) 1 ≤ r ∧ max g (m-r) ≤ E (A t) 5 - E (A t) 4 := by
  obtain ⟨P,U,hu,hc⟩ := Patch.control_exists hr hr'
  obtain ⟨ε,he,hw⟩ := Bridge.choose_field P.fit.room.pos (Bridge.fieldCost_ge hu)
  refine ⟨ε,P.rate/8,he,div_pos P.rate_pos (by norm_num),?_⟩
  intro K J h hk hs
  have ha := hw K J h (Bridge.v_small hk hr') hs
  have hp := (Bridge.rounded_general hk hr').1.trans (Bridge.rounded_general hk hr').2
  have hst : ∀ g, 0 < g → g < Bridge.margin ρ K → Stable K J h (P.rate/8) 1 g :=
    fun _ hg hm => hc.stable hu hk ha hg hm
  dsimp only
  have hmarg : 99/50 * K 2 * min (1-ρ)
      (if |x K| + |y K| ≤ 2/3 then 7 * v K / 40 else v K / 625) = Bridge.margin ρ K :=
    (Bridge.margin_eq ρ K).symm
  rw [hmarg]
  refine ⟨hp,Bridge.even_liminf hp hst,?_⟩
  intro g hg hm
  obtain ⟨N,hN⟩ := Interpolation.uniform hc hu hk ha hg hm
  refine ⟨hst g hg hm,N,?_⟩
  intro L _ hL hn hl
  exact ⟨Interpolation.interpolate_cont ..,Interpolation.interpolate_zero K J h hL,
    Interpolation.interpolate_one ..,hN L hL hn hl⟩

/-- Strengthened finite-volume stability in the strongly anisotropic region
|x| + |y| ≤ 2/3, with explicit gap lower bound 173 K_z v / 500 (strictly below 693 K_z v / 2000). -/
theorem theorem_A_strong :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ K J h, Region (2/3) K → cost K J h / v K ≤ ε →
      Stable K J h c 1 (173/500 * K 2 * v K) := by
  obtain ⟨ε,c,he,hc,h⟩ := quantitative_stability (2/3) (by norm_num) (by norm_num)
  refine ⟨ε,c,he,hc,?_⟩
  intro K J B hk hb
  obtain ⟨hg,hm⟩ := Bridge.rounded_strong hk
  rw [Bridge.margin_eq] at hm
  exact ((h K J B hk ((div_le_iff₀ hk.v_pos).mp hb)).2.2 _ hg hm).1

/-- Strengthened finite-volume stability on every fixed subregion |x| + |y| ≤ ρ < 1,
with explicit gap lower bound K_z min(1 - ρ, v / 320). -/
theorem theorem_E_strong (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
      Stable K J h c 1 (K 2 * min (1-ρ) (v K / 320)) := by
  obtain ⟨ε,c,he,hc,h⟩ := quantitative_stability ρ hr hr'
  refine ⟨ε,c,he,hc,?_⟩
  intro K J B hk hb
  obtain ⟨hg,hm⟩ := Bridge.rounded_general hk hr'
  rw [Bridge.margin_eq] at hm
  exact ((h K J B hk hb).2.2 _ hg hm).1

/-- Strong-anisotropy stability with coupling-independent constants and explicit
gap lower bound K_z v / 3. -/
theorem theorem_A :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      ∀ K J h, Region (2/3) K → cost K J h / v K ≤ ε →
        Stable K J h c C (K 2 * v K / 3) := by
  obtain ⟨ε,c,he,hc,h⟩ := Patch.stability (ρ := 2/3) (by norm_num) (by norm_num)
  refine ⟨ε,c,1,he,hc,zero_lt_one,?_⟩
  intro K J B hk hb
  exact h K J B hk ((div_le_iff₀ hk.v_pos).mp hb) _
    (div_pos (mul_pos hk.1 hk.v_pos) (by norm_num)) (Bridge.strong hk)

/-- Uniform stability on every fixed subregion |x| + |y| ≤ ρ < 1 with explicit
gap lower bound K_z min((1 - ρ) / 2, v / 1200000). -/
theorem theorem_E (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
        Stable K J h c C (K 2 * min ((1-ρ)/2) (v K / 1200000)) := by
  obtain ⟨ε,c,he,hc,h⟩ := Patch.stability hr hr'
  refine ⟨ε,c,1,he,hc,zero_lt_one,?_⟩
  intro K J B hk hb
  exact h K J B hk hb _
    (mul_pos hk.1 (lt_min (by linarith) (div_pos hk.v_pos (by norm_num)))) (Bridge.general hk hr')

/-- Continuous finite-range gapped path from the commuting reference model to the
microscopic Hamiltonian with a common onset size along the entire interpolation. -/
theorem topological_path (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
        let g := if ρ ≤ 2/3 then K 2 * v K / 3 else K 2 * min ((1-ρ)/2) (v K/1200000)
        0 < g ∧ ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → N ≤ L → Even L →
          let A := interpolate K J h L
          Continuous A ∧ A 0 = K 2 • (penalty L 2 (v K) - (L:ℝ)^2 • 1) ∧
          A 1 = H K J h L ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
            (A t).IsHermitian ∧ E (A t) 4 - E (A t) 1 ≤ K 2 * (L:ℝ)^2 * Real.exp (-c*L) ∧
            g ≤ E (A t) 5 - E (A t) 4 := by
  obtain ⟨ε,c,he,hc,h⟩ := quantitative_stability ρ hr hr'
  refine ⟨ε,c,he,hc,?_⟩
  intro K J B hk hb
  obtain ⟨hg,hm⟩ := Interpolation.target_bounds hk hr'
  rw [Bridge.margin_eq] at hm
  obtain ⟨N,hN⟩ := ((h K J B hk hb).2.2 _ hg hm).2
  refine ⟨hg,N,?_⟩
  intro L _ hL hn hl
  obtain ⟨ha,h₀,h₁,ht⟩ := hN L hL hn hl
  refine ⟨ha,h₀,h₁,?_⟩
  intro t hs
  obtain ⟨hh,hw,hg'⟩ := ht t hs
  have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  exact ⟨hh,hw.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hk.1.le (one_le_pow₀ h1)) (Real.exp_pos _).le),
    (le_max_left _ _).trans hg'⟩

end Kitaev
