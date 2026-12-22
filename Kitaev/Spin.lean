module

public import Kitaev.Model

/-!
# Pauli matrices and physical fluxes

Working in the computational spin basis, this module counts cells and bonds, orders the
characteristic-polynomial roots into eigenvalues, constructs four-state band density
matrices, and uses trace orthogonality to show that neither exchange nor a magnetic field
preserves any individual hexagonal plaquette flux.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Basic

variable {ι : Type} [DecidableEq ι]

section Spins

@[simp] theorem turn_self (i : ι) (a : Axis) (s : Spin ι) :
    turn i a s i = if a = 2 then s i else !(s i) := by
  by_cases h : a = 2 <;> simp [turn, h]

@[simp] theorem turn_other {i k : ι} (hik : k ≠ i) (a : Axis) (s : Spin ι) :
    turn i a s k = s k := by
  by_cases ha : a = 2 <;> simp [turn, ha, hik]

@[simp] theorem turn_turn (i : ι) (a : Axis) (s : Spin ι) :
    turn i a (turn i a s) = s := by
  funext k
  by_cases hk : k = i
  · subst k
    by_cases h : a = 2 <;> simp [h]
  · simp [hk]

theorem turn_swap {i k : ι} (hik : i ≠ k) (a b : Axis) (s : Spin ι) :
    turn i a (turn k b s) = turn k b (turn i a s) := by
  funext l
  by_cases hl : l = i
  · subst l
    simp [hik]
  by_cases hm : l = k
  · subst l
    simp [hik.symm]
  simp [hl, hm]

@[simp] theorem phase_turn (i : ι) (a : Axis) (s : Spin ι) :
    phase a (turn i a s i) = star (phase a (s i)) := by
  rw [turn_self]
  fin_cases a <;> cases s i <;> simp [phase, ← starRingEnd_apply]

@[simp] theorem phase_product (a : Axis) (b : Bool) :
    star (phase a b) * phase a b = 1 := by
  fin_cases a <;> cases b <;> simp [phase, ← starRingEnd_apply]

variable [Fintype ι]

theorem σ_apply (i : ι) (a : Axis) (t s : Spin ι) :
    σ i a t s = if t = turn i a s then phase a (s i) else 0 := rfl

theorem σ_hermitian (i : ι) (a : Axis) : (σ i a).IsHermitian := by
  unfold IsHermitian
  ext s t
  rw [conjTranspose_apply, σ_apply, σ_apply]
  by_cases h : s = turn i a t
  · subst s
    simp only [turn_turn, phase_turn, star_star, ite_true]
  have h' : t ≠ turn i a s := fun e => h (by rw [e, turn_turn])
  simp [h, h']

theorem mul_σ_apply (A : Op (Spin ι)) (i : ι) (a : Axis) (s t : Spin ι) :
    (A * σ i a) s t = A s (turn i a t) * phase a (t i) := by
  simp [Matrix.mul_apply, σ_apply]

theorem σ_sq (i : ι) (a : Axis) : σ i a * σ i a = 1 := by
  ext s t
  rw [mul_σ_apply, σ_apply, turn_turn, Matrix.one_apply]
  split <;> simp only [phase_turn, phase_product, zero_mul]

theorem σ_commute {i k : ι} (hik : i ≠ k) (a b : Axis) : Commute (σ i a) (σ k b) := by
  change σ i a * σ k b = σ k b * σ i a
  ext s t
  rw [mul_σ_apply, mul_σ_apply, σ_apply, σ_apply, turn_swap hik,
    turn_other hik, turn_other hik.symm]
  split <;> simp [mul_comm]

theorem σ_unitary (i : ι) (a : Axis) : σ i a ∈ unitary (Op (Spin ι)) := by
  have h : star (σ i a) = σ i a := σ_hermitian i a
  exact ⟨by rw [h, σ_sq], by rw [h, σ_sq]⟩

@[simp] theorem norm_σ (i : ι) (a : Axis) : ‖σ i a‖ = 1 :=
  CStarRing.norm_of_mem_unitary (σ_unitary i a)

theorem pair_hermitian {e : ι × ι} (h : e.1 ≠ e.2) (a : Axis) :
    (pair e a).IsHermitian := by
  unfold IsHermitian pair
  rw [conjTranspose_mul, (σ_hermitian _ _).eq, (σ_hermitian _ _).eq]
  exact (σ_commute h a a).eq.symm

end Spins

section Geometry

variable (L : ℕ) [NeZero L]

theorem card_sites : Fintype.card (Site L) = 2 * L^2 := by
  simp [Site, Cell, Fintype.card_prod, ZMod.card, sq, mul_comm]

theorem card_space : Fintype.card (Space L) = 2 ^ (2 * L^2) := by
  change Fintype.card (Site L → Bool) = _
  rw [Fintype.card_fun, Fintype.card_bool, card_sites]

theorem five_le_dim (h : 2 ≤ L) : 5 ≤ Fintype.card (Space L) := by
  rw [card_space]
  have h₁ : 3 ≤ 2 * L ^ 2 := by nlinarith
  exact (show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) h₁)

omit [NeZero L] in
theorem bond_ne (r : Cell L) (a : Axis) : (bond L r a).1 ≠ (bond L r a).2 := by
  simp [bond]

omit [NeZero L] in
theorem bond_injective (hL : 2 ≤ L) :
    Function.Injective (fun t : Cell L × Axis => bond L t.1 t.2) := by
  let _ : Fact (1 < L) := ⟨hL⟩
  rintro ⟨r,a⟩ ⟨s,b⟩ h
  simp [bond] at h
  obtain ⟨rfl,h⟩ := h
  have he := add_left_cancel h
  fin_cases a <;> fin_cases b <;> simp_all [Axis]

theorem H_hermitian (K : Triple) (J : ℝ) (h : Triple) : (H K J h L).IsHermitian := by
  have hp (r : Cell L) (a b : Axis) : (pair (bond L r a) b)ᴴ = pair (bond L r a) b :=
    (pair_hermitian (bond_ne L r a) b).eq
  have hs (i : Site L) (a : Axis) : (σ i a)ᴴ = σ i a := (σ_hermitian i a).eq
  simp [IsHermitian, H, conjTranspose_sum, conjTranspose_smul, hp, hs]

end Geometry

section Spectral
variable {d : Type} [Fintype d] [DecidableEq d] {A : Op d}

theorem levels_eq (hA : A.IsHermitian) :
    levels A = (List.ofFn hA.eigenvalues₀).reverse := by
  unfold levels
  exact congrArg List.reverse hA.sort_roots_charpoly_eq_eigenvalues₀

theorem E_eq (hA : A.IsHermitian) (i : Fin (Fintype.card d)) :
    E A (i.val + 1) = hA.eigenvalues₀ i.rev := by
  unfold E
  rw [levels_eq hA, Nat.add_sub_cancel, List.getElem?_reverse' (j := i.rev.val)
    (by rw [List.length_ofFn]; simp [Fin.val_rev]; omega), List.getElem?_ofFn, dite_eq_left i.rev.isLt]
  rfl

theorem E_mono (hA : A.IsHermitian) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (hl : l ≤ Fintype.card d) : E A k ≤ E A l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [E_eq hA ⟨k, by omega⟩, E_eq hA ⟨l, by omega⟩]
  exact hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr (by simp; omega))

theorem eigenbasis_exists (hA : A.IsHermitian) : ∃ B, Diagonalizes A B := by
  let hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hdim : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  refine ⟨(hs.eigenvectorBasis hdim).reindex Fin.revPerm, ?_⟩
  intro i
  rw [OrthonormalBasis.reindex_apply, E_eq hA]
  exact congrArg WithLp.ofLp (hs.apply_eigenvectorBasis hdim i.rev)

end Spectral

section Projection

variable {d : Type} [Fintype d] [DecidableEq d] {A : Op d}

omit [Fintype d] [DecidableEq d] in
theorem pure_hermitian (z : EuclideanSpace ℂ d) : (pure z).IsHermitian := by
  simp [IsHermitian, pure, conjTranspose_vecMulVec]

omit [DecidableEq d] in
theorem pure_trace (z : EuclideanSpace ℂ d) : (pure z).trace = (‖z‖ : ℂ) ^ 2 := by
  rw [pure, trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact inner_self_eq_norm_sq_to_K z

omit [DecidableEq d] in
theorem pure_state (z : EuclideanSpace ℂ d) (hz : ‖z‖ = 1) : State (pure z) :=
  ⟨posSemidef_vecMulVec_self_star _, by rw [pure_trace, hz]; simp⟩

omit [DecidableEq d] in
theorem pure_action (v w : EuclideanSpace ℂ d) :
    pure v *ᵥ w.ofLp = inner ℂ v w • v.ofLp := by
  rw [pure, vecMulVec_mulVec, dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct]
  funext i
  exact mul_comm _ _

omit [DecidableEq d] in
theorem pure_action_frame {α : Type} [Fintype α] [DecidableEq α]
    (B : OrthonormalBasis α ℂ (EuclideanSpace ℂ d)) (i k : α) :
    pure (B i) *ᵥ (B k).ofLp = if i = k then (B k).ofLp else 0 := by
  rw [pure_action, orthonormal_iff_ite.mp B.orthonormal]
  split <;> simp_all

theorem frame_ext {α : Type} [Fintype α] (B : OrthonormalBasis α ℂ (EuclideanSpace ℂ d))
    {X Y : Op d} (h : ∀ i, X *ᵥ (B i).ofLp = Y *ᵥ (B i).ofLp) : X = Y := by
  apply Matrix.toEuclideanLin.injective
  apply B.toBasis.ext
  intro i
  exact WithLp.ofLp_injective 2 (h i)

theorem sum_pure {α : Type} [Fintype α] (B : OrthonormalBasis α ℂ (EuclideanSpace ℂ d)) :
    ∑ i, pure (B i) = 1 := by
  classical
  apply frame_ext B
  intro k
  simp [Matrix.sum_mulVec, pure_action_frame]

omit [DecidableEq d] in
theorem band_hermitian (B : Frame d) : (band B).IsHermitian := by
  unfold IsHermitian band
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact (pure_hermitian _).eq
  · exact conjTranspose_zero

omit [DecidableEq d] in
theorem band_action (B : Frame d) (k : Fin (Fintype.card d)) :
    band B *ᵥ (B k).ofLp = if k.val < 4 then (B k).ofLp else 0 := by
  rw [band, Matrix.sum_mulVec, Finset.sum_eq_single k]
  · split <;> simp [pure_action_frame]
  · intro i _ hik
    split <;> simp [pure_action_frame, hik]
  · simp

theorem band_sq (B : Frame d) : band B * band B = band B := by
  apply frame_ext B
  intro i
  rw [← Matrix.mulVec_mulVec, band_action]
  split <;> simp_all [band_action]

omit [DecidableEq d] in
theorem band_pure (B : Frame d) (i : Fin (Fintype.card d)) (hi : i.val < 4) :
    InBand B (pure (B i)) := by
  refine ⟨pure_state _ (B.orthonormal.1 i), ?_⟩
  rw [pure, mul_vecMulVec, band_action, ite_eq_left hi]

omit [DecidableEq d] in
theorem band_nonempty (B : Frame d) [Nonempty d] : ∃ R, InBand B R :=
  ⟨_, band_pure B ⟨0, Fintype.card_pos⟩ (show 0 < 4 by decide)⟩

theorem trace_projector (h : A.IsHermitian) (hs : A * A = A) :
    A.trace = (A.rank : ℂ) := by
  classical
  rw [h.trace_eq_sum_eigenvalues, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  split
  next hi =>
    have he := congrArg (fun M : Op d => M *ᵥ (h.eigenvectorBasis i).ofLp) hs
    simp only [← Matrix.mulVec_mulVec, h.mulVec_eigenvectorBasis, Matrix.mulVec_smul,
      smul_smul] at he
    have hn : (h.eigenvectorBasis i).ofLp ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
    have he' := smul_left_injective ℝ hn he
    rw [mul_right_cancel₀ hi (he'.trans (one_mul _).symm), RCLike.ofReal_one]
  next hi => simp [not_ne_iff.mp hi]

theorem band_rank (B : Frame d) (h : 5 ≤ Fintype.card d) : (band B).rank = 4 := by
  have htr := trace_projector (band_hermitian B) (band_sq B)
  have hF : Finset.univ.filter (fun i : Fin (Fintype.card d) => i.val < 4) =
      Finset.Iio (⟨4,h⟩ : Fin (Fintype.card d)) := by
    ext i
    simp [Fin.lt_def]
  have te : (band B).trace = (4 : ℂ) := by
    rw [band, Matrix.trace_sum]
    simp only [apply_ite Matrix.trace, pure_trace, B.orthonormal.1, Complex.ofReal_one,
      one_pow, trace_zero, Finset.sum_boole, hF, Fin.card_Iio]
    norm_num
  exact_mod_cast htr.symm.trans te

end Projection

section States
variable {d : Type} [Fintype d] {R : Op d}

theorem mean_pure [DecidableEq d] (v : EuclideanSpace ℂ d) (A : Op d) :
    mean (pure v) A = inner ℂ v (toEuclideanLin A v) := by
  rw [mean, trace_mul_comm, pure, mul_vecMulVec, trace_vecMulVec,
    EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem mean_one [DecidableEq d] (h : State R) : mean R 1 = 1 := by
  rw [mean, mul_one, h.2]

theorem mean_sub (R X Y : Op d) : mean R (X - Y) = mean R X - mean R Y := by
  simp [mean, mul_sub]

theorem mean_smul (R X : Op d) (z : ℂ) : mean R (z • X) = z * mean R X := by
  simp [mean, Matrix.mul_smul]

theorem mean_conjTranspose (h : State R) (A : Op d) :
    mean R Aᴴ = star (mean R A) := by
  rw [mean, mean, ← trace_conjTranspose, conjTranspose_mul,
    h.1.isHermitian.eq, trace_mul_comm]

theorem State.compress (h : State R) {P : Op d} (hp : P.IsHermitian) (hPR : P * R = R)
    (A : Op d) : mean R (P * A * P) = mean R A := by
  have hr : R * P = R := by
    simpa only [conjTranspose_mul, hp.eq, h.1.isHermitian.eq] using congrArg conjTranspose hPR
  rw [mean, ← mul_assoc, ← mul_assoc, hr, trace_mul_cycle, hPR]
  rfl

theorem norm_mean_pure_le [DecidableEq d] (v : EuclideanSpace ℂ d) (hv : ‖v‖ = 1) (A : Op d) :
    ‖mean (pure v) A‖ ≤ ‖A‖ := by
  rw [mean_pure]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hv, one_mul]
  have ht := Matrix.l2_opNorm_mulVec A v
  rw [hv, mul_one] at ht
  exact ht

theorem norm_mean_le [DecidableEq d] (h : State R) (A : Op d) :
    ‖mean R A‖ ≤ ‖A‖ := by
  let hR := h.1.isHermitian
  let B := hR.eigenvectorBasis
  have hs : ∑ i, hR.eigenvalues i = 1 := by
    have htr := hR.trace_eq_sum_eigenvalues.symm.trans h.2
    simpa using congrArg Complex.re htr
  have he : ∀ i, R * pure (B i) = (hR.eigenvalues i : ℂ) • pure (B i) := by
    intro i
    unfold pure B
    rw [mul_vecMulVec, hR.mulVec_eigenvectorBasis]
    ext s t
    simp [vecMulVec, Complex.real_smul, mul_assoc]
  have hm : mean R A = ∑ i, (hR.eigenvalues i : ℂ) * mean (pure (B i)) A := by
    calc
      _ = mean (R * ∑ i, pure (B i)) A := by rw [sum_pure, mul_one]
      _ = _ := by simp [mean, Finset.mul_sum, he, Finset.sum_mul, trace_sum]
  rw [hm]
  calc
    _ ≤ ∑ i, hR.eigenvalues i * ‖A‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hn : 0 ≤ hR.eigenvalues i := h.1.eigenvalues_nonneg i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (norm_mean_pure_le _ (B.orthonormal.1 i) _) hn
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem connected_bound [Fintype ι] {S : Op (Spin ι)} (h : State S) (i k : ι) (a b : Axis) :
    ‖connected S i k a b‖ ≤ 2 := by
  unfold connected
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h₁ := (norm_mean_le h _).trans (norm_mul_le (σ i a) (σ k b))
  have h₂ := mul_le_mul (norm_mean_le h (σ i a)) (norm_mean_le h (σ k b))
    (norm_nonneg _) (norm_nonneg _)
  simpa using (add_le_add h₁ h₂).trans (by simp; norm_num : _ ≤ (2 : ℝ))

theorem connected_same [Fintype ι] {S : Op (Spin ι)} (h : State S) (i : ι) (a : Axis) :
    connected S i i a a = 1 - mean S (σ i a) ^ 2 := by
  rw [connected, σ_sq, mean_one h, sq]

end States

section Pauli
variable [Fintype ι]

theorem σ_cyclic (i : ι) (a : Axis) :
    σ i a * σ i (a + 1) = Complex.I • σ i (a + 2) := by
  ext s t
  rw [mul_σ_apply, Matrix.smul_apply, σ_apply, σ_apply, smul_eq_mul]
  have hu : turn i a (turn i (a + 1) t) = turn i (a + 2) t := by
    funext k
    by_cases hk : k = i
    · subst k
      fin_cases a <;> norm_num [Axis, Fin.reduceAdd]
    · simp [hk]
  rw [hu, turn_self]
  split
  · fin_cases a <;> cases t i <;> norm_num [phase, Fin.reduceAdd]
  · simp

theorem σ_countercyclic (i : ι) (a : Axis) :
    σ i (a + 1) * σ i a = - (Complex.I • σ i (a + 2)) := by
  have h := congrArg conjTranspose (σ_cyclic i a)
  rw [conjTranspose_mul, (σ_hermitian _ _).eq, (σ_hermitian _ _).eq, conjTranspose_smul,
    (σ_hermitian _ _).eq, ← starRingEnd_apply, Complex.conj_I, neg_smul] at h
  exact h

theorem σ_anticommute (i : ι) {a b : Axis} (h : a ≠ b) :
    σ i a * σ i b = - (σ i b * σ i a) := by
  have hor : b = a + 1 ∨ a = b + 1 := by
    revert h
    fin_cases a <;> fin_cases b <;> decide
  rcases hor with rfl | rfl
  · rw [σ_cyclic, σ_countercyclic, neg_neg]
  rw [σ_countercyclic, σ_cyclic]

theorem σ_trace (i : ι) (a : Axis) : (σ i a).trace = 0 := by
  have hn : (a + 1 : Axis) ≠ a := by fin_cases a <;> decide
  have h := trace_mul_cycle (σ i (a + 1)) (σ i a) (σ i (a + 1))
  rw [σ_sq, one_mul, σ_anticommute i hn, neg_mul, Matrix.mul_assoc, σ_sq, mul_one,
    trace_neg] at h
  exact neg_eq_self.mp h

end Pauli

section Parameters
open Filter Topology
variable {ρ ε : ℝ} {K : Triple}

theorem Region.v_pos (hk : Region ρ K) : 0 < v K := by
  have hv := sq_pos_of_ne_zero hk.2.1
  rw [mul_pow] at hv
  exact div_pos hv (by norm_num)

theorem Region.gap_A_pos (hk : Region ρ K) : 0 < K 2 * v K / 3 :=
  div_pos (mul_pos hk.1 hk.v_pos) (by norm_num)

theorem Region.gap_E_pos (hk : Region ρ K) (hr : ρ < 1) :
    0 < K 2 * min ((1-ρ)/2) (v K / 1200000) :=
  mul_pos hk.1 (lt_min (div_pos (sub_pos.mpr hr) (by norm_num))
    (div_pos hk.v_pos (by norm_num)))

theorem region_nonempty (hρ : 0 < ρ) : ∃ K, Region ρ K := by
  refine ⟨![ρ/2,ρ/2,1], ?_⟩
  have hp : 0 < ρ/2 := by positivity
  simp [Region, x, y, abs_of_pos hp, hρ.ne']

theorem simultaneous (hk : Region ρ K) (he : 0 < ε) (d : Triple) (hd : d ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      t ≠ 0 ∧ t • d ≠ 0 ∧ cost K t (t • d) / v K ≤ ε ∧
      cost K t (t • d) ≤ ε * v K := by
  have hcont : Continuous (fun t : ℝ => cost K t (t • d)) := by
    simp only [cost, j, b, u, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, cost K t (t • d) < ε * v K := by
    apply hcont.continuousAt.eventually (gt_mem_nhds _)
    simpa [cost, j, b, u] using mul_pos he hk.v_pos
  obtain ⟨δ, hp, hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨δ/2, half_pos hp, fun t ht hu => ⟨ht.ne', smul_ne_zero ht.ne' hd, ?_⟩⟩
  have h := (hb (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)).le
  exact ⟨(div_le_iff₀ hk.v_pos).mpr h, h⟩

end Parameters

end Basic

section Checks

variable {ι : Type} [DecidableEq ι]

/-! ## Commutation signs and Hermitian involutions -/

abbrev Bit := ZMod 2

def sign₂ (t : Bit) : ℂ := if t = 0 then 1 else -1

@[simp] theorem sign₂_zero : sign₂ 0 = 1 := rfl
@[simp] theorem sign₂_one : sign₂ 1 = -1 := by simp [sign₂]
@[simp] theorem bit_pair (t : Bit) : t + t = 0 := by revert t; decide
@[simp] theorem bit_neg (t : Bit) : -t = t := by revert t; decide

theorem sign₂_add (s t : Bit) : sign₂ (s + t) = sign₂ s * sign₂ t := by
  have he : ∀ k : Bit, k = 0 ∨ k = 1 := by decide
  rcases he s with rfl | rfl <;> rcases he t with rfl | rfl <;> simp

@[simp] theorem sign₂_sq (t : Bit) : sign₂ t * sign₂ t = 1 := by
  rw [← sign₂_add, bit_pair, sign₂_zero]

def δ {α : Type} [DecidableEq α] (i k : α) : Bit := if i = k then 1 else 0

@[simp] theorem δ_self {α : Type} [DecidableEq α] (i : α) : δ i i = 1 := by simp [δ]
theorem δ_symm {α : Type} [DecidableEq α] (i k : α) : δ i k = δ k i := by simp [δ, eq_comm]

section Signs
variable {d : Type} [Fintype d] {A B C : Op d} {s t : Bit}

def Cross (A B : Op d) (s : Bit) : Prop := A * B = sign₂ s • (B * A)

@[simp] theorem cross_zero : Cross A B 0 ↔ Commute A B := by
  simp only [Cross, sign₂_zero, one_smul]
  rfl

@[simp] theorem cross_one : Cross A B 1 ↔ A * B = -(B * A) := by
  simp only [Cross, sign₂_one, neg_one_smul]

theorem Cross.symm (h : Cross A B s) : Cross B A s := by
  unfold Cross at *
  rw [h, smul_smul, sign₂_sq, one_smul]

theorem Cross.mul_right (hab : Cross A B s) (hac : Cross A C t) :
    Cross A (B * C) (s + t) := by
  unfold Cross at *
  rw [← mul_assoc, hab, Matrix.smul_mul, mul_assoc, hac, Matrix.mul_smul,
    smul_smul, sign₂_add, mul_assoc]

theorem Cross.mul_left (hac : Cross A C s) (hbc : Cross B C t) :
    Cross (A * B) C (s + t) := (hac.symm.mul_right hbc.symm).symm

theorem Cross.mul_right_comm (hab : Cross A B s) (hac : Commute A C) :
    Cross A (B * C) s := by
  simpa using hab.mul_right (cross_zero.mpr hac)

theorem Cross.comm_mul_right (hab : Commute A B) (hac : Cross A C s) :
    Cross A (B * C) s := by
  simpa using (cross_zero.mpr hab).mul_right hac

theorem Cross.mul_left_comm (hac : Cross A C s) (hbc : Commute B C) :
    Cross (A * B) C s := (hac.symm.mul_right_comm hbc.symm).symm

theorem Cross.comm_mul_left (hac : Commute A C) (hbc : Cross B C s) :
    Cross (A * B) C s := (Cross.comm_mul_right hac.symm hbc.symm).symm

theorem Cross.smul_right (h : Cross A B s) (z : ℂ) : Cross A (z • B) s := by
  unfold Cross at *
  rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_comm]

theorem Cross.star_right (h : Cross A B s) (hA : A.IsHermitian) : Cross A Bᴴ s := by
  apply Cross.symm
  unfold Cross at *
  have e := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, hA.eq] at e
  by_cases hs : s = 0 <;> simpa [sign₂, hs] using e

theorem σ_cross [Fintype ι] (i k : ι) (a b : Axis) :
    Cross (σ i a) (σ k b) (δ i k * (1 + δ a b)) := by
  by_cases hik : i = k
  · subst k
    by_cases hab : a = b
    · subst b
      simp [Commute.refl]
    · simpa [δ, hab] using σ_anticommute i hab
  simpa [δ, hik] using σ_commute hik a b

variable [DecidableEq d]

structure Reflection (A : Op d) : Prop where
  herm : A.IsHermitian
  sq : A * A = 1

theorem σ_reflection [Fintype ι] (i : ι) (a : Axis) : Reflection (σ i a) :=
  ⟨σ_hermitian i a, σ_sq i a⟩

theorem Reflection.unit (h : Reflection A) : A ∈ unitary (Op d) := by
  have e : star A = A := h.herm
  exact ⟨by rw [e, h.sq], by rw [e, h.sq]⟩

theorem Reflection.mul (ha : Reflection A) (hb : Reflection B) (hc : Commute A B) :
    Reflection (A * B) where
  herm := by rw [IsHermitian, conjTranspose_mul, ha.herm.eq, hb.herm.eq, hc.eq]
  sq := by rw [hc.symm.mul_mul_mul_comm, ha.sq, hb.sq, one_mul]

theorem Reflection.neg (h : Reflection A) : Reflection (-A) :=
  ⟨h.herm.neg, by rw [neg_mul_neg, h.sq]⟩

theorem Reflection.trace_zero (ha : Reflection A) (hab : Cross A B 1) : B.trace = 0 := by
  have h := trace_mul_cycle A B A
  rw [ha.sq, one_mul, cross_one.mp hab, neg_mul, Matrix.mul_assoc, ha.sq, mul_one,
    trace_neg] at h
  exact neg_eq_self.mp h

end Signs

section Products

variable {α β d : Type} [Fintype d] [DecidableEq d]
variable {X Y : Op d} {f g : α → Op d}

/-- A product with the displayed order, even for noncommuting factors. -/
def word (l : List α) (f : α → Op d) : Op d := (l.map f).prod

@[simp] theorem word_nil (f : α → Op d) : word [] f = 1 := rfl

@[simp] theorem word_cons (i : α) (l : List α) (f : α → Op d) :
    word (i :: l) f = f i * word l f := rfl

theorem word_append (k l : List α) (f : α → Op d) :
    word (k ++ l) f = word k f * word l f := by simp [word]

theorem word_congr {l : List α} (h : ∀ i ∈ l, f i = g i) : word l f = word l g := by
  rw [word, word, List.map_congr_left h]

theorem word_map (l : List α) (p : α → β) (g : β → Op d) :
    word (l.map p) g = word l (fun i => g (p i)) := by
  simp [word, Function.comp_def]

theorem word_commute {l : List α} (h : ∀ i ∈ l, Commute X (f i)) :
    Commute X (word l f) := by
  apply Commute.list_prod_right
  intro _ hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  exact h _ hi

theorem word_perm {k l : List α} (hp : k.Perm l)
    (h : ∀ i ∈ k, ∀ j ∈ k, Commute (f i) (f j)) :
    word k f = word l f := by
  apply (hp.map f).prod_eq'
  apply List.pairwise_map.mpr
  clear hp
  induction k with
  | nil => simp
  | cons i k ih =>
    exact List.pairwise_cons.mpr ⟨fun j hj => h i (by simp) j (by simp [hj]),
      ih (fun j hj r hr => h j (by simp [hj]) r (by simp [hr]))⟩

theorem word_mul {l : List α} (h : ∀ i ∈ l, ∀ j ∈ l, Commute (g i) (f j)) :
    word l (fun i => f i * g i) = word l f * word l g := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := word_commute (l := l) (f := f)
      (fun j hj => h i (by simp) j (List.mem_cons_of_mem _ hj))
    rw [word_cons, ih (fun j hj k hk => h j (by simp [hj]) k (by simp [hk])),
      word_cons, word_cons, hi.mul_mul_mul_comm]

theorem word_fixed {l : List α} (h : ∀ i ∈ l, f i * X = X) : word l f * X = X := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons, mul_assoc, ih (fun k hk => h k (by simp [hk])), h i (by simp)]

theorem word_hermitian {l : List α} (h : ∀ i ∈ l, (f i).IsHermitian)
    (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (f i) (f j)) : (word l f).IsHermitian := by
  induction l with
  | nil => exact isHermitian_one
  | cons i l ih =>
    have he := word_commute (l := l) (f := f)
      (fun j hj => hc i (by simp) j (List.mem_cons_of_mem _ hj))
    have hh := ih (fun j hj => h j (by simp [hj]))
      (fun j hj k hk => hc j (by simp [hj]) k (by simp [hk]))
    rw [word_cons, IsHermitian, conjTranspose_mul, (h i (by simp)).eq, hh.eq, he.eq]

theorem word_unitary {l : List α} (h : ∀ i ∈ l, f i ∈ unitary (Op d)) :
    word l f ∈ unitary (Op d) := by
  induction l with
  | nil => exact (unitary _).one_mem
  | cons i l ih =>
    exact (unitary _).mul_mem (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem cross_word (l : List α) (s : α → Bit) (h : ∀ i ∈ l, Cross X (f i) (s i)) :
    Cross X (word l f) (l.map s).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    exact (h i (by simp)).mul_right (ih fun j hj => h j (by simp [hj]))

theorem word_unitary_trace {U : Op d} (hu : U ∈ unitary (Op d)) (h : Cross U X 1) :
    X.trace = 0 := by
  have e := Matrix.trace_mul_cycle U X (star U)
  rw [hu.1, one_mul, cross_one.mp h, neg_mul, mul_assoc, hu.2, mul_one, trace_neg] at e
  exact neg_eq_self.mp e

end Products

section Checks
variable {α β d : Type} [Fintype d] [DecidableEq d]
variable {A B P : Op d} {f : α → Op d} {l : List α}

def accept (A : Op d) : Op d := (2 : ℂ)⁻¹ • (1 + A)

def reject (A : Op d) : Op d := accept (-A)

omit [Fintype d] in
theorem accept_add_reject (A : Op d) : accept A + reject A = 1 := by
  rw [reject, accept, accept, ← smul_add]
  have h : 1 + A + (1 + -A) = (2 : ℂ) • (1 : Op d) := by
    rw [two_smul]
    abel
  rw [h, inv_smul_smul₀ (by norm_num)]

theorem mul_accept (ha : Reflection A) : A * accept A = accept A := by
  rw [accept, Matrix.mul_smul, mul_add, ha.sq, mul_one, add_comm]

theorem accept_fixed (h : A * P = P) : accept A * P = P := by
  rw [accept, Matrix.smul_mul, add_mul, one_mul, h, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num)]

theorem reject_fixed (h : A * P = P) : reject A * P = 0 := by
  rw [reject, accept, Matrix.smul_mul, add_mul, one_mul, neg_mul, h, add_neg_cancel, smul_zero]

theorem accept_commute (h : Commute A B) : Commute A (accept B) :=
  ((Commute.one_right _).add_right h).smul_right _

omit [Fintype d] in
theorem accept_hermitian (h : A.IsHermitian) : (accept A).IsHermitian :=
  (isHermitian_one.add h).smul (by simp [IsSelfAdjoint])

theorem accept_sq (ha : Reflection A) : accept A * accept A = accept A :=
  accept_fixed (mul_accept ha)

theorem cross_accept (t : Bit) (h : Cross A B t) :
    A * accept B = accept (sign₂ t • B) * A := by
  rw [accept, accept, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, one_mul, mul_one,
    h, Matrix.smul_mul]

structure Checks (f : α → Op d) : Prop where
  reflect : ∀ i, Reflection (f i)
  commute : ∀ i k, Commute (f i) (f k)

def vacuum (l : List α) (f : α → Op d) : Op d := word l (fun i => accept (f i))

@[simp] theorem vacuum_nil : vacuum [] f = 1 := rfl

@[simp] theorem vacuum_cons (i : α) : vacuum (i::l) f = accept (f i) * vacuum l f := rfl

theorem vacuum_append (k l : List α) (f : α → Op d) :
    vacuum (k ++ l) f = vacuum k f * vacuum l f := word_append _ _ _

theorem vacuum_commute (h : ∀ i ∈ l, Commute A (f i)) : Commute A (vacuum l f) :=
  word_commute (fun _ hi => accept_commute (h _ hi))

theorem vacuum_fixed (h : ∀ i ∈ l, f i * P = P) : vacuum l f * P = P :=
  word_fixed (fun _ hi => accept_fixed (h _ hi))

theorem Checks.hermitian (h : Checks f) (l : List α) : (vacuum l f).IsHermitian := by
  apply word_hermitian
  · exact fun i _ => accept_hermitian (h.reflect i).herm
  · exact fun i _ j _ => accept_commute (accept_commute (h.commute j i)).symm

theorem Checks.fixed (h : Checks f) {i : α} (hi : i ∈ l) : f i * vacuum l f = vacuum l f := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rw [vacuum_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [← mul_assoc, mul_accept (h.reflect _)]
    rw [(accept_commute (h.commute i k)).left_comm, ih hi]

theorem Checks.right_fixed (h : Checks f) {i : α} (hi : i ∈ l) :
    vacuum l f * f i = vacuum l f :=
  ((vacuum_commute (fun k _ => h.commute i k)).symm.eq).trans (h.fixed hi)

theorem Checks.idempotent (h : Checks f) (l : List α) :
    vacuum l f * vacuum l f = vacuum l f := vacuum_fixed fun _ hi => h.fixed hi

omit [Fintype d] [DecidableEq d] in
theorem neg_matrix_eq_self (h : -A = A) : A = 0 := by
  ext i j
  exact neg_eq_self.mp (congrArg (fun M => M i j) h)

theorem Checks.killed (h : Checks f) {i : α} (hi : i ∈ l) (he : Cross (f i) A 1) :
    vacuum l f * A * vacuum l f = 0 := by
  apply neg_matrix_eq_self
  calc
    _ = vacuum l f * (f i * A) * vacuum l f := by
      rw [cross_one.mp he, mul_neg, neg_mul, mul_assoc (vacuum l f) (A * f i),
        mul_assoc A, h.fixed hi, mul_assoc]
    _ = _ := by rw [← mul_assoc, h.right_fixed hi]

theorem vacuum_ext {g : β → Op d} {k : List β} (hf : Checks f) (hg : Checks g)
    (hfg : ∀ i ∈ l, f i * vacuum k g = vacuum k g)
    (hgf : ∀ i ∈ k, g i * vacuum l f = vacuum l f) :
    vacuum l f = vacuum k g := by
  have h := congrArg conjTranspose (vacuum_fixed hgf)
  rw [conjTranspose_mul, (hf.hermitian _).eq, (hg.hermitian _).eq] at h
  exact h.symm.trans (vacuum_fixed hfg)

theorem trace_half {U : Op d} (hu : U ∈ unitary (Op d)) (ha : Cross U A 1)
    (hb : Commute U B) : 2 * (accept A * B).trace = B.trace := by
  have ht := word_unitary_trace hu (ha.mul_right_comm hb)
  rw [accept, Matrix.smul_mul, add_mul, one_mul, trace_smul, smul_eq_mul, trace_add, ht]
  ring

theorem checks_trace (f : α → Op d) (hl : l.Nodup)
    (hw : ∀ i ∈ l, ∃ U ∈ unitary (Op d), Cross U (f i) 1 ∧
      ∀ k ∈ l, k ≠ i → Commute U (f k)) :
    (2 : ℂ) ^ l.length * (vacuum l f).trace = Fintype.card d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hni,hn⟩ := List.nodup_cons.mp hl
    obtain ⟨U,hu,ha,hb⟩ := hw i (by simp)
    have hc : Commute U (vacuum l f) :=
      vacuum_commute (fun k hk => hb k (by simp [hk]) (by rintro rfl; contradiction))
    rw [List.length_cons, pow_succ, vacuum_cons, mul_assoc, trace_half hu ha hc]
    apply ih hn
    intro k hk
    obtain ⟨V,hv,hvk,hc'⟩ := hw k (by simp [hk])
    exact ⟨V,hv,hvk,fun j hj => hc' j (by simp [hj])⟩

end Checks

end Checks

section Flux

/-! ## The two commuting Pauli algebras of a z bond -/

abbrev Obs (L : ℕ) := Op (Space L)

section Dimer
variable {L : ℕ} [NeZero L]

def sa (r : Cell L) (a : Axis) : Obs L := σ (r,false) a
def sb (r : Cell L) (a : Axis) : Obs L := σ (r,true) a

def az (r : Cell L) := sa r 2 * sb r 2
def ax (r : Cell L) := sb r 0

def tz (r : Cell L) := sa r 2
def tx (r : Cell L) := sa r 0 * sb r 0
def ty (r : Cell L) := sa r 1 * sb r 0

theorem sa_sb (r s : Cell L) (a b : Axis) : Commute (sa r a) (sb s b) :=
  σ_commute (by simp) _ _

theorem sa_cross (r s : Cell L) (a b : Axis) :
    Cross (sa r a) (sa s b) (δ r s * (1 + δ a b)) := by
  simpa [δ, sa] using σ_cross (r,false) (s,false) a b

theorem sb_cross (r s : Cell L) (a b : Axis) :
    Cross (sb r a) (sb s b) (δ r s * (1 + δ a b)) := by
  simpa [δ, sb] using σ_cross (r,true) (s,true) a b

theorem sa_same (r s : Cell L) (a : Axis) : Commute (sa r a) (sa s a) := by
  simpa using sa_cross r s a a

theorem sb_same (r s : Cell L) (a : Axis) : Commute (sb r a) (sb s a) := by
  simpa using sb_cross r s a a

theorem two_reflect (r s : Cell L) (a b : Axis) : Reflection (sa r a * sb s b) :=
  (σ_reflection _ _).mul (σ_reflection _ _) (sa_sb _ _ _ _)

theorem az_reflect (r : Cell L) : Reflection (az r) := two_reflect _ _ _ _
theorem ax_reflect (r : Cell L) : Reflection (ax r) := σ_reflection _ _
theorem tz_reflect (r : Cell L) : Reflection (tz r) := σ_reflection _ _
theorem ty_reflect (r : Cell L) : Reflection (ty r) := two_reflect _ _ _ _
theorem tx_reflect (r : Cell L) : Reflection (tx r) := two_reflect _ _ _ _

theorem two_same (r s : Cell L) (a b : Axis) :
    Commute (sa r a * sb r b) (sa s a * sb s b) :=
  ((sa_same _ _ _).mul_right (sa_sb _ _ _ _)).mul_left
    ((sa_sb _ _ _ _).symm.mul_right (sb_same _ _ _))

theorem az_az (r s : Cell L) : Commute (az r) (az s) := two_same _ _ _ _
theorem tz_tz (r s : Cell L) : Commute (tz r) (tz s) := sa_same _ _ _
theorem ty_ty (r s : Cell L) : Commute (ty r) (ty s) := two_same _ _ _ _

theorem ax_az (r s : Cell L) : Cross (ax r) (az s) (δ r s) := by
  apply Cross.comm_mul_right (sa_sb _ _ _ _).symm
  simpa [δ, Axis, ax] using sb_cross r s 0 2

theorem tz_ty (r s : Cell L) : Cross (tz r) (ty s) (δ r s) := by
  apply Cross.mul_right_comm _ (sa_sb _ _ _ _)
  simpa [δ, Axis, tz] using sa_cross r s 2 1

theorem az_tz (r s : Cell L) : Commute (az r) (tz s) :=
  (sa_same _ _ _).mul_left (sa_sb _ _ _ _).symm

theorem az_ty (r s : Cell L) : Commute (az r) (ty s) := by
  have he : Cross (sb r 2) (ty s) (δ r s) := by
    apply Cross.comm_mul_right (sa_sb _ _ _ _).symm
    simpa [δ, Axis] using sb_cross r s 2 0
  simpa [az, tz] using (tz_ty r s).mul_left he

theorem ax_tz (r s : Cell L) : Commute (ax r) (tz s) := (sa_sb _ _ _ _).symm

theorem ax_ty (r s : Cell L) : Commute (ax r) (ty s) :=
  (sa_sb _ _ _ _).symm.mul_right (sb_same _ _ _)

theorem ty_def (r : Cell L) : ty r = Complex.I • (tx r * tz r) := by
  have h : sa r 0 * sa r 2 = -(Complex.I • sa r 1) := σ_countercyclic (r,false) 2
  rw [tx, tz, (sa_sb _ _ _ _).symm.right_comm, h, neg_mul, Matrix.smul_mul,
    smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rfl

theorem ty_az (r : Cell L) : ty r * az r = sb r 1 * sa r 0 := by
  have h : sa r 1 * sa r 2 = Complex.I • sa r 0 := σ_cyclic (r,false) 1
  have k : sb r 0 * sb r 2 = -(Complex.I • sb r 1) := σ_countercyclic (r,true) 2
  rw [ty, az, (sa_sb _ _ _ _).symm.mul_mul_mul_comm, h, k, mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, (sa_sb _ _ _ _).eq]

theorem tz_az (r : Cell L) : tz r * az r = sb r 2 := by
  rw [tz, az, ← mul_assoc, sa, σ_sq, one_mul]

end Dimer

/-! ## Physical hexagonal flux and its aligned-dimer restriction -/

def ex {L : ℕ} : Cell L := (1, 0)
def ey {L : ℕ} : Cell L := (0, 1)
def diagStep {L : ℕ} : Cell L := ex + ey
def antiStep {L : ℕ} : Cell L := ex - ey

section Flux
variable {L : ℕ}

theorem δ_shift (r s t : Cell L) : δ (r+t) (s+t) = δ r s := by simp [δ]

theorem δ_diag_ex (r s : Cell L) :
    δ (r+diagStep) (s+ex) = δ (r+ey) s := by
  rw [diagStep, add_comm ex ey, ← add_assoc, δ_shift]

theorem δ_diag_ey (r s : Cell L) :
    δ (r+diagStep) (s+ey) = δ (r+ex) s := by
  rw [diagStep, ← add_assoc, δ_shift]

theorem ex_ne (hL : 2 ≤ L) : (ex : Cell L) ≠ 0 := by
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.mpr (by omega)
  simp [ex, Prod.ext_iff]

theorem ey_ne (hL : 2 ≤ L) : (ey : Cell L) ≠ 0 := by
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.mpr (by omega)
  simp [ey, Prod.ext_iff]

variable [NeZero L]

def w (r : Cell L) : Obs L :=
  (tz r * tz (r+diagStep)) * (ty (r+ex) * ty (r+ey))

def W (r : Cell L) : Obs L := w r * (az (r+ex) * az (r+diagStep))

theorem az_w (r s : Cell L) : Commute (az r) (w s) :=
  ((az_tz _ _).mul_right (az_tz _ _)).mul_right ((az_ty _ _).mul_right (az_ty _ _))

theorem ax_w (r s : Cell L) : Commute (ax r) (w s) :=
  ((ax_tz _ _).mul_right (ax_tz _ _)).mul_right ((ax_ty _ _).mul_right (ax_ty _ _))

theorem tz_w (r s : Cell L) : Cross (tz r) (w s) (δ r (s+ex) + δ r (s+ey)) :=
  Cross.comm_mul_right ((tz_tz _ _).mul_right (tz_tz _ _)) ((tz_ty _ _).mul_right (tz_ty _ _))

theorem ty_tz (r s : Cell L) : Cross (ty r) (tz s) (δ r s) := by
  rw [δ_symm]; exact (tz_ty _ _).symm

theorem ty_w (r s : Cell L) : Cross (ty r) (w s) (δ r s + δ r (s+diagStep)) :=
  ((ty_tz _ _).mul_right (ty_tz _ _)).mul_right_comm ((ty_ty _ _).mul_right (ty_ty _ _))

theorem w_w (r s : Cell L) : Commute (w r) (w s) := by
  have h := ((tz_w r s).mul_left (tz_w (r+diagStep) s)).mul_left
    ((ty_w (r+ex) s).mul_left (ty_w (r+ey) s))
  rw [δ_diag_ex, δ_diag_ey, δ_symm (r+ex) (s+diagStep), δ_diag_ex, δ_symm (s+ey) r,
    δ_symm (r+ey) (s+diagStep), δ_diag_ey, δ_symm (s+ex) r] at h
  have he (a b c e : Bit) :
      a+b+(c+e)+(e+b+(c+a)) = 0 := by
    rw [show a+b+(c+e)+(e+b+(c+a)) = (a+a)+(b+b)+(c+c)+(e+e) by abel]
    simp
  rw [he, cross_zero] at h
  exact h

theorem w_reflect (r : Cell L) : Reflection (w r) := by
  have hc := ((tz_ty r (r+ex)).mul_right (tz_ty r (r+ey))).mul_left
    ((tz_ty (r+diagStep) (r+ex)).mul_right (tz_ty (r+diagStep) (r+ey)))
  rw [δ_diag_ex, δ_diag_ey, δ_symm (r+ey) r, δ_symm (r+ex) r,
    add_comm (δ r (r+ey)), bit_pair, cross_zero] at hc
  exact ((tz_reflect _).mul (tz_reflect _) (tz_tz _ _)).mul
    ((ty_reflect _).mul (ty_reflect _) (ty_ty _ _)) hc

theorem az_W (r s : Cell L) : Commute (az r) (W s) :=
  (az_w _ _).mul_right ((az_az _ _).mul_right (az_az _ _))

theorem w_W (r s : Cell L) : Commute (w r) (W s) :=
  (w_w _ _).mul_right ((az_w _ _).symm.mul_right (az_w _ _).symm)

theorem W_W (r s : Cell L) : Commute (W r) (W s) :=
  (w_W _ _).mul_left ((az_W _ _).mul_left (az_W _ _))

theorem W_reflect (r : Cell L) : Reflection (W r) :=
  (w_reflect _).mul ((az_reflect _).mul (az_reflect _) (az_az _ _))
    ((az_w _ _).symm.mul_right (az_w _ _).symm)

theorem w_order (hL : 2 ≤ L) (r : Cell L) :
    w r = (tz r * ty (r+ex)) * (tz (r+diagStep) * ty (r+ey)) := by
  have hc := tz_ty (r+diagStep) (r+ex)
  rw [δ_diag_ex, show δ (r+ey) r = 0 by simp [δ, ey_ne hL], cross_zero] at hc
  exact hc.mul_mul_mul_comm _ _

/-- Equivalence between the internal flux operator `W r` and the explicit six-spin
hexagonal plaquette product on the full spin Hilbert space. -/
theorem W_hexagon (hL : 2 ≤ L) (r : Cell L) :
    W r = ((sa r 2 * (sb (r+ex) 1 * sa (r+ex) 0)) *
      (sb (r+diagStep) 2 * (sa (r+ey) 1 * sb (r+ey) 0))) := by
  have he := ((az_tz (r+ex) (r+diagStep)).mul_right (az_ty (r+ex) (r+ey))).symm
  have h₁ : tz r * ty (r+ex) * az (r+ex) =
      sa r 2 * (sb (r+ex) 1 * sa (r+ex) 0) :=
    (mul_assoc _ _ _).trans (congrArg (tz r * ·) (ty_az (r+ex)))
  have h₂ : tz (r+diagStep) * ty (r+ey) * az (r+diagStep) =
      sb (r+diagStep) 2 * (sa (r+ey) 1 * sb (r+ey) 0) :=
    ((az_ty _ _).symm.right_comm _).trans (congrArg (· * ty (r+ey)) (tz_az _))
  exact (congrArg (· * (az (r+ex) * az (r+diagStep))) (w_order hL r)).trans
    ((he.mul_mul_mul_comm _ _).trans (congrArg₂ (· * ·) h₁ h₂))

end Flux

section FluxSigns
variable {L : ℕ} [NeZero L]

theorem tz_W (r s : Cell L) : Cross (tz r) (W s) (δ r (s+ex) + δ r (s+ey)) :=
  (tz_w r s).mul_right_comm ((az_tz _ _).symm.mul_right (az_tz _ _).symm)

theorem ty_W (r s : Cell L) : Cross (ty r) (W s) (δ r s + δ r (s+diagStep)) :=
  (ty_w r s).mul_right_comm ((az_ty _ _).symm.mul_right (az_ty _ _).symm)

theorem ax_W (r s : Cell L) : Cross (ax r) (W s) (δ r (s+ex) + δ r (s+diagStep)) :=
  Cross.comm_mul_right (ax_w _ _) ((ax_az _ _).mul_right (ax_az _ _))

theorem cross_cyclic {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : Axis) {A : Op (Spin ι)} {p q : Bit}
    (ha : Cross (σ i a) A p) (hb : Cross (σ i (a+1)) A q) :
    Cross (σ i (a+2)) A (p+q) := by
  have h := (ha.mul_left hb).symm.smul_right (-Complex.I)
  rw [σ_cyclic, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h
  exact h.symm

theorem sa_y_W (r s : Cell L) :
    Cross (sa r 1) (W s) (δ r s + δ r (s+ex)) := by
  have h := (ty_W r s).mul_left (ax_W r s)
  have he : ty r * ax r = sa r 1 := by rw [ty, ax, mul_assoc, sb, σ_sq, mul_one]
  rw [he, add_comm (δ r (s+ex)), add_assoc, ← add_assoc (δ r (s+diagStep)), bit_pair,
    zero_add] at h
  exact h

theorem sa_x_W (r s : Cell L) :
    Cross (sa r 0) (W s) (δ r s + δ r (s+ey)) := by
  have h := cross_cyclic (r,false) 1 (sa_y_W r s) (tz_W r s)
  rw [add_assoc, ← add_assoc (δ r (s+ex)), bit_pair, zero_add] at h
  exact h

theorem sb_z_W (r s : Cell L) :
    Cross (sb r 2) (W s) (δ r (s+ex) + δ r (s+ey)) := by
  rw [← tz_az]
  exact (tz_W r s).mul_left_comm (az_W _ _)

theorem sb_y_W (r s : Cell L) :
    Cross (sb r 1) (W s) (δ r (s+ey) + δ r (s+diagStep)) := by
  have h := cross_cyclic (r,true) 2 (sb_z_W r s) (ax_W r s)
  rw [add_comm (δ r (s+ex)) (δ r (s+ey)), add_assoc, ← add_assoc (δ r (s+ex)), bit_pair,
    zero_add] at h
  exact h

theorem bond_W (r s : Cell L) (a : Axis) :
    Commute (pair (bond L r a) a) (W s) := by
  fin_cases a
  · have h := (sa_x_W r s).mul_left (ax_W (r+ex) s)
    rw [δ_shift, δ_symm (r+ex) (s+diagStep), δ_diag_ex, δ_symm (s+ey) r,
      bit_pair, cross_zero] at h
    exact h
  · have h := (sa_y_W r s).mul_left (sb_y_W (r+ey) s)
    rw [δ_shift, δ_symm (r+ey) (s+diagStep), δ_diag_ey, δ_symm (s+ex) r,
      bit_pair, cross_zero] at h
    exact h
  change Commute (sa r 2 * sb (r+0) 2) (W s)
  rw [add_zero]
  exact az_W _ _

theorem pure_Kitaev_W (K : Triple) (s : Cell L) : Commute (H K 0 0 L) (W s) := by
  simp only [H, Complex.ofReal_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero,
    add_zero, sub_zero]
  apply Commute.neg_left
  apply Commute.sum_left
  intro r _
  apply Commute.sum_left
  exact fun a _ => (bond_W r s a).smul_left _

end FluxSigns

end Flux

section Nonconservation

variable {ι : Type} [DecidableEq ι]

section TraceStrings
variable {d : Type} [Fintype d] [DecidableEq d]
  {U A B : Op d}

theorem trace_cross_cancel (hu : Reflection U) (ha : Cross U A 1)
    (hb : Commute U B) : mean A B = 0 := hu.trace_zero (ha.mul_right_comm hb)

omit [DecidableEq d] in
theorem mean_comm (A B : Op d) : mean A B = mean B A := Matrix.trace_mul_comm _ _

theorem same_mean (ha : Reflection A) : mean A A = Fintype.card d := by
  rw [mean, ha.sq, trace_one]

omit [DecidableEq d] in
theorem mean_sum {α : Type} [Fintype α] (A : Op d) (f : α → Op d) :
    mean A (∑ k, f k) = ∑ k, mean A (f k) := by
  simp only [mean, Finset.mul_sum, trace_sum]

omit [DecidableEq d] in
theorem mean_add (A B C : Op d) : mean A (B + C) = mean A B + mean A C := by
  rw [mean, mul_add, trace_add]; rfl

omit [DecidableEq d] in
theorem mean_neg (A B : Op d) : mean A (-B) = -mean A B := by
  rw [mean, mul_neg, trace_neg]; rfl

end TraceStrings

section Orthogonality
variable [Fintype ι]

theorem spin_mismatch (i : ι) (a : Axis) :
    Cross (σ i (a+1)) (σ i a) 1 := by
  apply cross_one.mpr
  exact σ_anticommute _ (by fin_cases a <;> decide)

theorem spin_orthogonal {i k : ι} (h : i ≠ k) (a b : Axis) :
    mean (σ i a) (σ k b) = 0 :=
  trace_cross_cancel (σ_reflection _ _) (spin_mismatch _ _) (σ_commute h _ _)

theorem spin_orthogonal_axis (i : ι) {a b : Axis} (h : a ≠ b) :
    mean (σ i a) (σ i b) = 0 :=
  trace_cross_cancel (σ_reflection i b) (cross_one.mpr (σ_anticommute _ h.symm)) (Commute.refl _)

theorem spin_pair_orthogonal (i : ι) (a : Axis) {e : ι × ι} (he : e.1 ≠ e.2) (b : Axis) :
    mean (σ i a) (pair e b) = 0 := by
  rw [mean_comm]
  by_cases hi : e.1 = i
  · exact trace_cross_cancel (σ_reflection e.2 (b+1))
      (Cross.comm_mul_right (σ_commute he.symm _ _) (spin_mismatch _ _))
      (σ_commute (hi ▸ he.symm : e.2 ≠ i) _ _)
  exact trace_cross_cancel (σ_reflection e.1 (b+1))
    ((spin_mismatch _ _).mul_right_comm (σ_commute he _ _)) (σ_commute hi _ _)

end Orthogonality

section Coefficients
variable {L : ℕ} [NeZero L]

theorem pair_mismatch {r s : Cell L} {a b : Axis} (hL : 2 ≤ L)
    (h : (r,a) ≠ (s,b)) (p q : Axis) :
    mean (pair (bond L r a) p) (pair (bond L s b) q) = 0 := by
  by_cases hr : r = s
  · subst s
    have hn : (bond L r a).2 ≠ (bond L r b).2 := fun he =>
      h (bond_injective L hL (Prod.ext rfl he))
    exact trace_cross_cancel (σ_reflection (bond L r a).2 (p+1))
      (Cross.comm_mul_right (σ_commute (bond_ne L r a).symm _ _) (spin_mismatch _ _))
      ((σ_commute (by simp [bond]) _ _).mul_right (σ_commute hn _ _))
  exact trace_cross_cancel (σ_reflection (r,false) (p+1))
    ((spin_mismatch _ _).mul_right_comm (σ_commute (by simp [bond]) _ _))
    ((σ_commute (by simp [bond, hr]) _ _).mul_right (σ_commute (by simp [bond]) _ _))

theorem pair_mismatch_axis (r : Cell L) (a : Axis) {p q : Axis} (hp : p ≠ q) :
    mean (pair (bond L r a) p) (pair (bond L r a) q) = 0 :=
  trace_cross_cancel (σ_reflection (r,false) q)
    ((cross_one.mpr (σ_anticommute _ hp.symm)).mul_right_comm (σ_commute (by simp [bond]) _ _))
    ((Commute.refl _).mul_right (σ_commute (by simp [bond]) _ _))

end Coefficients

section Extract
variable {L : ℕ} [NeZero L]

/-- The common factor coming from the unnormalised trace. -/
def dimension (L : ℕ) [NeZero L] : ℂ := Fintype.card (Space L)

theorem dimension_ne (L : ℕ) [NeZero L] : dimension L ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem field_coefficient (K : Triple) (J : ℝ) (h : Triple) (i : Site L) (a : Axis) :
    mean (σ i a) (H K J h L) = -((h a : ℂ) * dimension L) := by
  simp only [H, mean_sub, mean_add, mean_neg, mean_smul, mean_sum,
    spin_pair_orthogonal _ _ (bond_ne L _ _), mul_zero, Finset.sum_const_zero,
    neg_zero, zero_add, zero_sub]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · rw [same_mean (σ_reflection _ _)]; rfl
    · intro b _ hab
      rw [spin_orthogonal_axis _ hab.symm, mul_zero]
    · simp
  · intro k _ hik
    simp [spin_orthogonal hik.symm]
  · simp

theorem pair_coefficient (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple)
    (r : Cell L) (a b : Axis) (hab : b ≠ a) :
    mean (pair (bond L r a) b) (H K J h L) = (J : ℂ) * dimension L := by
  have hk (s : Cell L) (k : Axis) :
      mean (pair (bond L r a) b) (pair (bond L s k) k) = 0 := by
    by_cases he : (r,a) = (s,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact pair_mismatch_axis _ _ hab
    exact pair_mismatch hL he _ _
  have hh (i : Site L) (k : Axis) :
      mean (pair (bond L r a) b) (σ i k) = 0 :=
    (mean_comm _ _).trans (spin_pair_orthogonal i k (bond_ne _ _ _) _)
  simp only [H, mean_sub, mean_add, mean_neg, mean_smul, mean_sum, hk, hh,
    mul_zero, Finset.sum_const_zero, neg_zero, zero_add, sub_zero]
  congr 1
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · exact same_mean (two_reflect _ _ _ _)
      · exact fun k _ hkb => pair_mismatch_axis _ _ hkb.symm
      · simp
    · intro c _ hca
      exact Finset.sum_eq_zero fun _ _ => pair_mismatch hL (by simp [hca.symm]) _ _
    · simp
  · intro s _ hsr
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      pair_mismatch hL (by simp [hsr.symm]) _ _
  · simp

theorem W_field_witness (hL : 2 ≤ L) (s : Cell L) (a : Axis) :
    ∃ i, Cross (W s) (σ i a) 1 := by
  fin_cases a
  · refine ⟨(s,false), Cross.symm ?_⟩
    simpa [δ, ey_ne hL, eq_comm, sa] using sa_x_W s s
  · refine ⟨(s,false), Cross.symm ?_⟩
    simpa [δ, ex_ne hL, eq_comm, sa] using sa_y_W s s
  · refine ⟨(s+ex,false), Cross.symm ?_⟩
    have he : (ex : Cell L) ≠ ey := by
      have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.mpr (by omega)
      simp [ex, ey]
    have h₁ : δ (s+ex) (s+ey) = 0 := by
      exact ite_eq_right_iff.mpr (fun h => (he (add_left_cancel h)).elim)
    have H₁ := tz_W (s+ex) s
    rw [δ_self, h₁, add_zero] at H₁
    exact H₁

theorem W_J_witness (hL : 2 ≤ L) (s : Cell L) :
    Cross (W s) (pair (bond L s 2) 0) 1 := by
  have hn : (diagStep : Cell L) ≠ 0 := by
    have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.mpr (by omega)
    simp [diagStep, ex, ey, Prod.ext_iff]
  change Cross (W s) (sa s 0 * ax (s+0)) 1
  rw [add_zero]
  apply Cross.symm
  simpa [δ, ey_ne hL, ex_ne hL, hn, eq_comm] using (sa_x_W s s).mul_left (ax_W s s)

theorem flux_iff (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) (s : Cell L) :
    Commute (H K J h L) (W s) ↔ J = 0 ∧ h = 0 := by
  constructor
  · intro hc
    constructor
    · have he := trace_cross_cancel (W_reflect s) (W_J_witness hL s) hc.symm
      rw [pair_coefficient hL K J h s 2 0 (by decide), mul_eq_zero,
        or_iff_left (dimension_ne L), Complex.ofReal_eq_zero] at he
      exact he
    funext a
    obtain ⟨i,hi⟩ := W_field_witness hL s a
    have he := trace_cross_cancel (W_reflect s) hi hc.symm
    rw [field_coefficient, neg_eq_zero, mul_eq_zero, or_iff_left (dimension_ne L),
      Complex.ofReal_eq_zero] at he
    exact he
  rintro ⟨rfl,rfl⟩
  exact pure_Kitaev_W _ _

end Extract

end Nonconservation

end Kitaev
