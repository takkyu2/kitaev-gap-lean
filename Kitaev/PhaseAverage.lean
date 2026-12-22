module

public import Kitaev.PhysicalBand

/-!
# A determinant comparison with a quantitative loss

This module derives a trace inequality from sums of lower spectral cuts and applies it to
the logarithmic matrix pencil after averaging one boundary phase, retaining a quantitative
lower bound in terms of the squared Hilbert-Schmidt commutator.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section TraceLoss

/-! ## A finite weighted rearrangement estimate -/

namespace FluxBound

section Threshold
variable {ι : Type} [Fintype ι] {h z : ι → ℝ}

/-- Extends inequalities over all lower level cuts of `h` to all nonnegative nonincreasing
test functions, without assuming any ordering on the index set. -/
theorem lower_cuts (hz : ∀ t, ∑ i, (if h i ≤ t then z i else 0) ≤ 0)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (ha : ∀ i j, h i ≤ h j → p j ≤ p i) :
    ∑ i, p i * z i ≤ 0 := by
  classical
  suffices ∀ (s : Finset ι) (p : ι → ℝ), (∀ i, 0 ≤ p i) →
      (∀ i j, h i ≤ h j → p j ≤ p i) → (∀ i, 0 < p i → i ∈ s) →
        ∑ i, p i * z i ≤ 0 from this Finset.univ p hp ha (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro g hg hm hs
    by_cases he : ∃ i, 0 < g i
    · let u := Finset.univ.filter (fun i => 0 < g i)
      have hu : u.Nonempty := by simpa [u, Finset.Nonempty] using he
      obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image u h hu
      have hk' := (Finset.mem_filter.mp hk).2
      let q (i : ι) := max (g i - g k) 0
      have hq : ∑ i, q i * z i ≤ 0 := by
        apply ih (s.erase k) (Finset.erase_ssubset (hs k hk')) q
        · exact fun i => le_max_right _ _
        · intro i j hj
          exact max_le_max (sub_le_sub_right (hm _ _ hj) _) le_rfl
        intro i hi
        have hi' : g k < g i := by unfold q at hi; grind
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ hi', hs i (hk'.trans hi')⟩
      have heq (i : ι) :
          g i * z i = q i * z i + g k * (if h i ≤ h k then z i else 0) := by
        by_cases hi : h i ≤ h k
        · rw [ite_eq_left hi, show q i = g i - g k from max_eq_left (sub_nonneg.mpr (hm _ _ hi))]
          ring
        have hn : g i = 0 :=
          le_antisymm (le_of_not_gt fun h' => hi (hmax i (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,h'⟩))) (hg i)
        simp [q,hi,hn,hk'.le]
      simp_rw [heq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_nonpos hq (mul_nonpos_of_nonneg_of_nonpos hk'.le (hz _))
    have hh (i : ι) : g i = 0 := le_antisymm (le_of_not_gt (fun t => he ⟨i,t⟩)) (hg i)
    simp [hh]

end Threshold

end FluxBound

namespace FluxBound
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rd (h : ι → ℝ) : Op ι := diagonal (fun i => (h i : ℂ))

def tr (A : Op ι) : ℝ := A.trace.re
def atD (A : Op ι) (i : ι) : ℝ := (A i i).re

section RealTrace
omit [DecidableEq ι]

theorem tr_eq (A : Op ι) : tr A = ∑ i, atD A i := by simp [tr,trace,atD]

theorem tr_add (A B : Op ι) : tr (A+B) = tr A + tr B := by simp [tr]
theorem tr_sub (A B : Op ι) : tr (A-B) = tr A - tr B := by simp [tr]
theorem tr_smul (x : ℝ) (A : Op ι) : tr (x • A) = x * tr A := by simp [tr]
theorem tr_cyc (A B : Op ι) : tr (A*B) = tr (B*A) := congrArg Complex.re (trace_mul_comm _ _)

omit [Fintype ι] in
theorem atD_mono {A B : Op ι} (h : A ≤ B) (i : ι) : atD A i ≤ atD B i := by
  have hh : 0 ≤ (B-A) i i := (le_iff.mp h).diag_nonneg
  simpa [atD, sub_nonneg] using (Complex.nonneg_iff.mp hh).1

theorem tr_mono {A B : Op ι} (h : A ≤ B) : tr A ≤ tr B := by
  rw [tr_eq, tr_eq]
  exact Finset.sum_le_sum fun i _ => atD_mono h i

end RealTrace

theorem tr_dress {U : Op ι} (hu : U ∈ unitary (Op ι)) (A : Op ι) :
    tr (dress U A) = tr A := congrArg Complex.re (unitary_trace hu _)

omit [Fintype ι] in
@[simp] theorem atD_rd (h : ι → ℝ) (i : ι) : atD (rd h) i = h i := by simp [atD,rd]

omit [Fintype ι] in
theorem rd_herm (h : ι → ℝ) : (rd h).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  rw [IsSelfAdjoint]
  ext i
  simp

omit [Fintype ι] in
theorem rd_star (h : ι → ℝ) : star (rd h) = rd h := (rd_herm _).eq

omit [Fintype ι] in
theorem rd_pos {h : ι → ℝ} (hp : ∀ i, 0 ≤ h i) : 0 ≤ rd h := by
  exact nonneg_iff_posSemidef.mpr (posSemidef_diagonal_iff.mpr fun i =>
    Complex.nonneg_iff.mpr ⟨hp i,rfl⟩)

omit [Fintype ι] in
theorem rd_sub (h g : ι → ℝ) : rd (fun i => h i - g i) = rd h - rd g := by
  simp [rd, diagonal_sub]

omit [Fintype ι] in
theorem rd_add (h g : ι → ℝ) : rd (fun i => h i + g i) = rd h + rd g := by
  simp [rd, diagonal_add]

omit [Fintype ι] in
theorem rd_mono {h g : ι → ℝ} (hp : ∀ i, h i ≤ g i) : rd h ≤ rd g := by
  rw [← sub_nonneg, ← rd_sub]
  exact rd_pos (fun i => sub_nonneg.mpr (hp i))

omit [Fintype ι] in
theorem rd_const (t : ℝ) : rd (fun _ : ι => t) = t • (1 : Op ι) := by
  ext i j
  by_cases h : i=j <;> simp [rd,h]

theorem rd_mul (h g : ι → ℝ) : rd h * rd g = rd (fun i => h i * g i) := by
  simp [rd, diagonal_mul_diagonal]

theorem tr_rd (h : ι → ℝ) : tr (rd h) = ∑ i, h i := by simp [tr,rd]

theorem tr_rd_mul (h : ι → ℝ) (A : Op ι) : tr (rd h * A) = ∑ i, h i * atD A i := by
  simp [tr_eq,atD,rd,diagonal_mul]

theorem tr_rd_dress (h : ι → ℝ) (A : Op ι) :
    tr (dress (rd h) A) = ∑ i, h i ^ 2 * atD A i := by
  rw [dress, rd_star, tr_cyc, ← mul_assoc, rd_mul, tr_rd_mul]
  simp only [sq]

theorem spectral_rd {A : Op ι} (ha : A.IsHermitian) :
    ∃ U ∈ unitary (Op ι), ∃ d : ι → ℝ, A = dress U (rd d) :=
  ⟨_,ha.eigenvectorUnitary.property,ha.eigenvalues,ha.spectral_theorem⟩

/-- The positive part minimizes trace among positive majorants. -/
theorem least_majorant {A : Op ι} (ha : A.IsHermitian) :
    ∃ B : Op ι, 0 ≤ B ∧ A ≤ B ∧ ∀ C : Op ι, 0 ≤ C → A ≤ C → tr B ≤ tr C := by
  obtain ⟨U,hu,d,rfl⟩ := spectral_rd ha
  let p i := max (d i) 0
  refine ⟨dress U (rd p), ?_, dress_mono U (rd_mono fun i => le_max_left _ _), ?_⟩
  · exact nonneg_iff_posSemidef.mpr
      ((rd_pos (h := p) fun i => le_max_right _ _).posSemidef.mul_mul_conjTranspose_same U)
  intro C hc he
  have hl := dress_mono (star U) he
  rw [dress_cancel' hu] at hl
  have hp : 0 ≤ dress (star U) C :=
    nonneg_iff_posSemidef.mpr (hc.posSemidef.mul_mul_conjTranspose_same _)
  rw [tr_dress hu, tr_rd, ← tr_dress (star_unit hu) C, tr_eq]
  apply Finset.sum_le_sum
  intro i _
  apply max_le
  · simpa using atD_mono hl i
  simpa [atD] using atD_mono hp i

end FluxBound

namespace FluxBound
open scoped MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {U G Z : Op ι} {h r : ι → ℝ}

omit [DecidableEq ι] in
theorem dress_nonneg {A : Op ι} (U : Op ι) (ha : 0 ≤ A) : 0 ≤ dress U A :=
  nonneg_iff_posSemidef.mpr (ha.posSemidef.mul_mul_conjTranspose_same _)

/-- A diagonal mixture with its own unitary translate. The weight of the
translate may be site dependent. -/
def Mix (G Z : Op ι) (h r : ι → ℝ) : Prop :=
  G = rd (fun i => (1-r i^2)*h i) + dress (rd r) Z

theorem Mix.translate (hm : Mix G Z h r) (t : ℝ) :
    t • (1 : Op ι) - G =
      rd (fun i => (1-r i^2)*(t-h i)) + dress (rd r) (t • (1 : Op ι)-Z) := by
  rw [hm, dress_sub, ← rd_const]
  simp only [dress, rd_star, rd_mul]
  rw [show (fun i : ι => (1-r i^2)*(t-h i)) =
    fun i => (t - (1-r i^2)*h i) - r i * t * r i by funext; ring, rd_sub, rd_sub]
  abel

theorem Mix.diag (hm : Mix G Z h r) (i : ι) :
    atD G i - atD Z i = (1-r i^2) * (h i-atD Z i) := by
  rw [hm, dress, rd_star]
  simp [atD,rd,diagonal_mul,mul_diagonal,sq]
  ring

theorem Mix.cuts (hm : Mix G Z h r) (hr : ∀ i, r i^2 ≤ 1)
    (hu : U ∈ unitary (Op ι)) (hz : Z = dress U G) (hg : G.IsHermitian) (t : ℝ) :
    ∑ i, (if h i ≤ t then atD G i - atD Z i else 0) ≤ 0 := by
  have ht : (t • (1 : Op ι)).IsHermitian := by rw [← rd_const]; exact rd_herm _
  obtain ⟨B,hb,hb',hmin⟩ := least_majorant (ht.sub hg)
  let C := dress U B
  have hc : 0 ≤ C := dress_nonneg U hb
  have hc' : t • (1 : Op ι) - Z ≤ C := by
    have hh := dress_mono U hb'
    rwa [dress_sub, dress_smul, dress_one hu, ← hz] at hh
  let a i := (1-r i^2)*max (t-h i) 0
  have ha : 0 ≤ rd a := rd_pos fun i =>
    mul_nonneg (sub_nonneg.mpr (hr i)) (le_max_right _ _)
  have hmin' := hmin (rd a + dress (rd r) C) (add_nonneg ha (dress_nonneg _ hc))
    ((hm.translate t).le.trans
      (add_le_add (rd_mono fun i => mul_le_mul_of_nonneg_left (le_max_left _ _)
        (sub_nonneg.mpr (hr i))) (dress_mono _ hc')))
  have he : tr C = tr B := tr_dress hu B
  rw [← he, tr_add, tr_rd, tr_rd_dress, tr_eq C, ← Finset.sum_add_distrib] at hmin'
  refine le_trans ?_ (sub_nonpos.mpr hmin')
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ atD C i := by simpa [atD] using atD_mono hc i
  have hm' : t-atD Z i ≤ atD C i := by simpa [atD] using atD_mono hc' i
  have hw := sub_nonneg.mpr (hr i)
  dsimp [a]
  rw [hm.diag i]
  split
  next ht =>
    rw [max_eq_left (sub_nonneg.mpr ht)]
    linarith only [mul_le_mul_of_nonneg_left hm' hw]
  next ht =>
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht))]
    linarith only [mul_nonneg hw hn]

end FluxBound

/-! ## Squared Hilbert–Schmidt distance -/
namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hs (A : Op ι) : ℝ := tr (A * star A)

omit [DecidableEq ι] in
theorem hs_entries (A : Op ι) : hs A = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp [hs, tr_eq, atD, Matrix.mul_apply,star_eq_conjTranspose, Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

omit [DecidableEq ι] in
theorem hs_nonneg (A : Op ι) : 0 ≤ hs A := by rw [hs_entries]; positivity

theorem hs_right {U : Op ι} (hu : U ∈ unitary (Op ι)) (A : Op ι) : hs (A*U) = hs A := by
  rw [hs,star_mul, ← mul_assoc, mul_assoc A U, hu.2, mul_one]; rfl

theorem hs_left {U : Op ι} (hu : U ∈ unitary (Op ι)) (A : Op ι) : hs (U*A) = hs A := by
  rw [hs, star_mul, ← mul_assoc, mul_assoc U]
  exact tr_dress hu _

theorem hs_unitary {U : Op ι} (hu : U ∈ unitary (Op ι)) (A : Op ι) :
    hs (dress U A) = hs A := by rw [dress,hs_right (star_unit hu),hs_left hu]

omit [DecidableEq ι] in
theorem hs_sub_comm (A B : Op ι) : hs (A-B) = hs (B-A) := by
  simp only [hs_entries, Matrix.sub_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]

theorem hs_diag_le {r : ι → ℝ} {l : ℝ} (hr : ∀ i, r i ^ 2 ≤ l)
    (A : Op ι) : hs (dress (rd r) A) ≤ l^2 * hs A := by
  rw [hs_entries, hs_entries, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [dress, rd_star]
  simp only [rd, mul_diagonal, diagonal_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have he : 0 ≤ l := (sq_nonneg _).trans (hr i)
  rw [mul_right_comm, sq l]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hr i) (hr j) (sq_nonneg _) he) (sq_nonneg _)

omit [DecidableEq ι] in
theorem hs_young {l : ℝ} (hl : 0 ≤ l) (A B : Op ι) :
    l * hs (A-B) ≤ (1+l) * (l * hs A + hs B) := by
  simp only [hs_entries, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (A i j) (B i j)) 2) hl
  exact hh.trans (by linarith only [sq_nonneg (l*‖A i j‖-‖B i j‖)])

omit [DecidableEq ι] in
theorem hs_triangle {l : ℝ} (hl : 0 < l) {A B : Op ι} (h : hs B ≤ l^2*hs A) :
    hs (A-B) ≤ (1+l)^2 * hs A := by
  apply le_of_mul_le_mul_left _ hl
  refine (hs_young hl.le A B).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity : 0 ≤ 1+l)).trans
    (le_of_eq (by ring))

omit [DecidableEq ι] in
theorem hs_sub_herm {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    hs (A-B) = hs A + hs B - 2*tr (A*B) := by
  rw [hs,hs,hs,star_sub,star_eq_conjTranspose,star_eq_conjTranspose,ha.eq,hb.eq,
    sub_mul,mul_sub,mul_sub,tr_sub,tr_sub,tr_sub,tr_cyc B A]
  ring

theorem hs_diag_dist (a : ι → ℝ) {U : Op ι} (hu : U ∈ unitary (Op ι)) :
    hs (rd a - dress U (rd a)) = ∑ i, ∑ j, ‖U i j‖^2 * (a i - a j)^2 := by
  rw [← hs_right hu, sub_mul, dress, mul_assoc (U*rd a), hu.1, mul_one, hs_entries]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,rd,diagonal_mul,mul_diagonal,mul_comm _ (U i j),← mul_sub,
    ← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end FluxBound

namespace FluxBound

section TraceContraction
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U G Z : Op ι}
  {h r f : ι → ℝ} {l k : ℝ}

theorem Mix.deficit (hm : Mix G Z h r) :
    G - rd h = dress (rd r) (Z - rd h) := by
  rw [hm, dress_sub, show dress (rd r) (rd h) = rd (fun i => r i*h i*r i) by
    rw [dress,rd_star,rd_mul,rd_mul]]
  rw [show (fun i => (1-r i^2)*h i) = fun i => h i - r i*h i*r i by funext; ring,rd_sub]
  abel

theorem Mix.distance (hm : Mix G Z h r) (hr : ∀ i, r i^2 ≤ l) (hl : 0 < l) (hl' : l ≤ 1)
    (hu : U ∈ unitary (Op ι)) (hz : Z = dress U G) :
    (1-l)/(1+l) * hs (rd h - dress U (rd h)) ≤ hs (Z-rd h) - hs (G-rd h) := by
  have hd : hs (G-rd h) ≤ l^2 * hs (Z-rd h) := by
    rw [hm.deficit]; exact hs_diag_le hr _
  have he : hs (dress U (G-rd h)) ≤ l^2 * hs (Z-rd h) := by rwa [hs_unitary hu]
  have ht := hs_triangle hl he
  rw [dress_sub, ← hz, show Z-rd h-(Z-dress U (rd h)) = dress U (rd h) - rd h by abel,
    hs_sub_comm (dress U _)] at ht
  refine (mul_le_mul_of_nonneg_left ht
    (div_nonneg (sub_nonneg.mpr hl') (by positivity))).trans ?_
  rw [show (1-l)/(1+l)*((1+l)^2*hs (Z-rd h)) = hs (Z-rd h)-l^2*hs (Z-rd h) by
    field_simp; ring]
  exact sub_le_sub_left hd _

theorem hs_difference (hu : U ∈ unitary (Op ι)) (hz : Z = dress U G)
    (hg : G.IsHermitian) (h : ι → ℝ) :
    hs (Z-rd h) - hs (G-rd h) = 2*tr (rd h*(G-Z)) := by
  rw [hz, hs_sub_herm (dress_herm _ hg) (rd_herm _), hs_sub_herm hg (rd_herm _),
    hs_unitary hu, tr_cyc _ (rd h),tr_cyc G (rd h),mul_sub,tr_sub]
  ring

/-- Strict loss in the supporting hyperplane for the logarithmic determinant.
The contraction and the decrease of the scalar test function are kept separate. -/
theorem Mix.loss (hm : Mix G Z h r) (hr : ∀ i, r i ^ 2 ≤ l)
    (hl : 0 < l) (hl' : l ≤ 1) (hu : U ∈ unitary (Op ι)) (hz : Z = dress U G)
    (hg : G.IsHermitian) (hk : 0 ≤ k) (hf : ∀ i, 0 ≤ f i + k*h i)
    (ha : ∀ i j, h i ≤ h j → f j+k*h j ≤ f i+k*h i) :
    tr (rd f * (G-Z)) + k/2 * ((1-l)/(1+l)) * hs (rd h - dress U (rd h)) ≤ 0 := by
  have hs := lower_cuts (hm.cuts (fun i => (hr i).trans hl') hu hz hg) _ hf ha
  have ht : tr (rd f * (G-Z)) + k * tr (rd h * (G-Z)) ≤ 0 := by
    rw [tr_rd_mul, tr_rd_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_trans ?_ hs
    apply Finset.sum_le_sum
    intro i _
    simp only [atD,Matrix.sub_apply,Complex.sub_re]
    exact le_of_eq (by ring)
  have hd := hm.distance hr hl hl' hu hz
  rw [hs_difference hu hz hg] at hd
  linarith only [ht,mul_le_mul_of_nonneg_left hd hk]

end TraceContraction
end FluxBound

end TraceLoss

section PhaseAverage

/-! ## Supporting hyperplane inequality for a positive determinant -/
namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B V E : Op ι}

def ld (A : Op ι) := Real.log ‖A.det‖

theorem det_unit {A : Op ι} (ha : IsUnit A) : IsUnit A.det :=
  (isUnit_iff_isUnit_det A).mp ha

theorem ld_mul (ha : IsUnit A) (hb : IsUnit B) : ld (A * B) = ld A + ld B := by
  rw [ld,det_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (det_unit ha).ne_zero)
      (norm_ne_zero_iff.mpr (det_unit hb).ne_zero)]; rfl

theorem ld_star (A : Op ι) : ld (star A) = ld A := by
  rw [ld,star_eq_conjTranspose,det_conjTranspose,norm_star]; rfl

theorem ld_trace (ha : A.PosDef) : ld A ≤ tr (A-1) := by
  have he (i : ι) : ‖(RCLike.ofReal (ha.isHermitian.eigenvalues i) : ℂ)‖ =
      ha.isHermitian.eigenvalues i := by
    rw [RCLike.norm_ofReal, abs_of_pos (ha.eigenvalues_pos i)]
  rw [ld,ha.isHermitian.det_eq_prod_eigenvalues,norm_prod]
  simp_rw [he]
  rw [Real.log_prod (fun i _ => (ha.eigenvalues_pos i).ne'), tr_sub, tr,
    ha.isHermitian.trace_eq_sum_eigenvalues, tr, trace_one]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_sub_one_of_pos (ha.eigenvalues_pos i)) |>.trans
      (le_of_eq (Finset.sum_sub_distrib _ _))

theorem ld_relative (ha : A.PosDef) (hv : B * V = 1) :
    ld (star V * A * V) + 2 * ld B = ld A := by
  have hb : IsUnit B := isUnit_of_mul_isUnit_left (hv ▸ isUnit_one)
  have hv' : IsUnit V := isUnit_of_mul_isUnit_right (hv ▸ isUnit_one)
  have he : ld B + ld V = 0 := by
    rw [← ld_mul hb hv',hv]
    simp [ld]
  rw [ld_mul ((IsUnit.star hv').mul ha.isUnit) hv', ld_mul (IsUnit.star hv') ha.isUnit,
    ld_star]
  linarith

theorem ld_tangent (ha : A.PosDef) (hv : B * V = 1) (he : A = star B * B + E) :
    ld A ≤ 2 * ld B + tr (E * (V * star V)) := by
  have hv' : IsUnit V := isUnit_of_mul_isUnit_right (hv ▸ isUnit_one)
  have ht := ld_trace (ha.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hv'))
  have hc : star V * A * V - 1 = star V * E * V := by
    rw [he,mul_add,add_mul,← mul_assoc, ← star_mul,hv,star_one,one_mul,hv,
      add_sub_cancel_left]
  rw [← star_eq_conjTranspose,hc,mul_assoc (star V) E,tr_cyc, mul_assoc E] at ht
  linarith only [ld_relative ha hv,ht]

theorem ld_congr (ha : A.PosDef) (hv : B * V = 1) (he : A = star B * B) :
    ld A = 2 * ld B := by
  have hh := ld_relative ha hv
  have hc : star V * A * V = 1 := by
    rw [he,← mul_assoc,← star_mul,hv,star_one,one_mul,hv]
  simpa [hc,ld] using hh.symm

end FluxBound

/-! ## Uniform phase averaging -/

namespace FluxBound
open Real Metric
section Average
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℂ → E}

def av (f : ℂ → E) := circleAverage f 0 1

def Circ (f : ℂ → E) := ContinuousOn f (sphere 0 1)

omit [NormedSpace ℝ E] in
theorem Circ.intg (h : Circ f) : CircleIntegrable f 0 1 :=
  ContinuousOn.circleIntegrable (by norm_num) h

theorem av_congr (he : ∀ z : ℂ, ‖z‖ = 1 → f z = g z) : av f = av g := by
  apply circleAverage_congr_sphere
  intro z hz
  exact he z (by simpa [mem_sphere] using hz)

theorem av_mono {p q : ℂ → ℝ} (hp : Circ p) (hq : Circ q)
    (he : ∀ z : ℂ, ‖z‖ = 1 → p z ≤ q z) : av p ≤ av q := by
  apply circleAverage_mono hp.intg hq.intg
  exact fun z hz => he z (by simpa [mem_sphere] using hz)

theorem av_add (hf : Circ f) (hg : Circ g) :
    av (fun z => f z + g z) = av f + av g := circleAverage_add hf.intg hg.intg

theorem av_sub (hf : Circ f) (hg : Circ g) :
    av (fun z => f z - g z) = av f - av g := circleAverage_sub hf.intg hg.intg

@[simp] theorem av_const [CompleteSpace E] (e : E) : av (fun _ => e) = e :=
  circleAverage_const _ _ _

theorem av_mul (p : ℂ → ℝ) (a : ℝ) :
    av (fun z => a*p z) = a * av p :=
  circleAverage_smul (a := a) (f := p)

theorem av_sum {ι : Type} [Fintype ι] {f : ι → ℂ → E} (hf : ∀ i, Circ (f i)) :
    av (fun z => ∑ i, f i z) = ∑ i, av (f i) := by
  rw [show (fun z => ∑ i, f i z) = ∑ i, f i by funext; simp]
  exact circleAverage_sum (fun i _ => (hf i).intg)

theorem av_map [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F) (hf : Circ f) :
    av (fun z => T (f z)) = T (av f) := T.circleAverage_comp_comm hf.intg

omit [NormedSpace ℝ E] in
theorem circ_const (v : E) : Circ (fun _ : ℂ => v) := continuousOn_const

omit [NormedSpace ℝ E] in
theorem Circ.add (hf : Circ f) (hg : Circ g) : Circ (fun z => f z + g z) :=
  ContinuousOn.add hf hg

omit [NormedSpace ℝ E] in
theorem Circ.sub (hf : Circ f) (hg : Circ g) : Circ (fun z => f z - g z) :=
  ContinuousOn.sub hf hg

theorem Circ.const_mul {p : ℂ → ℝ} (hp : Circ p) (c : ℝ) : Circ (fun z => c * p z) :=
  ContinuousOn.mul continuousOn_const hp

end Average

section MatrixAverage
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ℂ → Op ι}

theorem av_left (hf : Circ f) (M : Op ι) : av (fun z => M * f z) = M * av f :=
  av_map (LinearMap.mulLeft ℝ M).toContinuousLinearMap hf

theorem av_right (hf : Circ f) (M : Op ι) : av (fun z => f z * M) = av f * M :=
  av_map (LinearMap.mulRight ℝ M).toContinuousLinearMap hf

theorem av_star (hf : Circ f) : av (fun z => star (f z)) = star (av f) :=
  av_map ((starL ℝ : Op ι ≃L[ℝ] Op ι).toContinuousLinearMap) hf

theorem av_tr (hf : Circ f) : av (fun z => tr (f z)) = tr (av f) :=
  av_map (Complex.reCLM.comp (traceLinearMap ι ℝ ℂ).toContinuousLinearMap) hf

theorem av_herm (hf : Circ f) (h : ∀ z, (f z).IsHermitian) : (av f).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, ← av_star hf]
  exact av_congr fun z _ => (h z).eq

theorem Circ.mul {g : ℂ → Op ι} (hf : Circ f) (hg : Circ g) :
    Circ (fun z => f z * g z) := ContinuousOn.mul hf hg
theorem Circ.star (hf : Circ f) : Circ (fun z => star (f z)) := ContinuousOn.star hf
theorem Circ.tr (hf : Circ f) : Circ (fun z => tr (f z)) :=
  (Complex.reCLM.comp (traceLinearMap ι ℝ ℂ).toContinuousLinearMap).continuous.comp_continuousOn hf

end MatrixAverage

end FluxBound

namespace FluxBound
open Real Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Op ι}

def lin (T : Op ι) (z : ℂ) := (1 : Op ι) + z • T
def res (T : Op ι) (z : ℂ) := (lin T z)⁻¹

theorem lin_unit (ht : ‖T‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : IsUnit (lin T z) := by
  rw [lin, ← sub_neg_eq_add]
  apply IsUnit.one_sub_of_norm_lt_one
  rw [norm_neg, norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) ht

theorem lin_res (ht : ‖T‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : lin T z * res T z = 1 :=
  Matrix.mul_nonsing_inv _ (det_unit (lin_unit ht hz))

theorem lin_det (T : Op ι) (x : ℂ) :
    AnalyticAt ℂ (fun z => (lin T z).det) x := by
  simp_rw [Matrix.det_apply',lin,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)

theorem res_analytic (ht : ‖T‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (res T) z := by
  have hl : AnalyticAt ℂ (lin T) z :=
    analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have hh : AnalyticAt ℂ (Ring.inverse : Op ι → Op ι) (lin T z) :=
    analyticAt_inverse (lin_unit ht hz).unit
  unfold res
  simp only [nonsing_inv_eq_ringInverse]
  exact hh.comp hl

theorem res_circ (ht : ‖T‖ < 1) : Circ (res T) := by
  intro z hz
  exact (res_analytic ht (by simpa [mem_sphere] using (show dist z 0 ≤ 1 from hz.le))).continuousAt.continuousWithinAt

theorem lin_log_circ (ht : ‖T‖ < 1) : Circ (fun z => ld (lin T z)) := by
  intro z hz
  have hn : ‖z‖ ≤ 1 := le_of_eq (by simpa [mem_sphere] using hz)
  exact ((lin_det T z).continuousAt.norm.log
    (norm_ne_zero_iff.mpr (det_unit (lin_unit ht hn)).ne_zero)).continuousWithinAt

theorem av_ld (ht : ‖T‖ < 1) : av (fun z => ld (lin T z)) = 0 := by
  have he : AnalyticOnNhd ℂ (fun z => (lin T z).det) (closedBall 0 |(1 : ℝ)|) :=
    fun z _ => lin_det T z
  have hn (z : ℂ) (hz : z ∈ closedBall 0 |(1 : ℝ)|) : (lin T z).det ≠ 0 :=
    (det_unit (lin_unit ht (by simpa [mem_closedBall] using hz))).ne_zero
  exact (he.circleAverage_log_norm_of_ne_zero (R := 1) hn).trans (by simp [lin])

theorem av_res (ht : ‖T‖ < 1) : av (res T) = 1 := by
  have he : DifferentiableOn ℂ (res T) (closure (ball 0 |(1 : ℝ)|)) := by
    intro z hz
    have hh := closure_ball_subset_closedBall hz
    exact (res_analytic ht (by simpa [mem_closedBall] using hh)).differentiableAt.differentiableWithinAt
  exact (he.diffContOnCl.circleAverage (R := 1)).trans (by simp [res,lin])

end FluxBound

namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Op ι}

def gram (T D : Op ι) (z : ℂ) := dress (res T z) D
def covariance (T D : Op ι) := av (gram T D)

theorem gram_circ (ht : ‖T‖ < 1) (D : Op ι) : Circ (gram T D) :=
  ((res_circ ht).mul (circ_const D)).mul (res_circ ht).star

theorem cov_herm (ht : ‖T‖ < 1) {D : Op ι} (hd : D.IsHermitian) :
    (covariance T D).IsHermitian :=
  av_herm (gram_circ ht _) fun _ => dress_herm _ hd

theorem scalar_phase (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

theorem dress_phase (A B : Op ι) {z : ℂ} (hz : ‖z‖ = 1) :
    dress (z • A) B = dress A B := by
  rw [dress,star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    scalar_phase z hz,one_smul]; rfl

omit [DecidableEq ι] in
theorem dress_chain (A B C : Op ι) :
    dress (A*B) C = dress A (dress B C) := by simp only [dress,star_mul,mul_assoc]

theorem gram_eq (ht : ‖T‖ < 1) (D : Op ι) {z : ℂ} (hz : ‖z‖ = 1) :
    gram T D z = res T z * D + D * star (res T z) - D + dress T (gram T D z) := by
  have hh := lin_res ht hz.le
  rw [lin,add_mul,one_mul,Matrix.smul_mul,add_comm,← eq_sub_iff_add_eq] at hh
  have he : dress T (gram T D z) = dress (1-res T z) D := by
    rw [gram,← dress_chain,← hh,dress_phase _ _ hz]
  rw [he,dress,star_sub,star_one,sub_mul,mul_sub,one_mul,mul_one,sub_mul]
  unfold gram dress
  abel

theorem av_dress {f : ℂ → Op ι} (hf : Circ f) (A : Op ι) :
    av (fun z => dress A (f z)) = dress A (av f) := by
  unfold dress
  rw [av_right ((circ_const A).mul hf), av_left hf]

theorem covariance_eq (ht : ‖T‖ < 1) (D : Op ι) :
    covariance T D = D + dress T (covariance T D) := by
  have hf := res_circ ht
  have hc := gram_circ ht D
  have hd := (hf.mul (circ_const D)).add ((circ_const D).mul hf.star)
  have hT : Circ (fun z => dress T (gram T D z)) :=
    ((circ_const T).mul hc).mul (circ_const (star T))
  unfold covariance
  conv_lhs =>
    rw [av_congr (fun z hz => gram_eq ht D hz)]
  rw [av_add (hd.sub (circ_const D)) hT,
    av_sub hd (circ_const D), av_add (hf.mul (circ_const D)) ((circ_const D).mul hf.star),
    av_right hf, av_left hf.star, av_star hf, av_res ht, star_one,one_mul,mul_one,av_const,
    add_sub_cancel_right]
  exact congrArg (D + ·) (av_dress hc T)

end FluxBound

namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T B V E : Op ι}
  {K : ℂ → Op ι}

theorem ld_circ (hc : Circ K) (hk : ∀ z : ℂ, ‖z‖ = 1 → (K z).PosDef) :
    Circ (fun z => ld (K z)) := by
  intro z hz
  have he := (hk z (by simpa [Metric.mem_sphere] using hz)).det_pos
  have hh : Continuous (fun A : Op ι => A.det) := continuous_id.matrix_det
  exact ((hh.continuousAt.comp_continuousWithinAt (hc z hz)).norm.log
    (norm_ne_zero_iff.mpr he.ne'))

theorem lin_ld (ht : ‖T‖ < 1) (hv : B*V = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ld (B * lin T z) = ld B + ld (lin T z) :=
  ld_mul (IsUnit.of_mul_eq_one _ hv) (lin_unit ht hz.le)

theorem lin_inverse (ht : ‖T‖ < 1) (hv : B*V = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    B * lin T z * (res T z * V) = 1 := by
  rw [← mul_assoc, mul_assoc B, lin_res ht hz.le, mul_one, hv]

/-- Factors the positive Laurent polynomial up to a constant Hermitian remainder. -/
theorem av_tangent (ht : ‖T‖ < 1) (hv : B*V = 1)
    (hc : Circ K) (hk : ∀ z : ℂ, ‖z‖ = 1 → (K z).PosDef)
    (he : ∀ z : ℂ, ‖z‖ = 1 → K z = star (B * lin T z) * (B * lin T z) + E) :
    av (fun z => ld (K z)) ≤ 2 * ld B + tr (E * covariance T (V * star V)) := by
  have hi := lin_log_circ ht
  have hj := (circ_const E).mul (gram_circ ht (V*star V))
  have hf := ((circ_const (ld B)).add hi).const_mul 2
  apply le_trans (av_mono (ld_circ hc hk) (hf.add hj.tr) ?_)
  · rw [av_add hf hj.tr, av_mul, av_add (circ_const _) hi, av_const, av_ld ht,
      add_zero,av_tr hj, av_left (gram_circ ht _)]
    exact le_rfl
  intro z hz
  have h := ld_tangent (hk z hz) (lin_inverse ht hv hz) (he z hz)
  rwa [lin_ld ht hv hz,star_mul, mul_assoc (res T z) V,← mul_assoc V,
    ← mul_assoc (res T z)] at h

theorem av_factor (ht : ‖T‖ < 1) (hv : B*V = 1)
    (hk : ∀ z : ℂ, ‖z‖ = 1 → (K z).PosDef)
    (he : ∀ z : ℂ, ‖z‖ = 1 → K z = star (B * lin T z) * (B * lin T z)) :
    av (fun z => ld (K z)) = 2 * ld B := by
  have hh (z : ℂ) (hz : ‖z‖ = 1) : ld (K z) = 2 * (ld B + ld (lin T z)) := by
    rw [ld_congr (hk z hz) (lin_inverse ht hv hz) (he z hz), lin_ld ht hv hz]
  rw [av_congr hh,av_mul,av_add (circ_const _) (lin_log_circ ht), av_const, av_ld ht, add_zero]

omit [DecidableEq ι] in
theorem tr_shift (U F G : Op ι) : tr ((F - dress (star U) F) * G) =
    tr (F * (G - dress U G)) := by
  rw [sub_mul,mul_sub,tr_sub,tr_sub,dress,dress,star_star,mul_assoc,
    mul_assoc (star U),tr_cyc (star U)]
  simp only [mul_assoc]

end FluxBound

namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U B V : Op ι}
  {K : ℂ → Op ι} {h r f : ι → ℝ} {l k : ℝ}

theorem log_loss (hu : U ∈ unitary (Op ι)) (ht : ‖rd r * U‖ < 1) (hv : B*V = 1)
    (hc : Circ K) (hk : ∀ z : ℂ, ‖z‖ = 1 → (K z).PosDef)
    (he : ∀ z : ℂ, ‖z‖ = 1 →
      K z = star (B * lin (rd r*U) z) * (B * lin (rd r*U) z) + (rd f - dress (star U) (rd f)))
    (hd : V * star V = rd (fun i => (1-r i^2)*h i))
    (hr : ∀ i, r i ^ 2 ≤ l) (hl : 0 < l) (hl' : l ≤ 1) (hp : 0 ≤ k)
    (hf : ∀ i, 0 ≤ f i + k*h i)
    (ha : ∀ i j, h i ≤ h j → f j+k*h j ≤ f i+k*h i) :
    av (fun z => ld (K z)) + k/2 * ((1-l)/(1+l)) * hs (rd h - dress U (rd h)) ≤ 2 * ld B := by
  let G := covariance (rd r*U) (V * star V)
  have hg : G.IsHermitian :=
    cov_herm ht (by rw [hd]; exact rd_herm _)
  have hm : Mix G (dress U G) h r := by
    unfold Mix
    conv_lhs => unfold G; rw [covariance_eq ht,dress_chain]
    change V * star V + dress (rd r) (dress U G) = _
    rw [hd]
  have h₁ := hm.loss hr hl hl' hu rfl hg hp hf ha
  have h₂ := av_tangent ht hv hc hk he
  rw [tr_shift] at h₂
  exact (add_le_add_left h₂ _).trans (by rw [add_assoc]; exact add_le_of_nonpos_right h₁)

end FluxBound

end PhaseAverage

section FluxScalar

/-! ## Scalar spectral factor of a two-term Laurent polynomial -/

namespace FluxBound

/-- s is the square of the smaller transverse coupling, p the square
of the imaginary frequency and d the squared vertical singular value. -/
def disc (s p d : ℝ) := Real.sqrt ((d+p-s)^2+4*p*s)
def hi (s p d : ℝ) := (d+p+s+disc s p d)/2
def lo (s p d : ℝ) := (d+p+s-disc s p d)/2
def wt (s p d : ℝ) := (disc s p d)⁻¹
def ratio (x p d : ℝ) := x * Real.sqrt d / hi (x^2) p d

structure Domain (s p d : ℝ) : Prop where
  s_nonneg : 0 ≤ s
  p_nonneg : 0 ≤ p
  sep : s < d

section Domain
variable {s p d e : ℝ}

theorem Domain.dpos (h : Domain s p d) : 0 < d := h.s_nonneg.trans_lt h.sep
theorem Domain.shift (h : Domain s p d) : 0 < d+p-s := by linarith [h.p_nonneg,h.sep]

theorem Domain.sq (h : Domain s p d) : disc s p d ^2 = (d+p-s)^2+4*p*s := by
  have := h.p_nonneg
  have := h.s_nonneg
  exact Real.sq_sqrt (by positivity)

theorem Domain.lb (h : Domain s p d) : d+p-s ≤ disc s p d := by
  have hp := mul_nonneg h.p_nonneg h.s_nonneg
  have hn : 0 ≤ disc s p d := Real.sqrt_nonneg _
  nlinarith only [h.sq,hp,hn]

theorem Domain.pos (h : Domain s p d) : 0 < disc s p d := h.shift.trans_le h.lb

theorem Domain.ub (h : Domain s p d) : disc s p d ≤ d+p+s := by
  nlinarith only [h.sq,h.shift,h.s_nonneg,mul_nonneg h.s_nonneg h.dpos.le]

theorem Domain.hi_le (h : Domain s p d) : d+p ≤ hi s p d := by
  unfold hi
  linarith only [h.lb]

theorem Domain.top (h : Domain s p d) : s < hi s p d := by linarith [h.hi_le,h.sep,h.p_nonneg]
theorem Domain.hpos (h : Domain s p d) : 0 < hi s p d := h.s_nonneg.trans_lt h.top
theorem Domain.wpos (h : Domain s p d) : 0 < wt s p d := inv_pos.mpr h.pos

theorem Domain.low (h : Domain s p d) : 0 ≤ lo s p d := by
  unfold lo
  linarith only [h.ub]

theorem Domain.upper (h : Domain s p d) : lo s p d ≤ s := by
  unfold lo
  linarith only [h.lb]

theorem sum_hilo (s p d : ℝ) : hi s p d + lo s p d = d+p+s := by
  unfold hi lo; ring

theorem sub_hilo (s p d : ℝ) : hi s p d - lo s p d = disc s p d := by
  unfold hi lo; ring

theorem Domain.prod (h : Domain s p d) : hi s p d * lo s p d = s*d := by
  unfold hi lo
  linear_combination -h.sq/4

theorem Domain.identity (h : Domain s p d) :
    (hi s p d-s)*(s-lo s p d) = p*s := by
  linear_combination s * sum_hilo s p d - h.prod

theorem Domain.weighted (h : Domain s p d) :
    lo s p d + p*s*wt s p d = s - (p*s)^2 / ((hi s p d-s)^2 * disc s p d) := by
  have hu : 0 < hi s p d - s := sub_pos.mpr h.top
  have hr := h.pos
  rw [wt, ← h.identity]
  field_simp
  rw [← sub_hilo]
  ring

theorem Domain.comp (hd : Domain s p d) (he : Domain s p e)
    (h : wt s p d ≤ wt s p e) : lo s p e + p*s*wt s p e ≤ lo s p d + p*s*wt s p d := by
  have hr : disc s p e ≤ disc s p d := (inv_le_inv₀ hd.pos he.pos).mp h
  have hh : e ≤ d := by
    have ha := pow_le_pow_left₀ he.pos.le hr 2
    rw [he.sq,hd.sq] at ha
    nlinarith only [ha,hd.shift,he.shift]
  have hl : hi s p e ≤ hi s p d := by unfold hi; linarith
  rw [he.weighted,hd.weighted]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (sq_nonneg _)
  · exact mul_pos (sq_pos_of_pos (sub_pos.mpr he.top)) he.pos
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr he.top.le)
    (sub_le_sub_right hl _) 2) hr he.pos.le (sq_nonneg _)

theorem Domain.ratio_sq {x : ℝ} (h : Domain (x^2) p d) :
    ratio x p d ^ 2 = lo (x^2) p d / hi (x^2) p d := by
  rw [ratio,div_pow,mul_pow,Real.sq_sqrt h.dpos.le, ← h.prod]
  have := h.hpos
  field_simp

theorem Domain.zero_mode {x : ℝ} (h : Domain (x^2) p d) :
    (1-ratio x p d ^ 2) * wt (x^2) p d = (hi (x^2) p d)⁻¹ := by
  rw [h.ratio_sq,wt,one_sub_div h.hpos.ne',sub_hilo]
  have := h.hpos
  have := h.pos
  field_simp

theorem Domain.small {x : ℝ} (h : Domain (x^2) p d) :
    ratio x p d ^ 2 < 1 := by
  rw [h.ratio_sq,div_lt_one h.hpos]
  exact lt_of_le_of_lt h.upper h.top

end Domain
end FluxBound

/-! ## A quantitative divided-difference estimate -/
namespace FluxBound
section Secant
variable {s p d e u l m : ℝ}

theorem sum_square_ratio {a b c d : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : u * c^2 ≤ a^2) (h₂ : u * d^2 ≤ b^2) :
    u * (c+d)^2 ≤ (a+b)^2 := by
  have h₃ : u*c*d ≤ a*b := by
    have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h]
  linarith only [h₁,h₂,h₃]

theorem secant (hd : Domain s p d) (he : Domain s p e) (hu : 0 ≤ u)
    (h₁ : u * disc s p d ^ 2 ≤ (d+p-s)^2) (h₂ : u * disc s p e ^ 2 ≤ (e+p-s)^2) :
    u * (d-e)^2 / (disc s p d * disc s p e)^2 ≤ (wt s p d - wt s p e)^2 := by
  have hd' := hd.pos
  have he' := he.pos
  have ha := sum_square_ratio hu hd.shift.le he.shift.le h₁ h₂
  have hq : (disc s p e-disc s p d)*(disc s p d+disc s p e) =
      -(d-e)*((d+p-s)+(e+p-s)) := by
    linear_combination he.sq - hd.sq
  have ht : u * (d-e)^2 ≤ (disc s p e-disc s p d)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (disc s p d+disc s p e)^2 by positivity)
    rw [← mul_pow (disc s p e-disc s p d),hq,mul_pow,neg_sq]
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (d-e))]
  rw [wt,wt,inv_sub_inv hd'.ne' he'.ne',div_pow]
  exact div_le_div_of_nonneg_right ht (sq_nonneg _)

theorem fourth_tangent {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) :
    (1-2*(a+b-2*m)/m) / m^4 ≤ 1/(a*b)^2 := by
  let t := (a+b)/2
  have ht : 0 < t := by unfold t; positivity
  have hf : a*b ≤ t^2 := by unfold t; nlinarith only [sq_nonneg (a-b)]
  have he : a+b = 2*t := by unfold t; ring
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity : 0 < (a*b)^2)
    (pow_le_pow_left₀ (by positivity) hf 2))
  rw [he]
  field_simp
  linarith only [show 0 ≤ (m-t)^2 * (m^3 + 2*m^2*t + 3*m*t^2 + 4*t^3) from by positivity]

theorem secant_lower (hd : Domain s p d) (he : Domain s p e) (hu : 0 ≤ u)
    (h₁ : u * disc s p d ^ 2 ≤ (d+p-s)^2) (h₂ : u * disc s p e ^ 2 ≤ (e+p-s)^2)
    (hm : 0 < m) :
    u * (d-e)^2 * ((1-2*((d+p+s)+(e+p+s)-2*m)/m) / m^4) ≤
      (wt s p d - wt s p e)^2 := by
  refine le_trans ?_ (secant hd he hu h₁ h₂)
  rw [div_eq_mul_one_div (u * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (fourth_tangent (hd.pos.trans_le hd.ub) (he.pos.trans_le he.ub) hm).trans ?_
  exact one_div_le_one_div_of_le (pow_pos (mul_pos hd.pos he.pos) _)
    (pow_le_pow_left₀ (mul_nonneg hd.pos.le he.pos.le)
      (mul_le_mul hd.ub he.ub he.pos.le (hd.pos.le.trans hd.ub)) _)

theorem Domain.bounds {x : ℝ} (h : Domain (x^2) p d)
    (hl : 0 ≤ l) (h₁ : x^2 ≤ l*(d+p)) (h₂ : 4*u*p*x^2 ≤ (1-u)*(d+p-x^2)^2) :
    ratio x p d ^ 2 ≤ l ∧ u * disc (x^2) p d ^ 2 ≤ (d+p-x^2)^2 := by
  rw [h.ratio_sq,div_le_iff₀ h.hpos,h.sq]
  exact ⟨h.upper.trans (h₁.trans (mul_le_mul_of_nonneg_left h.hi_le hl)), by linarith only [h₂]⟩

theorem Domain.strong {x : ℝ} (h : Domain (x^2) p d) (hd : 4*x^2 ≤ d) :
    ratio x p d ^ 2 ≤ 1/4 ∧ 3/4 * disc (x^2) p d ^ 2 ≤ (d+p-x^2)^2 := by
  apply h.bounds (by norm_num) (by linarith only [hd,h.p_nonneg])
  have hp : (p+3*x^2)^2 ≤ (d+p-x^2)^2 :=
    pow_le_pow_left₀ (by have := h.p_nonneg; positivity) (by linarith) 2
  nlinarith only [hp,sq_nonneg (p-3*x^2)]

theorem Domain.high {x : ℝ} (h : Domain (x^2) p d) (hx : x^2 ≤ 1/4) (hp : 1 ≤ p) :
    ratio x p d ^ 2 ≤ 1/4 ∧ 1/2 * disc (x^2) p d ^ 2 ≤ (d+p-x^2)^2 := by
  apply h.bounds (by norm_num) (by linarith only [hx,hp,h.dpos])
  have he : p^2 ≤ (d+p-x^2)^2 := pow_le_pow_left₀ h.p_nonneg (by linarith [h.sep]) _
  nlinarith only [he,mul_le_mul_of_nonneg_left hx h.p_nonneg,
    mul_le_mul_of_nonneg_left hp h.p_nonneg]

end Secant
end FluxBound

end FluxScalar

section SpectralFactor

/-! ## Quadratic pencils on the unit circle -/

namespace FluxBound

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {U X A B R T D F : Op ι} {x p : ℝ}

/-- Positive frequency pencil, with p the square of the frequency. -/
def pen (p : ℝ) (A : Op ι) := p • (1 : Op ι) + star A * A

theorem pen_pd (hp : 0 < p) (A : Op ι) : (pen p A).PosDef :=
  (PosDef.one.smul hp).add_posSemidef (posSemidef_conjTranspose_mul_self A)

theorem pen_circ {f : ℂ → Op ι} (hf : Circ f) (p : ℝ) : Circ (fun z => pen p (f z)) :=
  (circ_const _).add (hf.star.mul hf)

theorem pencil_circ (A X : Op ι) (x : ℝ) :
    Circ (fun z : ℂ => A + z • x • X) := by
  unfold Circ
  fun_prop

theorem pen_dress (hu : U ∈ unitary (Op ι)) (p : ℝ) (A : Op ι) :
    pen p (dress U A) = dress U (pen p A) := by
  have hh : star (dress U A) = dress U (star A) := by
    rw [dress,star_mul,star_star,star_mul,← mul_assoc]; rfl
  rw [pen,pen,hh,dress_add,dress_smul,dress_one hu,dress_mul hu]

theorem unitary_ld (hu : U ∈ unitary (Op ι)) (A : Op ι) :
    ld (dress U A) = ld A := by
  rw [ld,dress,det_mul,det_mul,mul_right_comm,← det_mul,hu.2,det_one,one_mul]; rfl

omit [DecidableEq ι] in
theorem split_star (A B : Op ι) {z : ℂ} (hz : ‖z‖ = 1) :
    star (A + z • B) * (A + z • B) =
      star A*A + star B*B + (z • (star A*B) + star z • star (star A*B)) := by
  rw [star_add,star_smul,add_mul,mul_add,mul_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,smul_smul,mul_comm (star z),scalar_phase z hz,one_smul,
    star_mul,star_star]
  abel

theorem pen_factor (hx : X ∈ unitary (Op ι))
    (hc : star A * (x • X) = star B * B * (R*U))
    (hm : star R * (star B*B) * R = F)
    (hb : p • (1 : Op ι) + star A*A + x^2 • (1 : Op ι) = star B*B + F)
    {z : ℂ} (hz : ‖z‖ = 1) :
    pen p (A + z • x • X) =
      star (B * lin (R*U) z) * (B * lin (R*U) z) + (F - dress (star U) F) := by
  have hh : star (x • X) * (x • X) = x^2 • (1 : Op ι) := by
    rw [star_smul,star_trivial, Matrix.smul_mul, Matrix.mul_smul, hx.1, smul_smul,sq]
  have hh' : star (B * (R * U)) * (B * (R * U)) = dress (star U) F := by
    rw [dress,star_star,← hm,star_mul,star_mul]
    simp only [mul_assoc]
  rw [pen, lin, mul_add B, mul_one, Matrix.mul_smul, split_star _ _ hz,
    split_star _ _ hz,hh',hh,← mul_assoc (star B) B,hc,← add_assoc,← add_assoc (p • _), hb]
  abel

end FluxBound

namespace FluxBound

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℂ} {X : Op ι} {x p : ℝ}

def sqn (a : ι → ℂ) (i : ι) := ‖a i‖^2
def twist (a : ι → ℂ) (i : ι) : ℂ := star (a i) / ‖a i‖

theorem diag_unit {a : ι → ℂ} (ha : ∀ i, ‖a i‖ = 1) : diagonal a ∈ unitary (Op ι) := by
  apply diagonal_mem_unitary.mpr
  constructor
  · funext i; exact (mul_comm _ _).trans (scalar_phase _ (ha i))
  funext i; exact scalar_phase _ (ha i)

omit [Fintype ι] [DecidableEq ι] in
theorem twist_norm (hd : ∀ i, Domain (x^2) p (sqn a i)) (i : ι) : ‖twist a i‖ = 1 := by
  have h : 0 < ‖a i‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (by rw [zero_pow (by decide : 2 ≠ 0)]; exact (hd i).dpos)
  rw [twist,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_self h.ne']

theorem diag_square (a : ι → ℂ) : star (diagonal a) * diagonal a = rd (sqn a) := by
  rw [star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,rd]
  congr 1
  funext i
  rw [Pi.star_apply,mul_comm, Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem twist_polar (hd : ∀ i, Domain (x^2) p (sqn a i)) :
    star (diagonal a) = rd (fun i => Real.sqrt (sqn a i)) * diagonal (twist a) := by
  rw [star_eq_conjTranspose,diagonal_conjTranspose,rd,diagonal_mul_diagonal]
  congr 1
  funext i
  have h : 0 < ‖a i‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (by rw [zero_pow (by decide : 2 ≠ 0)]; exact (hd i).dpos)
  rw [twist, sqn,Real.sqrt_sq (norm_nonneg _),Pi.star_apply,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]

theorem twist_flat (hd : ∀ i, Domain (x^2) p (sqn a i)) (f : ι → ℝ) :
    dress (star (diagonal (twist a) * 1)) (rd f) = rd f := by
  have hu := diag_unit (twist_norm hd)
  have he : Commute (rd f) (diagonal (twist a)) := by
    rw [Commute,SemiconjBy,rd,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  rw [mul_one, dress, star_star,mul_assoc,he.eq,← mul_assoc,hu.1,one_mul]

theorem twist_dist (hd : ∀ i, Domain (x^2) p (sqn a i)) (f : ι → ℝ)
    (hx : X ∈ unitary (Op ι)) :
    hs (rd f - dress (diagonal (twist a) * X) (rd f)) =
      ∑ i, ∑ j, ‖X i j‖^2 * (f i - f j)^2 := by
  rw [hs_diag_dist f ((unitary _).mul_mem (diag_unit (twist_norm hd)) hx)]
  simp [diagonal_mul,twist_norm hd]

theorem norm_ratio_lt (hd : ∀ i, Domain (x^2) p (sqn a i)) (hx : X ∈ unitary (Op ι)) :
    ‖rd (fun i => ratio x p (sqn a i)) * X‖ < 1 := by
  rw [CStarRing.norm_mul_coe_unitary _ (⟨X,hx⟩ : unitary (Op ι)),rd,l2_opNorm_diagonal,
    pi_norm_lt_iff (by norm_num : (0:ℝ)<1)]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [sq_abs, one_pow]; exact (hd i).small)

end FluxBound

namespace FluxBound

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℂ} {X : Op ι} {x p : ℝ}

def top (x p : ℝ) (a : ι → ℂ) (i : ι) := Real.sqrt (hi (x^2) p (sqn a i))
def invTop (x p : ℝ) (a : ι → ℂ) (i : ι) := (top x p a i)⁻¹

theorem top_inv (hd : ∀ i, Domain (x^2) p (sqn a i)) :
    rd (top x p a) * rd (invTop x p a) = 1 := by
  rw [rd_mul]
  have he (i : ι) : top x p a i * invTop x p a i = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i).hpos).ne'
  simp_rw [he]
  simp [rd]

theorem inv_diag (hd : ∀ i, Domain (x^2) p (sqn a i)) :
    rd (invTop x p a) * star (rd (invTop x p a)) =
      rd (fun i => (1-ratio x p (sqn a i)^2) * wt (x^2) p (sqn a i)) := by
  rw [rd_star,rd_mul]
  congr 1
  funext i
  rw [(hd i).zero_mode,invTop,← mul_inv,top, Real.mul_self_sqrt (hd i).hpos.le]

theorem top_sq (hd : ∀ i, Domain (x^2) p (sqn a i)) :
    star (rd (top x p a)) * rd (top x p a) = rd (fun i => hi (x^2) p (sqn a i)) := by
  rw [rd_star,rd_mul]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hd i).hpos.le

theorem pen_cross (hd : ∀ i, Domain (x^2) p (sqn a i)) (X : Op ι) :
    star (diagonal a) * (x • X) = star (rd (top x p a)) * rd (top x p a) *
      (rd (fun i => ratio x p (sqn a i)) * (diagonal (twist a)*X)) := by
  rw [twist_polar hd,top_sq hd,← mul_assoc _ (rd _) _,rd_mul,
    Matrix.mul_smul,mul_assoc,← Matrix.smul_mul]
  congr 1
  rw [rd,rd,← diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply,Complex.real_smul,ratio, mul_div_cancel₀ _ (hd i).hpos.ne',
    Complex.ofReal_mul]

theorem pen_corner (hd : ∀ i, Domain (x^2) p (sqn a i)) :
    let R := rd (fun i => ratio x p (sqn a i))
    star R * (star (rd (top x p a)) * rd (top x p a)) * R =
      rd (fun i => lo (x^2) p (sqn a i)) := by
  dsimp only
  rw [top_sq hd,rd_star,rd_mul,rd_mul]
  congr 1
  funext i
  rw [mul_right_comm,← sq,(hd i).ratio_sq,div_mul_cancel₀ _ (hd i).hpos.ne']

theorem pen_balance (hd : ∀ i, Domain (x^2) p (sqn a i)) :
    p • (1 : Op ι) + star (diagonal a)*diagonal a + x^2 • (1 : Op ι) =
      star (rd (top x p a)) * rd (top x p a) + rd (fun i => lo (x^2) p (sqn a i)) := by
  rw [top_sq hd,diag_square,← rd_const,← rd_const,← rd_add,← rd_add,← rd_add]
  congr 1
  funext i
  rw [sum_hilo,add_comm p]

theorem diagonal_factor (hd : ∀ i, Domain (x^2) p (sqn a i))
    (hx : X ∈ unitary (Op ι)) {z : ℂ} (hz : ‖z‖ = 1) :
    let U := diagonal (twist a)*X
    let T := rd (fun i => ratio x p (sqn a i))*U
    let B := rd (top x p a) * lin T z
    let F := rd (fun i => lo (x^2) p (sqn a i))
    pen p (diagonal a + z • x • X) = star B*B + (F - dress (star U) F) :=
  pen_factor hx (pen_cross hd X) (pen_corner hd) (pen_balance hd) hz

end FluxBound

namespace FluxBound

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℂ} {X : Op ι} {x p l : ℝ}

def logP (p x : ℝ) (A X : Op ι) :=
  av (fun z => ld (pen p (A + z • x • X)))

theorem reference_log (hp : 0 < p) (hd : ∀ i, Domain (x^2) p (sqn a i)) :
    logP p x (diagonal a) 1 = 2 * ld (rd (top x p a)) := by
  have hx : (1 : Op ι) ∈ unitary (Op ι) := (unitary _).one_mem
  have hu := (unitary _).mul_mem (diag_unit (twist_norm hd)) hx
  refine av_factor (norm_ratio_lt hd hu) (top_inv hd) (fun _ _ => pen_pd hp _) ?_
  intro z hz
  have he := diagonal_factor hd hx hz
  dsimp only at he
  rwa [twist_flat hd,sub_self,add_zero] at he

theorem diagonal_loss (hp : 0 < p) (hd : ∀ i, Domain (x^2) p (sqn a i))
    (hx : X ∈ unitary (Op ι)) (hl : 0 < l) (hl' : l ≤ 1)
    (hr : ∀ i, ratio x p (sqn a i) ^ 2 ≤ l) :
    logP p x (diagonal a) X + p*x^2/2 * ((1-l)/(1+l)) *
      (∑ i, ∑ j, ‖X i j‖^2 * (wt (x^2) p (sqn a i) - wt (x^2) p (sqn a j))^2) ≤
    logP p x (diagonal a) 1 := by
  rw [reference_log hp hd,← twist_dist hd (fun i => wt (x^2) p (sqn a i)) hx]
  have hu := (unitary _).mul_mem (diag_unit (twist_norm hd)) hx
  apply log_loss hu (norm_ratio_lt hd hu) (top_inv hd) (pen_circ (pencil_circ _ _ _) _)
    (fun _ _ => pen_pd hp _) (fun _ hz => diagonal_factor hd hx hz) (inv_diag hd) hr hl hl'
    (by positivity)
  · exact fun i => add_nonneg (hd i).low (mul_nonneg (by positivity) (hd i).wpos.le)
  exact fun i j => (hd i).comp (hd j)

theorem diagonal_le (hp : 0 < p) (hd : ∀ i, Domain (x^2) p (sqn a i))
    (hx : X ∈ unitary (Op ι)) :
    logP p x (diagonal a) X ≤ logP p x (diagonal a) 1 := by
  simpa using diagonal_loss hp hd hx (show (0 : ℝ) < 1 by norm_num) le_rfl
    (fun i => (hd i).small.le)

end FluxBound

end SpectralFactor

end Kitaev
