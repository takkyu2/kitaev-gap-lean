module

public import Kitaev.SpinLift

/-!
# Polar rotation and the finite-volume winding error

This module constructs the generator of the polar unitary factor, shows that the trace of
a short polynomial cannot wind around the torus, bounds the geometric remainder, and
transfers the resulting spectral bounds back to the physical spin Hamiltonian.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Polar

/-! ## Singular values and the real polar factor -/

namespace Polar
open scoped MatrixOrder
open FluxBound

section Entries
variable {d : Type} [Fintype d] [DecidableEq d] {U A : Op d} {ρ : ℝ}

omit [DecidableEq d] in
theorem dress_star (U A : Op d) : dress U (star A) = star (dress U A) := by
  simp [dress,mul_assoc]

theorem dress_pow (hu : U ∈ unitary (Op d)) (A : Op d) (n : ℕ) :
    dress U (A^n) = dress U A ^ n := by
  induction n with
  | zero => simp [dress_one hu]
  | succ n ih => rw [pow_succ, dress_mul hu,ih,pow_succ]

omit [DecidableEq d] in
theorem dress_sum {α : Type} (U : Op d) (f : α → Op d) (s : Finset α) :
    dress U (∑ i ∈ s, f i) = ∑ i ∈ s, dress U (f i) := by
  simp only [dress,Finset.mul_sum,Finset.sum_mul]

omit [DecidableEq d] in
theorem atD_square (A : Op d) (i : d) :
    atD (star A * A) i = ∑ j, ‖A j i‖^2 := by
  simp only [atD, Matrix.mul_apply, Matrix.star_apply,Complex.star_def,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]

omit [DecidableEq d] in
theorem entry_sq (A : Op d) (j i : d) : ‖A j i‖^2 ≤ atD (star A * A) i := by
  rw [atD_square]
  exact Finset.single_le_sum (f := fun k => ‖A k i‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)

theorem entry_norm [Nonempty d] (A : Op d) (j i : d) : ‖A j i‖ ≤ ‖A‖ := by
  have he : star A * A ≤ algebraMap ℝ (Op d) (‖A‖^2) := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _)).mp
    rw [CStarRing.norm_star_mul_self,sq]
  rw [Algebra.algebraMap_eq_smul_one,← rd_const] at he
  have ht := (entry_sq A j i).trans (atD_mono he i)
  rw [atD_rd] at ht
  nlinarith [norm_nonneg A]

theorem near_diag [Nonempty d] (h : ‖A - 1‖ ≤ ρ) (hu : U ∈ unitary (Op d)) (i : d) :
    1-ρ ≤ atD (dress U A) i := by
  have he := entry_norm (dress U (A-1)) i i
  rw [norm_dress hu, dress_sub,dress_one hu,Matrix.sub_apply,Matrix.one_apply_eq] at he
  have hr := ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (he.trans h)
  simp only [Complex.sub_re,Complex.one_re] at hr
  unfold atD
  linarith

def basis (A : Op d) : Op d := (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvectorUnitary

theorem basis_unit (A : Op d) : basis A ∈ unitary (Op d) :=
  (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvectorUnitary.property

theorem gram (A : Op d) : star A * A = dress (basis A) (rd (sqvals A)) :=
  (posSemidef_conjTranspose_mul_self A).isHermitian.spectral_theorem

theorem sq_lower [Nonempty d] (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) (i : d) :
    (1-ρ)^2 ≤ sqvals A i := by
  have hu := star_unit (basis_unit A)
  have he := (near_diag h hu i).trans (Complex.re_le_norm _)
  have hs := (pow_le_pow_left₀ (sub_nonneg.mpr hr.le) he 2).trans
    (entry_sq (dress (star (basis A)) A) i i)
  rw [← dress_star,← dress_mul hu,gram,dress_cancel' (basis_unit _),atD_rd] at hs
  exact hs

theorem near_norm [Nonempty d] (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) : ‖A‖ ≤ 2 := by
  have he := norm_add_le (A-1) 1
  rw [sub_add_cancel,norm_one] at he
  linarith

end Entries
end Polar

namespace Polar
open scoped MatrixOrder
open FluxBound

section Factors
variable {d : Type} [Fintype d] [DecidableEq d] {A : Op d} {ρ : ℝ}

def sv (A : Op d) (i : d) := Real.sqrt (sqvals A i)

def root (A : Op d) := dress (basis A) (rd (sv A))

def invr (A : Op d) := dress (basis A) (rd (fun i => (sv A i)⁻¹))

def ortho (A : Op d) := A * invr A

theorem sv_sq (A : Op d) (i : d) : sv A i ^ 2 = sqvals A i :=
  Real.sq_sqrt (sqvals_nonneg _ _)

theorem root_star (A : Op d) : star (root A) = root A := by
  rw [root,← dress_star,rd_star]

theorem invr_star (A : Op d) : star (invr A) = invr A := by
  rw [invr,← dress_star,rd_star]

theorem root_gram (A : Op d) : root A * root A = star A * A := by
  rw [root,← dress_mul (basis_unit A),rd_mul,gram]
  simp only [← sq,sv_sq]

theorem trace_root (A : Op d) : trace (root A) = (sumSingular A : ℂ) := by
  rw [root,dress,trace_mul_cycle, (basis_unit A).1, one_mul]
  simp [rd,trace,sumSingular,sv,sqvals]

variable [Nonempty d]

theorem sv_bounds (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) (i : d) : 1-ρ ≤ sv A i ∧ sv A i ≤ 2 := by
  have hz : 0 ≤ sv A i := Real.sqrt_nonneg _
  have hs := sv_sq A i
  have hl := sq_lower h hr i
  have hu := (sqvals_bound A i).trans (pow_le_pow_left₀ (norm_nonneg _) (near_norm h hr) 2)
  constructor <;> nlinarith

theorem root_bounds (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) :
    (1-ρ) • (1 : Op d) ≤ root A ∧ root A ≤ (2 : ℝ) • (1 : Op d) := by
  have hl := dress_mono (basis A) (rd_mono (h := fun _ => 1-ρ)
    (g := sv A) fun i => (sv_bounds h hr i).1)
  have hu := dress_mono (basis A) (rd_mono (h := sv A)
    (g := fun _ => 2) fun i => (sv_bounds h hr i).2)
  rw [rd_const,dress_smul,dress_one (basis_unit _)] at hl hu
  exact ⟨hl,hu⟩

theorem invr_root (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) : invr A * root A = 1 := by
  have hp (i : d) : 0 < sv A i := (sub_pos.mpr hr).trans_le (sv_bounds h hr i).1
  rw [invr,root,← dress_mul (basis_unit A), rd_mul]
  simp only [inv_mul_cancel₀ (hp _).ne',rd_const,one_smul,dress_one (basis_unit A)]

theorem polar (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) : ortho A * root A = A := by
  rw [ortho,mul_assoc,invr_root h hr,mul_one]

theorem ortho_unit (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) : ortho A ∈ unitary (Op d) := by
  suffices star (ortho A) * ortho A = 1 from ⟨this,mul_eq_one_comm.mp this⟩
  rw [ortho,star_mul,invr_star,← mul_assoc,mul_assoc _ (star A),← root_gram,← mul_assoc,
    invr_root h hr,one_mul,mul_eq_one_comm.mp (invr_root h hr)]

end Factors
end Polar

end Polar

section Generator

namespace Polar
open scoped MatrixOrder
open FluxBound

/-- Half the lower bound on the least singular value. -/
def β (ρ : ℝ) := (1-ρ)/2

/-- A uniform contraction factor for the logarithm series. -/
def rate (ρ : ℝ) := Real.sqrt (1 - β ρ ^ 2)

section Angle
variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {U A : Op d} {ρ : ℝ}

theorem polar_real_part (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1)
    (hu : U ∈ unitary (Op d)) {z : d → ℂ} (he : ortho A = dress U (diagonal z)) (i : d) :
    β ρ ≤ (z i).re := by
  let G := dress (star U) (root A)
  have hg : star G = G := by rw [show G = _ from rfl,← dress_star,root_star]
  have hz : (G i i).im = 0 := by
    have he := congrArg (fun B : Op d => (B i i).im) hg
    simp only [Matrix.star_apply,Complex.star_def,Complex.conj_im] at he
    linarith
  have hg₀ : 1-ρ ≤ atD G i ∧ atD G i ≤ 2 := by
    obtain ⟨hl,ht⟩ := root_bounds h hr
    have hl' := dress_mono (star U) hl
    have ht' := dress_mono (star U) ht
    rw [dress_smul,dress_one (star_unit hu),← rd_const] at hl' ht'
    exact ⟨by simpa using atD_mono hl' i,by simpa using atD_mono ht' i⟩
  have ht := near_diag h (star_unit hu) i
  rw [← polar h hr, dress_mul (star_unit hu), he, dress_cancel' hu] at ht
  change 1-ρ ≤ ((diagonal z * G) i i).re at ht
  rw [Matrix.diagonal_mul,Complex.mul_re,hz,mul_zero,sub_zero] at ht
  change 1-ρ ≤ (z i).re * atD G i at ht
  have hp : 0 < (z i).re := pos_of_mul_pos_left ((sub_pos.mpr hr).trans_le ht)
    ((sub_nonneg.mpr hr.le).trans hg₀.1)
  unfold β
  nlinarith [mul_le_mul_of_nonneg_left hg₀.2 hp.le]

omit [Nonempty d] in
theorem unit_rate {z : ℂ} (hz : ‖z‖ = 1) (hr : ρ < 1) (hp : β ρ ≤ z.re) :
    ‖1 - (β ρ : ℂ) * z‖ ≤ rate ρ := by
  have hb : 0 < β ρ := by unfold β; linarith
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal,
    Complex.normSq_one,Complex.normSq_eq_norm_sq,hz]
  simp only [one_mul,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left hp hb.le]

omit [Nonempty d] in
theorem rate_lt (hr : ρ < 1) : rate ρ < 1 := by
  apply (Real.sqrt_lt' zero_lt_one).mpr
  have hp : 0 < β ρ := by unfold β; linarith
  nlinarith [sq_pos_of_pos hp]

def core (ρ : ℝ) (A : Op d) := (1 : Op d) - β ρ • A

omit [Nonempty d] in
theorem core_diag (hu : U ∈ unitary (Op d)) (z : d → ℂ) (ρ : ℝ) :
    core ρ (dress U (diagonal z)) = dress U (diagonal (fun i => 1 - (β ρ : ℂ) * z i)) := by
  have he : diagonal (fun i => 1 - (β ρ : ℂ) * z i) =
      (1 : Op d) - β ρ • diagonal z := by
    ext i j
    by_cases hij : i = j <;> simp [hij,Complex.real_smul]
  rw [he,dress_sub,dress_one hu,dress_smul,core]

theorem core_norm (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) : ‖core ρ (ortho A)‖ ≤ rate ρ := by
  obtain ⟨U,hu,z,hz,he⟩ := unitary_spectral (ortho_unit h hr)
  rw [he,core_diag hu,norm_dress hu,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    unit_rate (hz i) hr (polar_real_part h hr hu he i)

end Angle
end Polar

namespace Polar
open FluxBound
open NormedSpace

section Generator
variable {d : Type} [Fintype d] [DecidableEq d] {U A : Op d} {ρ : ℝ}

def mercator (P : Op d) := ∑' n : ℕ, ((n : ℝ)⁻¹) • P ^ n

def generator (ρ : ℝ) (A : Op d) :=
  -(mercator (core ρ (ortho A))) - Real.log (β ρ) • (1 : Op d)

omit [Fintype d] [DecidableEq d] in
theorem mercator_sum {z : d → ℂ} (h : ∀ i, ‖z i‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ)⁻¹) • z ^ n) (fun i => -Complex.log (1 - z i)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he := Complex.hasSum_taylorSeries_neg_log (h i)
  rw [HasSum] at he
  simp only [Finset.sum_apply,Pi.smul_apply, Pi.pow_apply,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,mul_comm (_⁻¹ : ℂ),← div_eq_mul_inv]
  exact he

theorem mercator_diag (hu : U ∈ unitary (Op d)) {z : d → ℂ} (h : ∀ i, ‖z i‖ < 1) :
    mercator (dress U (diagonal z)) =
    dress U (diagonal (fun i => -Complex.log (1 - z i))) := by
  have he := (((mercator_sum h).matrix_diagonal.mul_left U).mul_right (star U))
  rw [mercator]
  apply HasSum.tsum_eq
  simpa only [← dress.eq_def, Matrix.diagonal_smul,← Matrix.diagonal_pow,dress_smul,dress_pow hu] using he

theorem generator_diag [Nonempty d] (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1)
    (hu : U ∈ unitary (Op d)) {z : d → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (he : ortho A = dress U (diagonal z)) :
    generator ρ A = dress U (diagonal (fun i => Complex.log (z i))) := by
  have hb : 0 < β ρ := by unfold β; linarith
  have hk (i : d) : ‖1 - (β ρ : ℂ) * z i‖ < 1 :=
    (unit_rate (hz i) hr (polar_real_part h hr hu he i)).trans_lt (rate_lt hr)
  rw [generator,he,core_diag hu,mercator_diag hu hk]
  have he' (i : d) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz i]; norm_num)
  have hm : diagonal (fun i => -Complex.log (1 - (1 - (β ρ : ℂ) * z i))) =
      (-(Real.log (β ρ) • (1 : Op d) + diagonal (fun i => Complex.log (z i)))) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Complex.log_ofReal_mul hb (he' i),Complex.real_smul]
    simp [hij]
  have hneg (M : Op d) : dress U (-M) = -dress U M := by simp [dress]
  rw [hm,hneg,neg_neg,dress_add,dress_smul,dress_one hu,add_sub_cancel_left]

theorem generator_skew [Nonempty d] (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) :
    star (generator ρ A) = -generator ρ A := by
  obtain ⟨U,hu,z,hz,he⟩ := unitary_spectral (ortho_unit h hr)
  have hs : star (diagonal (fun i => Complex.log (z i))) =
      -diagonal (fun i => Complex.log (z i)) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp only [Matrix.star_apply,Matrix.neg_apply,diagonal_apply_eq, Complex.star_def]
      apply Complex.ext <;> simp [Complex.log_re,hz]
    simp [Matrix.star_apply, hij,Ne.symm hij]
  rw [generator_diag h hr hu hz he,← dress_star,hs]
  simp only [dress,mul_neg,neg_mul]

theorem generator_exp [Nonempty d] (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) :
    exp (generator ρ A) = ortho A := by
  obtain ⟨U,hu,z,hz,he⟩ := unitary_spectral (ortho_unit h hr)
  have hd : exp (fun i => Complex.log (z i)) = z := by
    funext i
    have he' := NormedSpace.map_exp (Pi.evalRingHom (fun _ : d => ℂ) i)
      (continuous_apply i) (fun i => Complex.log (z i))
    exact he'.trans (by rw [← Complex.exp_eq_exp_ℂ]
                        exact Complex.exp_log (norm_ne_zero_iff.mp (by rw [hz i]; norm_num)))
  rw [generator_diag h hr hu hz he,he,dress,dress,← Matrix.inv_eq_left_inv hu.1,
    Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ hu.2),Matrix.exp_diagonal,hd]

end Generator
end Polar

end Generator

section SpinPolar

namespace Polar
open scoped MatrixOrder

section RealFactors
variable {d : Type} [Fintype d] [DecidableEq d] {A : Op d} {ρ : ℝ}

theorem root_pos (A : Op d) : 0 ≤ root A := FluxBound.dress_nonneg _
  (FluxBound.rd_pos fun _ => Real.sqrt_nonneg _)

theorem root_symm (hA : Aᵀ = star A) : (root A)ᵀ = root A := by
  have h₀ : 0 ≤ (root A)ᵀ := (root_pos A).posSemidef.transpose.nonneg
  have he : (root A)ᵀ ^ 2 = root A ^ 2 := by
    rw [← Matrix.transpose_pow,sq,root_gram,← hA,Matrix.transpose_mul,Matrix.transpose_transpose]
  exact (CFC.sqrt_sq _ h₀).symm.trans ((congrArg CFC.sqrt he).trans (CFC.sqrt_sq _ (root_pos A)))

variable [Nonempty d]

theorem invr_symm (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) (hA : Aᵀ = star A) : (invr A)ᵀ = invr A := by
  apply Eq.symm
  apply left_inv_eq_right_inv (invr_root h hr)
  have he := congrArg Matrix.transpose (invr_root h hr)
  rwa [Matrix.transpose_mul,Matrix.transpose_one,root_symm hA] at he

theorem ortho_real (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) (hA : Aᵀ = star A) :
    (ortho A)ᵀ = star (ortho A) := by
  rw [ortho,Matrix.transpose_mul,star_mul,invr_symm h hr hA,invr_star,hA]

theorem generator_antisym (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) (hA : Aᵀ = star A) :
    (generator ρ A)ᵀ = -generator ρ A := by
  rw [← generator_skew h hr]
  simp only [generator,mercator,core,Matrix.transpose_sub,Matrix.transpose_neg,
    Matrix.transpose_tsum,Matrix.transpose_smul,Matrix.transpose_pow,Matrix.transpose_one,
    ortho_real h hr hA,star_sub,star_neg,tsum_star,star_smul,star_trivial,star_pow,star_one]

end RealFactors
end Polar

namespace Paths
open Polar NormedSpace
open scoped MatrixOrder

section SpinPolar
variable {L : ℕ} [NeZero L] {x y ρ : ℝ}

def modulus (L : ℕ) [NeZero L] (x y : ℝ) : Mat L := fun g => root (coupling L x y g)

def angle (L : ℕ) [NeZero L] (ρ x y : ℝ) : Mat L :=
  fun g => generator ρ (coupling L x y g)

def spinRot (L : ℕ) [NeZero L] (ρ x y : ℝ) := exp (rotor L (angle L ρ x y))

theorem coupling_norm (g : Gauge L) (x y : ℝ) :
    ‖coupling L x y g - 1‖ ≤ |x| + |y| := by
  simp only [coupling,Pi.add_apply, Pi.smul_apply,Pi.one_apply, add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,CStarRing.norm_of_mem_unitary (shift_unit false g),
    CStarRing.norm_of_mem_unitary (shift_unit true g)]
  simp

omit [NeZero L] in
theorem shift_real (g : Gauge L) (a : Bool) : (shift L a g)ᵀ = star (shift L a g) := by
  ext i j : 1
  simp only [Matrix.transpose_apply,Matrix.star_apply,shift,FluxBound.shift_entry]
  split <;> simp [FluxBound.sg_star]

theorem coupling_real (g : Gauge L) (x y : ℝ) : (coupling L x y g)ᵀ = star (coupling L x y g) := by
  simp only [coupling,Pi.add_apply,Pi.smul_apply,Pi.one_apply,Matrix.transpose_add,transpose_one,
    transpose_smul,shift_real,star_add,star_one,star_smul,Complex.star_def,Complex.conj_ofReal]

theorem modulus_symm (L : ℕ) [NeZero L] (x y : ℝ) : Sym (modulus L x y) :=
  fun g => root_symm (coupling_real g x y)

theorem angle_antisym (L : ℕ) [NeZero L] (ht : |x| + |y| ≤ ρ) (hr : ρ < 1) :
    Antisym (angle L ρ x y) :=
  fun g => generator_antisym ((coupling_norm g _ _).trans ht) hr (coupling_real _ _ _)

theorem angle_skew (L : ℕ) [NeZero L] (ht : |x| + |y| ≤ ρ) (hr : ρ < 1) :
    star (angle L ρ x y) = -angle L ρ x y :=
  funext fun g => generator_skew ((coupling_norm g _ _).trans ht) hr

theorem spinRot_unit (L : ℕ) [NeZero L] (ht : |x| + |y| ≤ ρ) (hr : ρ < 1) :
    spinRot L ρ x y ∈ unitary (Obs L) := exp_unit_skew (rotor_skew (angle_skew _ ht hr))

theorem exp_eval (M : Mat L) (g : Gauge L) : (exp M) g = exp (M g) := by
  let : NormedAlgebra ℚ (Op (Cell L)) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Gauge L => Op (Cell L)) g)
    (continuous_apply g) M

theorem coupling_polar (L : ℕ) [NeZero L] (ht : |x| + |y| ≤ ρ) (hr : ρ < 1) :
    exp (angle L ρ x y) * modulus L x y = coupling L x y := by
  funext g
  have h := (coupling_norm g _ _).trans ht
  rw [Pi.mul_apply,exp_eval,angle,modulus,generator_exp h hr,polar h hr]

def matterTerm (L : ℕ) [NeZero L] (x y : ℝ) := (2 : ℝ) • matter L (modulus L x y)

def actual (x y : ℝ) (g : Gauge L) := sumSingular (coupling L x y g)

theorem rotate_free (L : ℕ) [NeZero L] (ht : |x| + |y| ≤ ρ) (hr : ρ < 1) :
    dress (star (spinRot L ρ x y)) (quad L (coupling L x y)) =
    matterTerm L x y - potential L (actual x y) := by
  have he := rotate (angle_antisym L ht hr) (angle_skew L ht hr) (modulus L x y)
  rw [coupling_polar L ht hr,(modulus_symm L x y).normal_form] at he
  simp only [modulus,trace_root] at he
  rw [dress,star_star]
  exact he

end SpinPolar
end Paths

namespace Paths
open Polar
open scoped MatrixOrder

section Bulk
variable {L : ℕ} [NeZero L] {x y ρ : ℝ}

/-- No boundary correction is included here. -/
def bulk (L : ℕ) [NeZero L] (x y : ℝ) :=
  matterTerm L x y + fluxTerm L x y - (baseline L x y) • (1 : Obs L)

def gap (ρ x y : ℝ) := min (2 * (1-ρ)) (2 * tension x y)

theorem tension_pos (hne : x*y ≠ 0) : 0 < tension x y := by
  have hp := sq_pos_of_ne_zero hne
  rw [mul_pow] at hp
  unfold tension
  split <;> positivity

theorem matter_bound (L : ℕ) [NeZero L] (ht : |x| + |y| ≤ ρ) (hr : ρ < 1) :
    (2 * (1-ρ)) • Q L ≤ matterTerm L x y := by
  rw [matterTerm, mul_smul]
  exact smul_le_smul_of_nonneg_left (matter_lower
    (fun g => (root_bounds ((coupling_norm g x y).trans ht) hr).1)) (by norm_num)

theorem charge_bound (hL : 2 ≤ L) (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) :
    reference L (2 * (1-ρ)) (tension x y) ≤ matterTerm L x y + fluxTerm L x y :=
  add_le_add (matter_bound L ht hr) (flux_lower hL (ht.trans_lt hr))

theorem bulk_isolated (hL : 2 ≤ L) (hl : Even L) (ht : |x|+|y| ≤ ρ) (hr : ρ < 1)
    (hne : x*y ≠ 0) : Isolated (bulk L x y) (code L) (-baseline L x y) (gap ρ x y) := by
  have hg : 0 < gap ρ x y := lt_min (by linarith) (by have := tension_pos hne; positivity)
  refine ⟨?_,code_proj _,code_rank hL hl,hg,?_,?_⟩
  · have hm : 0 ≤ matterTerm L x y :=
      (smul_nonneg (show 0 ≤ 2 * (1-ρ) by linarith)
        (Q_nonneg L)).trans (matter_bound L ht hr)
    exact (hm.posSemidef.isHermitian.add (pot_herm _)).sub
      (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  · rw [bulk,sub_mul,add_mul,matterTerm,Matrix.smul_mul,matter_code,smul_zero,
      flux_code hL (ht.trans_lt hr),add_zero,zero_sub,neg_smul,Matrix.smul_mul,one_mul]
  · rw [bulk,neg_smul,add_comm,sub_eq_add_neg]
    exact add_le_add_left ((reference_lower hl hg.le (min_le_left _ _) (min_le_right _ _)).trans
      (charge_bound hL ht hr)) _

theorem bulk_error (L : ℕ) [NeZero L] (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) :
    dress (star (spinRot L ρ x y)) (quad L (coupling L x y)) - bulk L x y =
    potential L (fun g => averaged x y g - actual x y g) := by
  have he : fluxTerm L x y =
      (baseline L x y) • (1 : Obs L) - potential L (averaged x y) := by
    rw [← pot_const,← map_sub]; rfl
  rw [rotate_free L ht hr,bulk,he,
    show (fun g : Gauge L => averaged x y g - actual x y g) =
      averaged x y - actual x y from rfl, map_sub]
  abel

end Bulk
end Paths

end SpinPolar

section Taylor

/-! ## A polynomial inverse square root with a geometric remainder

The derivative of sqrt(1-t) times the truncated series collapses to one
monomial divided by sqrt(1-t). This gives a remainder with no degree factor.
-/
namespace Polar
open Real Set

def coeff (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (((k : ℝ) + 1/2) / ((k : ℝ) + 1))

theorem coeff_zero : coeff 0 = 1 := by simp [coeff]

theorem coeff_succ (n : ℕ) :
    coeff (n+1) = ((n : ℝ) + 1/2) * coeff n / (n+1) := by
  rw [coeff, coeff, Finset.prod_range_succ]
  ring

theorem coeff_next (n : ℕ) : coeff (n+1) * (n+1 : ℝ) = (n + (1:ℝ)/2) * coeff n := by
  rw [coeff_succ,div_mul_cancel₀ _ (by positivity)]

theorem coeff_bound (n : ℕ) : 0 ≤ coeff n ∧ coeff n ≤ 1 := by
  induction n with
  | zero => simp [coeff_zero]
  | succ n ih =>
    rw [coeff_succ]
    have := ih.1
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [ih.2, Nat.cast_nonneg (α := ℝ) n]

def approxInv (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range (n+1), coeff k * t^k

def rel (n : ℕ) (t : ℝ) := √(1-t) * approxInv n t

theorem rel_zero (n : ℕ) : rel n 0 = 1 := by
  simp [rel,approxInv,zero_pow_eq,coeff_zero]

theorem rel_deriv (n : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (rel n) (-((n:ℝ)+1/2) * coeff n * t^n / √(1-t)) t := by
  have hp : 0 < 1-t := sub_pos.mpr ht
  have hu := Real.sqrt_pos.mpr hp
  have hs : HasDerivAt (fun s : ℝ => √(1-s)) (-1 / (2 * √(1-t))) t := by
    simpa using ((hasDerivAt_id' t).const_sub (1:ℝ)).sqrt hp.ne'
  induction n with
  | zero =>
    have he : rel 0 = fun t => √(1-t) := by funext s; simp [rel,approxInv,coeff_zero]
    rw [he]
    convert hs using 1
    simp [coeff_zero]; ring
  | succ n ih =>
    have he : rel (n+1) = fun t => rel n t + √(1-t) * (coeff (n+1)*t^(n+1)) := by
      funext t
      rw [rel,approxInv,Finset.sum_range_succ,mul_add]
      rfl
    rw [he]
    have hg := ih.add (hs.mul ((hasDerivAt_pow (n+1) t).const_mul (coeff (n+1))))
    convert hg using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    field_simp
    rw [Real.sq_sqrt hp.le]
    linear_combination (-2*t^n) * coeff_next n

end Polar

namespace Polar
open Real Set

theorem rel_bounds (n : ℕ) {t : ℝ} (h₀ : 0 ≤ t) (ht : t < 1) :
    0 ≤ 1 - rel n t ∧ 1 - rel n t ≤ t^(n+1) / √(1-t) := by
  let f (x : ℝ) := -((n:ℝ)+1/2) * coeff n * x^n / √(1-x)
  let b (x : ℝ) := rel n x + x^(n+1) / √(1-t)
  let g (x : ℝ) := f x + ((n:ℝ)+1) * x^n / √(1-t)
  have hf (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt (rel n) (f x) x :=
    rel_deriv n (hx.2.trans_lt ht)
  have hg (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt b (g x) x := by
    have hh := (hf x hx).add ((hasDerivAt_pow (n+1) x).div_const (√(1-t)))
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hh
    exact hh
  have hu : AntitoneOn (rel n) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f) (convex_Icc _ _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx₀ : 0 ≤ x := (interior_subset (s := Icc 0 t) hx).1
    have hc := (coeff_bound n).1
    dsimp [f]
    rw [neg_mul,neg_mul,neg_div,neg_nonpos]
    positivity
  have hl : MonotoneOn b (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    obtain ⟨hx₀,hx₁⟩ := interior_subset (s := Icc 0 t) hx
    have hc := (coeff_bound n).1
    dsimp [g,f]
    rw [neg_mul,neg_mul,neg_div,← sub_eq_neg_add, sub_nonneg]
    refine div_le_div₀ (by positivity) ?_ (Real.sqrt_pos.mpr (sub_pos.mpr ht)) (Real.sqrt_le_sqrt (by linarith))
    exact mul_le_mul_of_nonneg_right (by nlinarith [(coeff_bound n).2,Nat.cast_nonneg (α := ℝ) n])
      (pow_nonneg hx₀ n)
  have h₁ := hu (left_mem_Icc.mpr h₀) (right_mem_Icc.mpr h₀) h₀
  have h₂ := hl (left_mem_Icc.mpr h₀) (right_mem_Icc.mpr h₀) h₀
  simp only [b,rel_zero,zero_pow (Nat.succ_ne_zero n),zero_div,add_zero] at h₁ h₂
  constructor <;> linarith

def q (ρ : ℝ) := 1 - β ρ ^ 2

theorem q_pos {ρ : ℝ} (h : 0 ≤ ρ) (hu : ρ < 1) : 0 < q ρ := by
  unfold q β
  nlinarith

theorem q_lt {ρ : ℝ} (hu : ρ < 1) : q ρ < 1 := by
  unfold q β
  nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]

def param (s : ℝ) := 1 - s^2/4

theorem param_sqrt {s : ℝ} (hs : 0 ≤ s) : √(1-param s) = s/2 := by
  rw [param,sub_sub_cancel,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hs]
  norm_num

theorem param_bounds {s ρ : ℝ} (hr : ρ < 1) (h : 1-ρ ≤ s ∧ s ≤ 2) :
    0 ≤ param s ∧ param s ≤ q ρ := by
  unfold param q β
  constructor <;> nlinarith [h.1,h.2]

theorem root_remainder (n : ℕ) {s ρ : ℝ} (hr : ρ < 1) (h : 1-ρ ≤ s ∧ s ≤ 2) :
    |s - (s^2/2) * approxInv n (param s)| ≤ 2 * q ρ ^ (n+1) := by
  have hs := (sub_pos.mpr hr).trans_le h.1
  obtain ⟨h₀,hq⟩ := param_bounds hr h
  obtain ⟨hl,hu⟩ := rel_bounds n h₀ (hq.trans_lt (q_lt hr))
  have he : s - (s^2/2) * approxInv n (param s) = s * (1 - rel n (param s)) := by
    rw [rel,param_sqrt hs.le]
    ring
  rw [he,abs_of_nonneg (mul_nonneg hs.le hl)]
  rw [param_sqrt hs.le,le_div_iff₀ (by positivity)] at hu
  linarith [pow_le_pow_left₀ h₀ hq (n+1)]

end Polar

end Taylor

section Approximation

/-! ## Polynomial approximations on the singular interval -/
namespace Polar
open FluxBound

section Approximation
variable {d : Type} [Fintype d] [DecidableEq d] {U A : Op d} {ρ : ℝ}

def defect (A : Op d) := (1 : Op d) - (1/4 : ℝ) • (star A * A)

def invPoly (n : ℕ) (A : Op d) :=
  (1/2 : ℝ) • (∑ k ∈ Finset.range (n+1), coeff k • (defect A)^k)

def rootPoly (n : ℕ) (A : Op d) := star A * A * invPoly n A

omit [Fintype d] in
theorem rd_smul (x : ℝ) (a : d → ℝ) : x • rd a = rd (fun i => x * a i) := by
  ext i j
  by_cases hij : i = j <;> simp [rd,hij,Complex.real_smul]

theorem rd_pow (a : d → ℝ) (k : ℕ) : rd a ^ k = rd (fun i => a i ^ k) := by
  induction k with
  | zero => simp [rd_const]
  | succ k ih => simp only [pow_succ,ih,rd_mul]

omit [Fintype d] in
theorem rd_sum {α : Type} (s : Finset α) (a : α → d → ℝ) :
    ∑ k ∈ s, rd (a k) = rd (fun i => ∑ k ∈ s, a k i) := by
  ext i j
  by_cases hij : i = j <;> simp [rd,hij,Matrix.sum_apply]

theorem defect_diag (A : Op d) :
    defect A = dress (basis A) (rd (fun i => param (sv A i))) := by
  have h (i : d) : param (sv A i) = 1 - (1/4 : ℝ) * sqvals A i := by
    rw [param,sv_sq]; ring
  simp only [h,defect,gram,rd_sub,rd_const,one_smul,← rd_smul,dress_sub,dress_smul,
    dress_one (basis_unit _)]

theorem invPoly_diag (n : ℕ) (A : Op d) :
    invPoly n A = dress (basis A) (rd (fun i => 1/2 * approxInv n (param (sv A i)))) := by
  simp only [invPoly,defect_diag,← dress_pow (basis_unit A),← dress_smul,rd_pow,rd_smul]
  rw [← dress_sum,rd_sum,← dress_smul,rd_smul]
  rfl

theorem rootPoly_diag (n : ℕ) (A : Op d) :
    rootPoly n A = dress (basis A) (rd (fun i => (sv A i)^2/2 *
      approxInv n (param (sv A i)))) := by
  rw [rootPoly,gram,invPoly_diag,← dress_mul (basis_unit _),rd_mul]
  apply congrArg (dress _)
  apply congrArg rd
  funext i
  rw [sv_sq]; ring

theorem approx_norm (hu : U ∈ unitary (Op d)) {f g : d → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ i, |f i - g i| ≤ C) : ‖dress U (rd f) - dress U (rd g)‖ ≤ C := by
  rw [← dress_sub,norm_dress hu,← rd_sub,rd,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  simpa only [Complex.norm_real, Real.norm_eq_abs] using (he i)

variable [Nonempty d]

theorem rootPoly_error (n : ℕ) (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) :
    ‖root A - rootPoly n A‖ ≤ 2 * q ρ ^ (n+1) := by
  rw [root,rootPoly_diag]
  have hq := q_pos ((norm_nonneg _).trans h) hr
  exact approx_norm (basis_unit A) (by positivity) fun i => root_remainder n hr (sv_bounds h hr i)

theorem invPoly_error (n : ℕ) (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) :
    ‖invr A - invPoly n A‖ ≤ 2 * q ρ ^ (n+1) / (1-ρ)^2 := by
  rw [invr,invPoly_diag]
  have hq := q_pos ((norm_nonneg _).trans h) hr
  apply approx_norm (basis_unit A) (by positivity)
  intro i
  have hs := sv_bounds h hr i
  have hp := (sub_pos.mpr hr).trans_le hs.1
  let z := approxInv n (param (sv A i))
  have he : (sv A i)⁻¹ - 1/2*z = (sv A i - (sv A i)^2/2*z) / (sv A i)^2 := by
    field_simp
  rw [he,abs_div,abs_of_nonneg (sq_nonneg (sv A i))]
  exact div_le_div₀ (by positivity) (root_remainder n hr hs)
    (sq_pos_of_pos (sub_pos.mpr hr)) (pow_le_pow_left₀ (sub_nonneg.mpr hr.le) hs.1 2)

theorem trace_error (n : ℕ) (h : ‖A-1‖ ≤ ρ) (hr : ρ < 1) :
    |sumSingular A - tr (rootPoly n A)| ≤ Fintype.card d * (2 * q ρ ^ (n+1)) := by
  rw [rootPoly_diag,tr_dress (basis_unit _),tr_rd]
  change |∑ i, sv A i - _| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset d))
    fun i _ => root_remainder n hr (sv_bounds h hr i)

end Approximation
end Polar

end Approximation

section Winding

/-! ## Tracking the integer displacement before reducing modulo the periods -/

namespace Winding
section Displacement
variable {L : ℕ} [NeZero L] {A B C D : Op (Cell L)} {z w : ℂ} {n m : ℕ} {a b c d : ℤ}

def Supported (A : Op (Cell L)) (a b : ℤ) : Prop :=
  ∀ i j, A i j ≠ 0 → j = i + ((a : ZMod L), (b : ZMod L))

theorem Supported.mul (ha : Supported A a b) (hb : Supported B c d) :
    Supported (A * B) (a+c) (b+d) := by
  intro i j hn
  rw [Matrix.mul_apply] at hn
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hk
  rw [hb k j h₂,ha i k h₁,add_assoc,Int.cast_add,Int.cast_add]
  rfl

omit [NeZero L] in
theorem Supported.star (ha : Supported A a b) : Supported (star A) (-a) (-b) := by
  intro i j hn
  have hh := ha j i (by simpa [Matrix.star_apply] using hn)
  rw [hh,add_assoc,Int.cast_neg,Int.cast_neg]
  simp [Prod.mk_add_mk]

theorem Supported.close (ha : Supported A a b) (hx : a.natAbs < L) (hy : b.natAbs < L)
    (ht : trace A ≠ 0) : a = 0 ∧ b = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ i, A i i) ≠ 0 from ht)
  have he := ha i i hi
  have hg : ((a : ZMod L), (b : ZMod L)) = (0 : Cell L) := add_left_cancel
    (show i + _ = i + 0 by rw [← he,add_zero])
  have ha' : (a : ZMod L) = 0 := congrArg Prod.fst hg
  have hb' : (b : ZMod L) = 0 := congrArg Prod.snd hg
  exact ⟨Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha') (by simpa),
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb') (by simpa)⟩

/-- First matrix with twists, second matrix without. -/
inductive Tracks (z w : ℂ) (n : ℕ) : Op (Cell L) → Op (Cell L) → Prop
  | term (a b : ℤ) (B : Op (Cell L)) (hx : a.natAbs ≤ n) (hy : b.natAbs ≤ n)
      (hh : Supported B a b) : Tracks z w n ((z^a * w^b) • B) B
  | plus {A B C D : Op (Cell L)} (h : Tracks z w n A B) (h' : Tracks z w n C D) :
      Tracks z w n (A+C) (B+D)

omit [NeZero L] in
theorem Tracks.mono (h : Tracks z w n A B) (he : n ≤ m) : Tracks z w m A B := by
  induction h with
  | term a b B hx hy hh => exact .term a b B (hx.trans he) (hy.trans he) hh
  | plus _ _ i j => exact i.plus j

omit [NeZero L] in
theorem Tracks.one (n : ℕ) (z w : ℂ) : Tracks z w n (1 : Op (Cell L)) 1 := by
  have he : Supported (1 : Op (Cell L)) 0 0 := by
    intro i j hij
    simp [Matrix.one_apply] at hij
    subst j; simp [show ((0,0) : Cell L) = 0 from rfl]
  simpa using Tracks.term (z := z) (w := w) (n := n) 0 0 _ (by simp) (by simp) he

omit [NeZero L] in
theorem Tracks.smul (h : Tracks z w n A B) (x : ℝ) : Tracks z w n (x • A) (x • B) := by
  induction h with
  | term a b B hx hy hh =>
    rw [smul_comm]
    exact .term _ _ _ hx hy fun i j hn =>
      hh i j fun hz => hn (by rw [Matrix.smul_apply,hz,smul_zero])
  | plus _ _ i j => rw [smul_add,smul_add]; exact i.plus j

omit [NeZero L] in
theorem Tracks.adjoint (h : Tracks z w n A B) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Tracks z w n (star A) (star B) := by
  induction h with
  | term a b B hx hy hh =>
    rw [star_smul,Complex.star_def,map_mul,map_zpow₀,map_zpow₀,← Complex.inv_eq_conj hz,
      ← Complex.inv_eq_conj hw,_root_.inv_zpow,_root_.inv_zpow,← _root_.zpow_neg,← _root_.zpow_neg]
    exact .term _ _ _ (by simpa) (by simpa) hh.star
  | plus _ _ i j => rw [star_add,star_add]; exact i.plus j

theorem Tracks.mul (h : Tracks z w n A B) (h' : Tracks z w m C D)
    (hz : z ≠ 0) (hw : w ≠ 0) : Tracks z w (n+m) (A*C) (B*D) := by
  induction h with
  | plus _ _ i j => rw [add_mul,add_mul]; exact i.plus j
  | term a b B hx hy hh =>
    induction h' with
    | plus _ _ i j => rw [mul_add,mul_add]; exact i.plus j
    | term c d D hx' hy' hh' =>
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_mul_mul_comm,← zpow_add₀ hz,
        ← zpow_add₀ hw]
      exact .term _ _ _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hx'))
        ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hy hy')) (hh.mul hh')

theorem Tracks.closed (h : Tracks z w n A B) (hn : n < L) : trace A = trace B := by
  induction h with
  | plus _ _ i j => rw [Matrix.trace_add,Matrix.trace_add,i,j]
  | term a b B hx hy hh =>
    rw [Matrix.trace_smul]
    by_cases ht : trace B = 0
    · rw [ht,smul_zero]
    obtain ⟨rfl,rfl⟩ := hh.close (hx.trans_lt hn) (hy.trans_lt hn) ht
    simp

end Displacement
end Winding

namespace Winding
open Polar Paths
section Displacement
variable {L : ℕ} [NeZero L] {A B : Op (Cell L)} {z w : ℂ} {n : ℕ}

theorem Tracks.pow (h : Tracks z w n A B) (hz : z ≠ 0) (hw : w ≠ 0) (k : ℕ) :
    Tracks z w (n*k) (A^k) (B^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact .one _ _ _
  | succ k ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul h hz hw

omit [NeZero L] in
theorem Tracks.sum {α : Type} {s : Finset α} {A B : α → Op (Cell L)}
    (h : ∀ i ∈ s, Tracks z w n (A i) (B i)) :
    Tracks z w n (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Tracks.one (L := L) n z w).smul 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Tracks.poly (h : Tracks z w 1 A B) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    Tracks z w (2 + 2*n) (rootPoly n A) (rootPoly n B) := by
  have hz' := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by simp [hz])
  have hw' := norm_ne_zero_iff.mp (show ‖w‖ ≠ 0 by simp [hw])
  have hg : Tracks z w 2 (star A * A) (star B * B) := (h.adjoint hz hw).mul h hz' hw'
  have hd : Tracks z w 2 (defect A) (defect B) := by
    simpa only [neg_smul,sub_eq_add_neg,defect] using
      (Tracks.one _ _ _).plus (hg.smul (-(1/4)))
  have hp : Tracks z w (2*n) (invPoly n A) (invPoly n B) := by
    apply Tracks.smul
    apply Tracks.sum
    intro k hk
    apply Tracks.smul
    exact (hd.pow hz' hw' k).mono (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ
      (Finset.mem_range.mp hk)))
  exact hg.mul hp hz' hw'

def twisted (x y : ℝ) (g : Gauge L) (w z : ℂ) :=
  1 + w • y • shift L true g + z • x • shift L false g

omit [NeZero L] in
theorem shift_supp (g : Gauge L) (a : Bool) (x : ℝ) :
    Supported (x • shift L a g) (if a then 0 else 1) (if a then 1 else 0) := by
  intro i j hj
  have he : j = i+step a := by
    by_contra hn
    simp [shift,FluxBound.shift_entry,hn] at hj
  cases a <;> simp [he,step,ex,ey]

omit [NeZero L] in
theorem twist_tracks (x y : ℝ) (g : Gauge L) (w z : ℂ) :
    Tracks z w 1 (twisted x y g w z) (coupling L x y g) := by
  have hx : Tracks z w 1 (z • x • shift L false g) (x • shift L false g) := by
    simpa using Tracks.term (z := z) (w := w) (n := 1) 1 0 _ (by simp) (by simp)
      (shift_supp g false x)
  have hy : Tracks z w 1 (w • y • shift L true g) (y • shift L true g) := by
    simpa using Tracks.term (z := z) (w := w) (n := 1) 0 1 _ (by simp) (by simp)
      (shift_supp g true y)
  simp only [coupling,Pi.add_apply,Pi.one_apply,Pi.smul_apply,Complex.coe_smul]
  rw [add_right_comm]
  exact ((Tracks.one _ _ _).plus hy).plus hx

end Displacement
end Winding

end Winding

section Boundary

namespace Winding
open Polar Paths FluxBound
open scoped MatrixOrder

theorem sumSingular_continuous {d : Type} [Fintype d] [DecidableEq d] :
    Continuous (sumSingular (d := d)) := by
  have he (A : Op d) : CFC.sqrt (star A * A) = root A := by
    rw [← root_gram, ← sq, CFC.sqrt_sq _ (root_pos A)]
  have ht : Continuous (fun A : Op d => CFC.sqrt (star A * A)) :=
    CFC.continuousOn_sqrt.comp_continuous (by fun_prop) (fun A => star_mul_self_nonneg A)
  simpa only [Function.comp_def, he,trace_root, Complex.ofReal_re] using
    Complex.continuous_re.comp ht.matrix_trace

theorem av_deviation {f : ℂ → ℝ} (hf : Continuous f) {a C : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → |f z - a| ≤ C) : |av f - a| ≤ C := by
  have hb := av_bound (C := C) ((circ_of_cont hf).sub (circ_const a))
    fun z hz => (Real.norm_eq_abs _).trans_le (h z hz)
  rwa [av_sub (circ_of_cont hf) (circ_const a),av_const,Real.norm_eq_abs] at hb

section Estimate
variable {L : ℕ} [NeZero L] {x y ρ : ℝ} {w z : ℂ}

theorem twisted_norm (x y : ℝ) (g : Gauge L) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    ‖twisted x y g w z - 1‖ ≤ |x| + |y| := by
  rw [twisted,add_assoc, add_sub_cancel_left,add_comm |x|]
  refine (norm_add_le _ _).trans ?_
  have he (a : Bool) (u : ℂ) (b : ℝ) (hu : ‖u‖ = 1) :
      ‖u • b • shift L a g‖ = |b| := by
    rw [norm_smul u,norm_smul b,CStarRing.norm_of_mem_unitary (shift_unit a g),hu,Real.norm_eq_abs,
      mul_one,one_mul]
  exact (add_le_add (he true w y hw).le (he false z x hz).le)

theorem twist_error (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) {n : ℕ} (hn : 2 + 2*n < L)
    (g : Gauge L) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    |sumSingular (twisted x y g w z) - actual x y g| ≤ 4 * (L:ℝ)^2 * q ρ ^ (n+1) := by
  have h₁ := trace_error n ((twisted_norm x y g hw hz).trans ht) hr
  have h₂ := trace_error n ((coupling_norm g x y).trans ht) hr
  have he := ((twist_tracks x y g w z).poly hz hw n).closed hn
  have hc : Fintype.card (Cell L) = L^2 := by simp [Cell,pow_two]
  rw [tr,he,hc,Nat.cast_pow] at h₁
  rw [tr,hc,Nat.cast_pow] at h₂
  unfold actual
  rw [abs_le] at *
  constructor <;> linarith

theorem averaged_error (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) {n : ℕ} (hn : 2 + 2*n < L)
    (g : Gauge L) : |averaged x y g - actual x y g| ≤ 4 * (L:ℝ)^2 * q ρ ^ (n+1) := by
  let f (w z : ℂ) := sumSingular (twisted x y g w z)
  have hf : Continuous (Function.uncurry f) := by
    apply sumSingular_continuous.comp
    unfold twisted
    fun_prop
  apply av_deviation (continuous_av hf)
  intro w hw
  have hc : Continuous (f w) := hf.comp (f := fun z : ℂ => (w,z)) (by fun_prop)
  exact av_deviation hc fun z hz => twist_error ht hr hn g hw hz

end Estimate
end Winding

namespace Winding
open Polar Paths

def exponent (ρ : ℝ) := -(Real.log (q ρ)) / 4

theorem exponent_pos {ρ : ℝ} (h₀ : 0 ≤ ρ) (hr : ρ < 1) : 0 < exponent ρ :=
  div_pos (neg_pos.mpr (Real.log_neg (q_pos h₀ hr) (q_lt hr))) (by norm_num)

theorem tail_exp {ρ : ℝ} (h₀ : 0 ≤ ρ) (hr : ρ < 1) (L : ℕ) :
    q ρ ^ (L/4+1) ≤ Real.exp (-exponent ρ * L) := by
  have hq := q_pos h₀ hr
  have he : q ρ ^ (L/4+1) = Real.exp (((L/4+1 : ℕ) : ℝ) * Real.log (q ρ)) :=
    by rw [Real.exp_nat_mul,Real.exp_log hq]
  rw [he,Real.exp_le_exp,exponent]
  have hlen : (L : ℝ) ≤ 4 * ((L/4+1 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ 4 * (L/4+1) by omega)
  nlinarith [mul_le_mul_of_nonpos_right hlen (Real.log_neg hq (q_lt hr)).le]

section Exponential
variable {L : ℕ} [NeZero L] {x y ρ : ℝ}

theorem bulk_norm (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) (hL : 6 ≤ L) :
    ‖dress (star (spinRot L ρ x y)) (quad L (coupling L x y)) - bulk L x y‖ ≤
      4 * (L:ℝ)^2 * Real.exp (-exponent ρ * L) := by
  have h₀ : 0 ≤ ρ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht
  rw [bulk_error L ht hr]
  refine pot_norm (by positivity) fun g => ?_
  exact (averaged_error ht hr (n := L/4) (by omega) g).trans
    (mul_le_mul_of_nonneg_left (tail_exp h₀ hr _) (by positivity))

end Exponential
end Winding

end Boundary

section FreeSpectrum

/-! ## Quantitative spectrum of the finite microscopic Kitaev torus -/

section Scale
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A P : Op d} {e g k : ℝ}

theorem Isolated.scaled (h : Isolated A P e g) (hk : 0 < k) :
    Isolated (k • A) P (k*e) (k*g) where
  herm := h.herm.smul (by simp [IsSelfAdjoint])
  proj := h.proj
  rank := h.rank
  positive := mul_pos hk h.positive
  ground := by rw [Matrix.smul_mul,h.ground,smul_smul]
  bound := by
    rw [mul_smul,mul_smul,← smul_add]
    exact smul_le_smul_of_nonneg_left h.bound hk.le

end Scale

namespace Paths
open Winding

section Spectrum
variable {L : ℕ} [NeZero L] {K : Triple} {ρ : ℝ}

theorem periodic_bulk (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) :
    ‖dress (star (spinRot L ρ (x K) (y K))) (H K 0 0 L) -
      K 2 • bulk L (x K) (y K)‖ ≤
      4 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L) := by
  rw [← quad_H K hk.1,Complex.coe_smul,dress_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg hk.1.le]
  exact (mul_le_mul_of_nonneg_left (bulk_norm hk.2.2 hr hL) hk.1.le).trans (le_of_eq (by ring))

theorem free_estimate (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) (hl : Even L) :
    let r := 8 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L)
    E (H K 0 0 L) 4 - E (H K 0 0 L) 1 ≤ r ∧
    K 2 * gap ρ (x K) (y K) - r ≤ E (H K 0 0 L) 5 - E (H K 0 0 L) 4 := by
  have hL' : 2 ≤ L := by omega
  have hu := spinRot_unit L hk.2.2 hr
  have he := periodic_bulk hk hr hL
  rw [← norm_dress hu,dress_sub,dress_cancel hu] at he
  have hg := ((bulk_isolated hL' hl hk.2.2 hr hk.2.1).scaled hk.1).dress_unitary hu
  have hd := hg.gaps (five_le_dim _ hL') (H_hermitian L K 0 0) he
  rw [show (2:ℝ) * (4 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L)) =
    8 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L) by ring] at hd
  exact hd

end Spectrum
end Paths

end FreeSpectrum

end Kitaev
