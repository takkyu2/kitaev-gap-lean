module

public import Kitaev.FreeSpectrum
public import Kitaev.Supports

/-!
# Sparse expansions for rotation and motion

This module uses finite-range propagation of matrix products to establish weighted sparse
expansions for the polar functions and controls commutators of path operators through
their endpoints.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Propagation

/-! ## Finite propagation in the physical lift -/

namespace Paths
section Travel
variable {L : ℕ} [NeZero L] {A B : Mat L} {n m : ℕ}

theorem rep_zero {M : Mat L} {i j : Cell L} (h : ∀ g, M g i j = 0) : rep L M i j = 0 := by
  rw [rep_apply,show (fun g => M g i j) = (fun _ => (0:ℂ)) from funext h,
    block_const,zero_smul]

theorem rep_entry (M : Mat L) (i j : Cell L) : ‖rep L M i j‖ ≤ ‖M‖ := by
  rw [rep_apply,block,CStarRing.norm_mul_coe_unitary _ (⟨_,(segment_path i j).unit⟩ : unitary _)]
  exact (loop_checks L).center_norm (norm_nonneg _) fun g =>
    (Polar.entry_norm (M g) i j).trans (norm_le_pi_norm M g)

/-- The displacement and the support of every matrix entry are both controlled. -/
structure Travel (A : Mat L) (n : ℕ) : Prop where
  off : ∀ i j, n < cd i j → ∀ g, A g i j = 0
  onSite : ∀ i j, On (hood i n) (rep L A i j)

theorem Travel.mono (h : Travel A n) (hn : n ≤ m) : Travel A m where
  off i j hij := h.off i j (hn.trans_lt hij)
  onSite i j := (h.onSite i j).mono (by
    intro k hk; exact mem_hood.mpr ((mem_hood.mp hk).trans hn))

theorem Travel.one (L : ℕ) [NeZero L] (n : ℕ) : Travel (1 : Mat L) n where
  off i j hij g := by
    have he : i ≠ j := by rintro rfl; simp at hij
    simp [he]
  onSite i j := by
    rw [map_one,Matrix.one_apply]
    split
    · exact On.one _
    exact On.zero _

theorem Travel.add (h : Travel A n) (k : Travel B n) : Travel (A+B) n where
  off i j hij g := by simp only [Pi.add_apply,Matrix.add_apply,h.off i j hij,k.off i j hij,add_zero]
  onSite i j := by
    rw [map_add,Matrix.add_apply]
    exact (h.onSite _ _).add (k.onSite _ _)

theorem Travel.sub (h : Travel A n) (k : Travel B n) : Travel (A-B) n where
  off i j hij g := by simp only [Pi.sub_apply,Matrix.sub_apply,h.off i j hij,k.off i j hij,sub_zero]
  onSite i j := by
    rw [map_sub,Matrix.sub_apply]
    exact (h.onSite _ _).sub (k.onSite _ _)

theorem Travel.smul (h : Travel A n) (z : ℂ) : Travel (z • A) n where
  off i j hij g := by simp [h.off i j hij]
  onSite i j := by
    rw [map_smul,Matrix.smul_apply]
    exact (h.onSite _ _).smul z

theorem Travel.scale (h : Travel A n) (z : ℝ) : Travel (z • A) n := by
  rw [← Complex.coe_smul]; exact h.smul _

theorem Travel.sum {α : Type} {s : Finset α} {f : α → Mat L} (h : ∀ k ∈ s, Travel (f k) n) :
    Travel (∑ k ∈ s, f k) n where
  off i j hij g := by
    rw [Finset.sum_apply,Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k hk => (h k hk).off i j hij g
  onSite i j := by
    rw [map_sum,Matrix.sum_apply]
    exact On.sum fun k hk => (h k hk).onSite _ _

theorem Travel.mul (h : Travel A n) (k : Travel B m) : Travel (A*B) (n+m) where
  off i j hij g := by
    rw [Pi.mul_apply,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : n < cd i t
    · rw [h.off i t ht,zero_mul]
    rw [k.off t j (by have := cd_tri i t j; omega),mul_zero]
  onSite i j := by
    rw [map_mul,Matrix.mul_apply]
    apply On.sum
    intro t _
    by_cases ht : n < cd i t
    · rw [rep_zero (h.off i t ht),zero_mul]; exact On.zero _
    refine ((h.mono (Nat.le_add_right n m)).onSite i t).mul ((k.onSite t j).mono ?_)
    intro a ha
    rw [mem_hood] at *
    exact (cd_tri i t a).trans (Nat.add_le_add (le_of_not_gt ht) ha)

theorem Travel.pow (h : Travel A n) (k : ℕ) : Travel (A^k) (n*k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one _ _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem Travel.adjoint (h : Travel A n) : Travel (star A) (2*n) where
  off i j hij g := by
    rw [Pi.star_apply,Matrix.star_apply,h.off j i (by rw [cd_symm]; omega),star_zero]
  onSite i j := by
    rw [map_star, Matrix.star_apply]
    by_cases he : n < cd j i
    · rw [rep_zero (h.off j i he),star_zero]; exact On.zero _
    apply (h.onSite j i).adjoint.mono
    intro k hk
    rw [mem_hood] at *
    have := cd_tri i j k
    rw [cd_symm i j] at this
    omega

end Travel
end Paths

namespace Paths
open Polar
section Range
variable {L : ℕ} [NeZero L]

theorem step_size (L : ℕ) (a : Bool) : cd (0 : Cell L) (step a) ≤ 1 := by
  have ht : ringDist 0 (1 : ZMod L) ≤ 1 := by simpa using ringDist_succ (0 : ZMod L)
  have he : ringDist 0 (0 : ZMod L) ≤ 1 := by simp [ringDist]
  cases a <;> exact max_le (by first | exact ht | exact he) (by first | exact ht | exact he)

theorem link_local (i : Cell L) (a : Bool) : On (hood i 1) (link i a) := by
  have hi : i ∈ hood i 1 := by simp
  have hj : i+step a ∈ hood i 1 := by simpa using step_size L a
  unfold link edge az sa sb
  exact ((On.spin (i := (i,false)) hi _).mul (On.spin (i := (_,true)) hj _)).mul
    ((On.spin (i := (_,false)) hj _).mul (On.spin (i := (_,true)) hj _))

theorem shift_travel (L : ℕ) [NeZero L] (a : Bool) : Travel (shift L a) 1 where
  off i j hij g := by
    have hj : j ≠ i+step a := by
      rintro rfl
      rw [cd_offset] at hij
      exact Nat.not_lt_of_le (step_size L a) hij
    simp [shift,FluxBound.shift_entry,hj]
  onSite i j := by
    rw [rep_shift]
    split
    · exact link_local _ _
    exact On.zero _

theorem coupling_travel (L : ℕ) [NeZero L] (x y : ℝ) : Travel (coupling L x y) 1 :=
  ((Travel.one _ _).add ((shift_travel _ _).smul _)).add ((shift_travel _ _).smul _)

def D (L : ℕ) [NeZero L] (x y : ℝ) : Mat L := fun g => defect (coupling L x y g)
def R (L : ℕ) [NeZero L] (x y : ℝ) : Mat L := fun g => invr (coupling L x y g)
def O (L : ℕ) [NeZero L] (x y : ℝ) : Mat L := coupling L x y * R L x y

theorem defect_travel (L : ℕ) [NeZero L] (x y : ℝ) : Travel (D L x y) 3 :=
  (Travel.one _ _).sub (((coupling_travel L x y).adjoint.mul (coupling_travel _ _ _)).scale (1/4))

theorem defect_norm (L : ℕ) [NeZero L] {x y ρ : ℝ} (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) :
    ‖D L x y‖ ≤ q ρ := by
  have h₀ := q_pos ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht) hr
  apply (pi_norm_le_iff_of_nonneg h₀.le).mpr
  intro g
  rw [D,defect_diag,norm_dress (basis_unit _),FluxBound.rd,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg h₀.le).mpr
  intro i
  obtain ⟨ha,hb⟩ := param_bounds hr (sv_bounds ((coupling_norm g x y).trans ht) hr i)
  rw [Complex.norm_real,Real.norm_of_nonneg ha]; exact hb

end Range
end Paths

end Propagation

section Sparse

/-! ## Sums of translated, connected matrix entries -/

namespace Paths
section Strip
variable {L : ℕ} [NeZero L] {S T : Finset (Cell L)} {a b : Cell L} {A B : Mat L} {n m : ℕ}

/-- A sparse matrix with a single offset. S contains the initial and final cells
in coordinates relative to the initial cell. -/
structure Strip (A : Mat L) (n : ℕ) (S : Finset (Cell L)) (a : Cell L) : Prop where
  shape : Shape S n
  start : 0 ∈ S
  finish : a ∈ S
  off : ∀ i j, j ≠ i+a → ∀ g, A g i j = 0
  inside : ∀ i, On (moveBy i S) (rep L A i (i+a))

theorem Strip.one (L : ℕ) [NeZero L] : Strip (1 : Mat L) 0 {0} 0 where
  shape := shape_singleton _
  start := by simp
  finish := by simp
  off i j hj g := by simp [Ne.symm (show j ≠ i by simpa using hj)]
  inside i := by rw [map_one,add_zero,Matrix.one_apply_eq]; exact On.one _

theorem Strip.smul (h : Strip A n S a) (z : ℂ) : Strip (z • A) n S a where
  shape := h.shape
  start := h.start
  finish := h.finish
  off i j he g := by simp [h.off _ _ he]
  inside i := by rw [map_smul,Matrix.smul_apply]; exact (h.inside i).smul _

theorem Strip.adjoint (h : Strip A n S a) : Strip (star A) n (moveBy (-a) S) (-a) where
  shape := h.shape.move _
  start := by simpa [mem_move] using h.finish
  finish := by simpa [mem_move] using h.start
  off i j hj g := by
    have he : i ≠ j+a := fun e => hj (by rw [e,add_neg_cancel_right])
    rw [Pi.star_apply,Matrix.star_apply,h.off _ _ he,star_zero]
  inside i := by
    have he := (h.inside (i + -a)).adjoint
    rw [neg_add_cancel_right] at he
    rw [move_move,map_star,Matrix.star_apply]; exact he

theorem Strip.mul (h : Strip A n S a) (k : Strip B m T b) :
    Strip (A * B) (n+m) (S ∪ moveBy a T) (a+b) where
  shape := h.shape.glue (k.shape.move a) h.finish (by simpa [mem_move] using k.start)
  start := Finset.mem_union_left _ h.start
  finish := Finset.mem_union_right _ (by simpa [mem_move] using k.finish)
  off i j hj g := by
    rw [Pi.mul_apply,Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases he : l = i+a
    · subst l
      rw [k.off (i+a) j (by rwa [add_assoc]),mul_zero]
    rw [h.off i l he,zero_mul]
  inside i := by
    rw [move_union,move_move,← add_assoc,map_mul, Matrix.mul_apply,Finset.sum_eq_single (i+a)]
    · exact (h.inside i).times (k.inside (i+a))
    · intro j _ hj; rw [rep_zero (h.off _ _ hj),zero_mul]
    · simp

def slice (M : Mat L) (a : Cell L) : Mat L :=
  fun g => Matrix.of fun i j => if j = i+a then M g i j else 0

theorem slice_entry (M : Mat L) (i a : Cell L) :
    rep L (slice M a) i (i+a) = rep L M i (i+a) := by
  simp [rep_apply,slice]

theorem slice_norm (M : Mat L) (a : Cell L) : ‖slice M a‖ ≤ ‖M‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro g
  let v i := M g i (i+a)
  let X := signedShift a (fun _ => false)
  have he : slice M a g = diagonal v * X := by
    ext i j : 1
    simp only [slice,of_apply, Matrix.diagonal_mul, X, FluxBound.shift_entry]
    split
    · subst j; simp [v,FluxBound.sg]
    rw [mul_zero]
  rw [he,CStarRing.norm_mul_coe_unitary _ (⟨X,FluxBound.shift_unit _ _⟩ : unitary _),
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Polar.entry_norm (M g) i (i+a)).trans (norm_le_pi_norm M g)

theorem Travel.slices (h : Travel A n) :
    A = ∑ a ∈ box L n, slice A a := by
  funext g
  ext i j : 1
  rw [Finset.sum_apply,Matrix.sum_apply,Finset.sum_eq_single (j-i)]
  · simp [slice]
  · intro a _ ha
    have hne : j ≠ i + a := fun e => ha (by rw [e,add_sub_cancel_left])
    simp [slice,hne]
  intro hne
  simpa [slice] using h.off i j (by simpa using hne) g

theorem Travel.strip (h : Travel A n) (ha : a ∈ box L n) :
    Strip (slice A a) ((2*n+1)^2) (box L n) a where
  shape := shape_box _ _
  start := box_zero _
  finish := ha
  off i j he g := by simp [slice,he]
  inside i := by rw [slice_entry]; exact h.onSite _ _

end Strip
end Paths

namespace Paths
open Real

section Sparse
variable {L : ℕ} [NeZero L] {A B : Mat L} {n : ℕ} {a b μ ν : ℝ}

def packet (μ : ℝ) (A : Mat L) (c : ℝ) : Prop :=
  ∃ n S r, Strip A n S r ∧ exp (μ*n) * ‖A‖ ≤ c

def Thin (μ : ℝ) (A : Mat L) (c : ℝ) : Prop := Budget (packet μ) A c

theorem packet_norm (hμ : 0 ≤ μ) (A : Mat L) (c : ℝ) (h : packet μ A c) : ‖A‖ ≤ c := by
  obtain ⟨n,S,r,_,h⟩ := h
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))) h

theorem Thin.norm (h : Thin μ A a) (hμ : 0 ≤ μ) : ‖A‖ ≤ a :=
  Budget.norm h (packet_norm hμ)

theorem Thin.nonneg (h : Thin μ A a) : 0 ≤ a := Budget.nonneg h

theorem Thin.mono (h : Thin μ A a) (he : a ≤ b) : Thin μ A b := Budget.mono h he

theorem Thin.lower (h : Thin μ A a) (he : ν ≤ μ) : Thin ν A a := by
  apply Budget.lift h
  rintro Z t ⟨n,S,r,hz,ht⟩ h₀
  refine Budget.atom ⟨n,S,r,hz,le_trans ?_ ht⟩ h₀
  gcongr

theorem Thin.zero (L : ℕ) [NeZero L] (μ : ℝ) (ha : 0 ≤ a) : Thin μ (0 : Mat L) a :=
  Budget.zero_le ha

theorem Thin.one (L : ℕ) [NeZero L] (μ : ℝ) : Thin μ (1 : Mat L) 1 :=
  Budget.atom ⟨_,_,_,Strip.one L,by simp⟩ zero_le_one

theorem Thin.add (h : Thin μ A a) (k : Thin μ B b) : Thin μ (A+B) (a+b) :=
  Budget.add h k

theorem Thin.smul (h : Thin μ A a) (z : ℂ) : Thin μ (z • A) (‖z‖*a) := by
  apply Budget.scale h
  rintro Z t ⟨n,S,r,hz,ht⟩ _
  refine ⟨n,S,r,hz.smul z,?_⟩
  rw [norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem Thin.scale (h : Thin μ A a) (z : ℝ) : Thin μ (z • A) (|z| * a) := by
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs] using h.smul (z:ℂ)

theorem Thin.neg (h : Thin μ A a) : Thin μ (-A) a := by simpa using h.smul (-1)

theorem Thin.sub (h : Thin μ A a) (k : Thin μ B b) : Thin μ (A-B) (a+b) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Thin.adjoint (h : Thin μ A a) : Thin μ (star A) a := by
  apply Budget.linear h star continuous_star star_add
  rintro Z t ⟨n,S,r,hz,ht⟩ h₀
  exact Budget.atom ⟨_,_,_,hz.adjoint,by rw [norm_star]; exact ht⟩ h₀

theorem Thin.mul (h : Thin μ A a) (k : Thin μ B b) : Thin μ (A*B) (a*b) := by
  apply Budget.product h k
  rintro Z t W s ⟨n,S,r,hz,ht⟩ ⟨m,T,q,hw,hs⟩ ht₀ hs₀
  refine Budget.atom ⟨_,_,_,hz.mul hw,?_⟩ (mul_nonneg ht₀ hs₀)
  rw [Nat.cast_add,mul_add,Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le Z W) (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul ht hs (by positivity) ht₀

theorem Thin.pow (h : Thin μ A a) (n : ℕ) : Thin μ (A^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one _ _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Thin.sum {α : Type} {s : Finset α} {f : α → Mat L} {c : α → ℝ}
    (h : ∀ i ∈ s, Thin μ (f i) (c i)) : Thin μ (∑ i ∈ s, f i) (∑ i ∈ s, c i) := Budget.sum h

def boxCost (n : ℕ) (μ : ℝ) := (2*(n : ℝ)+1)^2 * exp (μ * (2*n+1)^2)

theorem Travel.thin (h : Travel A n) (μ : ℝ) (ha : ‖A‖ ≤ a) : Thin μ A (boxCost n μ * a) := by
  rw [h.slices]
  have ha₀ := (norm_nonneg _).trans ha
  have he : ((box L n).card:ℝ) ≤ (2*(n:ℝ)+1)^2 := by exact_mod_cast box_size L n
  let k := (2*n+1)^2
  have hk : (k:ℝ) = (2*(n:ℝ)+1)^2 := by simp [k]
  have hb : Thin μ (∑ i ∈ box L n, slice A i) ((box L n).card * (exp (μ*k) * a)) := by
    apply Budget.finite_sum
    intro i hi
    exact Budget.atom ⟨_,_,_, h.strip hi,
      mul_le_mul_of_nonneg_left ((slice_norm A i).trans ha) (exp_pos _).le⟩ (by positivity)
  apply hb.mono
  rw [hk,boxCost,mul_assoc]
  gcongr

end Sparse
end Paths

end Sparse

section PowerBounds

/-! ## Passing from operator norm to a connected expansion

A contracting matrix whose long-distance tail is already controlled in a
weighted norm has a contracting power at some smaller positive exponent.
The block size and all rates below precede the volume.
-/
namespace Paths
open Filter Topology Real

section Powers
variable {L : ℕ} [NeZero L] {A B : Mat L} {μ C s r : ℝ} {N : ℕ}

theorem Thin.pow_diff (ha : Thin μ A C) (hb : Thin μ B C) (hd : Thin μ (A-B) s)
    (hc : 1 ≤ C) (n : ℕ) : Thin μ (A^n-B^n) (s * (2*C)^n) := by
  have hs := hd.nonneg
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,sub_self,pow_zero,mul_one]
    exact .zero _ _ hs
  | succ n ih =>
    rw [show A^(n+1)-B^(n+1) = (A^n-B^n)*A + B^n*(A-B) by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]; abel]
    refine ((ih.mul ha).add ((hb.pow n).mul hd)).mono ?_
    rw [pow_succ]
    have hc₀ : 0 ≤ C := by linarith
    have hl := pow_le_pow_left₀ hc₀ (show C ≤ 2*C by linarith) n
    have ht : C^n ≤ (2*C)^n * C := hl.trans
      (le_mul_of_one_le_right (by positivity) hc)
    linarith [mul_le_mul_of_nonneg_right ht hs]

/-- Initial control of the terms in an approximation of range 1+3j. -/
structure Approx (μ C r : ℝ) (A : Mat L) : Prop where
  bound : Thin μ A C
  cut : ∀ j : ℕ, ∃ B, Travel B (1+3*j) ∧ Thin μ B C ∧ Thin μ (A-B) (C*r^j)

theorem pow_cost {N : ℕ} :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1/2 ≤ r^N := by
  have hh : ∀ᶠ r : ℝ in 𝓝 1, 1/2 < r^N := by
    apply (continuousAt_id.pow N).eventually (lt_mem_nhds _)
    simp; norm_num
  obtain ⟨r,hr,hr',hr''⟩ :=
    (hh.and (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists_lt
  exact ⟨r,hr'',hr,hr'.le⟩

theorem Thin.iterates (h : Thin μ A C) (hc : 1 ≤ C)
    (hp : Thin μ (A^N) (1/2)) (hn : 0 < N)
    (hr : 0 < r) (hr' : r < 1) (hN : 1/2 ≤ r^N) (n : ℕ) :
    Thin μ (A^n) ((C/r)^N * r^n) := by
  let i := n/N
  let j := n%N
  have hj : j < N := Nat.mod_lt _ hn
  have he : n = N*i+j := (Nat.div_add_mod n N).symm
  have hc' : 1 ≤ C/r := by rw [le_div_iff₀ hr, one_mul]; exact hr'.le.trans hc
  rw [he,pow_add,pow_mul]
  refine (((hp.mono hN).pow i).mul (h.pow j)).mono ?_
  rw [pow_add (r:ℝ),pow_mul,mul_left_comm ((C/r)^N)]
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc' hj.le) (pow_nonneg hr.le j)
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')] at ht
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Powers
end Paths

namespace Paths
open Filter Topology Real

section Radius
variable {μ C s r : ℝ}

def reachCost (K n : ℕ) := (1+3*(K*n))*n

theorem reach_card (K n : ℕ) (hn : 0 < n) :
    (2*(reachCost K n : ℝ)+1)^2 ≤ (3+6*(K:ℝ))^2 * (n:ℝ)^4 := by
  rw [show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring,← mul_pow]
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply pow_le_pow_left₀ (by positivity)
  rw [reachCost]
  push_cast
  nlinarith

theorem choose_block (hμ : 0 < μ) (hc : 1 ≤ C)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ (K N : ℕ) (ν : ℝ), 0 < N ∧ 0 < ν ∧ ν ≤ μ ∧
      boxCost (reachCost K N) ν * (s^N + C*r^(K*N)*(2*C)^N) +
      C*r^(K*N)*(2*C)^N ≤ 1/2 := by
  obtain ⟨K,hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const
    (2*C)).eventually (gt_mem_nhds (show (0:ℝ)*(2*C) < 1 by simp)) |>.exists
  let b := r^K*(2*C)
  have hc₀ : 0 < C := by linarith
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b < 1 := hK
  let c := (3+6*(K:ℝ))^2
  have ht : Tendsto (fun n : ℕ => c * (n:ℝ)^4 * (s^n + C*b^n) + C*b^n) atTop (𝓝 0) := by
    have hf := (((tendsto_pow_const_mul_const_pow_of_lt_one 4 hs hs').add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hb hb').const_mul C)).const_mul c).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').const_mul C)
    simp only [mul_zero,add_zero] at hf
    convert hf using 1
    ext n
    ring
  obtain ⟨N,hn,hN⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have he : C*r^(K*N)*(2*C)^N = C*b^N := by rw [pow_mul,mul_assoc,← mul_pow]
  let f (ν : ℝ) := boxCost (reachCost K N) ν * (s^N + C*b^N) + C*b^N
  have hz : f 0 < 1/2 := by
    simp only [f,boxCost,zero_mul,Real.exp_zero,mul_one]
    exact lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_right (reach_card K N hn) (by positivity)) _) hN
  have hf : Continuous f := by unfold f boxCost; fun_prop
  obtain ⟨ν,hν,hu,hv⟩ := ((gt_mem_nhds hμ : ∀ᶠ ν in 𝓝 0, ν < μ).and
    (hf.continuousAt.eventually (gt_mem_nhds hz))).exists_gt
  refine ⟨K,N,ν,hn,hν,hu.le,?_⟩
  rw [he]
  exact hv.le

theorem fast_powers (hμ : 0 < μ) (hc : 1 ≤ C)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ ν B t : ℝ, 0 < ν ∧ ν ≤ μ ∧ 1 ≤ B ∧ 0 < t ∧ t < 1 ∧
      ∀ (L : ℕ) [NeZero L] (A : Mat L), Approx μ C r A → ‖A‖ ≤ s →
        ∀ n : ℕ, Thin ν (A^n) (B*t^n) := by
  obtain ⟨K,N,ν,hN,hν,hv,hk⟩ := choose_block hμ hc hr hr' hs hs'
  obtain ⟨t,ht,ht',htN⟩ := pow_cost (N := N)
  have hb : 1 ≤ C/t := by rw [le_div_iff₀ ht,one_mul]; exact ht'.le.trans hc
  refine ⟨ν,(C/t)^N,t,hν,hv,one_le_pow₀ hb,ht,ht',?_⟩
  intro L _ A h ha n
  obtain ⟨B,hB,hb',he⟩ := h.cut (K*N)
  have hd := h.bound.pow_diff hb' he hc N
  have hu : ‖B^N‖ ≤ s^N + C*r^(K*N)*(2*C)^N := by
    have h₁ : ‖A^N‖ ≤ s^N := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)
    linarith [norm_sub_norm_le (B^N) (A^N), hd.norm hμ.le, norm_sub_rev (B^N) (A^N)]
  have hp := ((hB.pow N).thin ν hu).add (hd.lower hv)
  rw [add_sub_cancel] at hp
  exact (h.bound.lower hv).iterates hc (hp.mono hk) hN ht ht' htN n

end Radius
end Paths

end PowerBounds

section SparsePolar

namespace Paths
open Polar Filter Topology
section Decay
variable {L : ℕ} [NeZero L] {A : Mat L} {μ C r x y ρ : ℝ}

structure Speed (μ C r : ℝ) : Prop where
  pos : 0 < μ
  bound : 1 ≤ C
  left : 0 < r
  right : r < 1

def Fast (μ C r : ℝ) (A : Mat L) := ∀ n : ℕ, Thin μ (A^n) (C*r^n)

theorem defect_fast (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ C r : ℝ, Speed μ C r ∧
      ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ → Fast μ C r (D L x y) := by
  let B := max 1 (boxCost 3 1)
  have hb : 1 ≤ B := le_max_left _ _
  obtain ⟨μ,C,r,hμ,_,hc,hl,hu,h⟩ := fast_powers zero_lt_one hb
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (q_pos h₀ hr).le (q_lt hr)
  refine ⟨μ,C,r,⟨hμ,hc,hl,hu⟩,?_⟩
  intro L _ x y ht
  have he := defect_norm L ht hr
  have hd : Thin 1 (D L x y) B :=
    ((defect_travel L x y).thin 1 (he.trans (q_lt hr).le)).mono (by rw [mul_one]; exact le_max_right _ _)
  apply h _ _ _ he
  refine ⟨hd,fun j => ?_⟩
  have hp : 0 < B := zero_lt_one.trans_le hb
  by_cases hj : j = 0
  · subst j
    refine ⟨0,?_,Thin.zero _ _ hp.le,by rw [sub_zero,pow_zero,mul_one]; exact hd⟩
    simpa using (Travel.one L 1).sub (Travel.one L 1)
  exact ⟨_,(defect_travel L x y).mono (by omega),hd,by
    rw [sub_self]; exact .zero _ _ (by positivity)⟩

theorem Fast.small_sum (hs : Speed μ C r) (h : Fast μ C r A) (u : ℕ → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (m n : ℕ) :
    Thin μ (∑ k ∈ Finset.range n, u (m+k) • A^(m+k)) (C * (1-r)⁻¹ * r^m) := by
  have hC := zero_lt_one.trans_le hs.bound
  have hr := hs.left
  have hd := hasSum_geometric_of_lt_one hr.le hs.right
  have hsum : (∑ k ∈ Finset.range n, r^k) ≤ (1-r)⁻¹ :=
    hd.tsum_eq ▸ hd.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have hb (k : ℕ) : Thin μ (u (m+k) • A^(m+k)) ((C*r^m) * r^k) := by
    apply ((h (m+k)).scale _).mono
    rw [mul_assoc,pow_add]
    exact mul_le_of_le_one_left (by positivity) (hu _)
  apply (Thin.sum (s := Finset.range n) (fun k _ => hb k)).mono
  rw [← Finset.mul_sum,mul_right_comm C _ (r^m)]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

def invCut (L : ℕ) [NeZero L] (x y : ℝ) (n : ℕ) : Mat L :=
  ∑ k ∈ Finset.range n, (coeff k / 2) • (D L x y)^k

theorem invCut_travel (L : ℕ) [NeZero L] (x y : ℝ) (n : ℕ) :
    Travel (invCut L x y n) (3*n) := by
  apply Travel.sum
  intro k hk
  exact (((defect_travel _ _ _).pow k).scale _).mono (Nat.mul_le_mul_left _ (Finset.mem_range.mp hk).le)

theorem invCut_eq (g : Gauge L) (x y : ℝ) (n : ℕ) :
    invCut L x y (n+1) g = invPoly n (coupling L x y g) := by
  simp only [invCut,Finset.sum_apply, Pi.smul_apply,Pi.pow_apply,D,invPoly,Finset.smul_sum,smul_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [one_div,mul_comm (2:ℝ)⁻¹,div_eq_mul_inv]

theorem invCut_limit (L : ℕ) [NeZero L] (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) :
    Tendsto (invCut L x y) atTop (𝓝 (R L x y)) := by
  have hq := (q_pos ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht) hr).le
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : Tendsto (fun n : ℕ => 2*q ρ^(n+1)/(1-ρ)^2) atTop (𝓝 0) := by
    simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq (q_lt hr)).comp
      (tendsto_add_atTop_nat 1)).const_mul 2).div_const ((1-ρ)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [norm_sub_rev]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro g
  rw [Pi.sub_apply,invCut_eq]
  exact invPoly_error _ ((coupling_norm g x y).trans ht) hr

end Decay
end Paths

namespace Paths
open Polar Filter Topology
section Decay
variable {L : ℕ} [NeZero L] {μ C r x y ρ : ℝ}

theorem Speed.cpos (h : Speed μ C r) : 0 < C := zero_lt_one.trans_le h.bound

theorem Fast.inv_tail (h : Fast μ C r (D L x y)) (hs : Speed μ C r)
    (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) (n : ℕ) :
    Thin μ (R L x y - invCut L x y n) (C*(1-r)⁻¹*r^n) := by
  have he := (invCut_limit L ht hr).comp
    (show Tendsto (fun m : ℕ => n+m) atTop atTop from
      tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)
  apply Budget.of_tendsto _ (he.sub_const (invCut L x y n))
  intro m
  simp only [Function.comp_apply,invCut,Finset.sum_range_add,add_sub_cancel_left]
  exact h.small_sum hs (fun k => coeff k/2)
    (fun k => by rw [abs_le]; constructor <;> linarith [(coeff_bound k).1,(coeff_bound k).2]) n m

theorem Fast.invr (h : Fast μ C r (D L x y)) (hs : Speed μ C r)
    (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) : Thin μ (R L x y) (C*(1-r)⁻¹) := by
  simpa [invCut] using h.inv_tail hs ht hr 0

theorem Fast.invCut (h : Fast μ C r (D L x y)) (hs : Speed μ C r) (n : ℕ) :
    Thin μ (invCut L x y n) (C*(1-r)⁻¹) := by
  have hh := h.small_sum hs (fun k => coeff k/2)
    (fun k => by rw [abs_le]; constructor <;> linarith [(coeff_bound k).1,(coeff_bound k).2]) 0 n
  simp only [zero_add,pow_zero,mul_one] at hh
  exact hh

def logArg (L : ℕ) [NeZero L] (x y ρ : ℝ) : Mat L := 1 - β ρ • O L x y
def logCost (μ C r ρ : ℝ) := 1 + |β ρ| * ((boxCost 1 μ * 2) * (C*(1-r)⁻¹))

theorem logCost_ge (hs : Speed μ C r) (ρ : ℝ) : 1 ≤ logCost μ C r ρ := by
  have h₁ := hs.cpos
  have h₂ := sub_pos.mpr hs.right
  unfold logCost boxCost
  exact le_add_of_nonneg_right (by positivity)

theorem coupling_thin (L : ℕ) [NeZero L] (μ : ℝ)
    (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) : Thin μ (coupling L x y) (boxCost 1 μ * 2) := by
  apply (coupling_travel L x y).thin μ
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  exact fun g => near_norm ((coupling_norm g x y).trans ht) hr

theorem log_approx (h : Fast μ C r (D L x y)) (hs : Speed μ C r)
    (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) :
    Approx μ (logCost μ C r ρ) r (logArg L x y ρ) := by
  have hc := coupling_thin L μ ht hr
  refine ⟨(Thin.one L μ).sub ((hc.mul (h.invr hs ht hr)).scale _),?_⟩
  intro n
  refine ⟨1 - β ρ • (coupling L x y * invCut L x y n),?_,
    (Thin.one L μ).sub ((hc.mul (h.invCut hs n)).scale _),?_⟩
  · exact (Travel.one _ _).sub (((coupling_travel _ _ _).mul (invCut_travel L x y n)).scale _)
  rw [logArg,O,sub_sub_sub_cancel_left,← neg_sub,← smul_sub,← mul_sub]
  apply ((hc.mul (h.inv_tail hs ht hr n)).scale (β ρ)).neg.mono
  have := hs.left
  rw [logCost,add_mul,one_mul]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

theorem core_fast (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ C r : ℝ, Speed μ C r ∧
      ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ → Fast μ C r (logArg L x y ρ) := by
  obtain ⟨μ,C,r,hs,hD⟩ := defect_fast h₀ hr
  obtain ⟨ν,B,t,hν,_,hb,hl,hu,h⟩ := fast_powers hs.pos (logCost_ge hs ρ)
    hs.left.le hs.right (Real.sqrt_nonneg _) (rate_lt hr)
  refine ⟨ν,B,t,⟨hν,hb,hl,hu⟩,?_⟩
  intro L _ x y ht
  apply h _ _ (log_approx (hD L x y ht) hs ht hr)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  exact fun g => core_norm ((coupling_norm g x y).trans ht) hr

end Decay
end Paths

namespace Paths
open Polar
section AngleCost
variable {L : ℕ} [NeZero L] {A : Mat L} {μ C r x y ρ : ℝ}

theorem Thin.exp (h : Thin μ A C) : Thin μ (NormedSpace.exp A) (Real.exp C) := by
  rw [Real.exp_eq_exp_ℝ]
  refine Budget.tsum ?_ (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _)
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _)
  intro n
  simpa only [Thin,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n.factorial : ℝ)⁻¹),smul_eq_mul] using
    (h.pow n).scale (n.factorial : ℝ)⁻¹

theorem Fast.log (h : Fast μ C r A) (hs : Speed μ C r) :
    Thin μ (fun g => mercator (A g)) (C*(1-r)⁻¹) := by
  let f (n : ℕ) := (n:ℝ)⁻¹ • A^n
  have hb (n : ℕ) : Thin μ (f n) (C*r^n) := by
    have hp := hs.cpos
    have hr := hs.left
    apply ((h n).scale _).mono
    apply mul_le_of_le_one_left (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    by_cases he : n = 0
    · simp [he]
    apply inv_le_one_of_one_le₀
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr he)
  have hd := (hasSum_geometric_of_lt_one hs.left.le hs.right).mul_left C
  have he := Summable.of_norm_bounded hd.summable (fun n => (hb n).norm hs.pos.le)
  have ht : (fun g => mercator (A g)) = ∑' n, f n := by
    funext g
    have ht := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Gauge L => Op (Cell L)) g).map_tsum he
    simp only [ContinuousLinearMap.proj_apply] at ht
    rw [ht]
    simp only [mercator,f,Pi.smul_apply,Pi.pow_apply]
  rw [ht]
  exact Budget.tsum hb he.hasSum hd

theorem angle_thin (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ C : ℝ, 0 < μ ∧ 1 ≤ C ∧
      ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ → Thin μ (angle L ρ x y) C := by
  obtain ⟨μ,C,r,hs,h⟩ := core_fast h₀ hr
  let B := C*(1-r)⁻¹ + |Real.log (β ρ)| * 1
  refine ⟨μ,max 1 B,hs.pos,le_max_left _ _,?_⟩
  intro L _ x y ht
  have he := ((h L x y ht).log hs).neg.sub ((Thin.one L μ).scale (Real.log (β ρ)))
  exact he.mono (le_max_right _ _)

theorem modulus_thin (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ C : ℝ, 0 < μ ∧ 1 ≤ C ∧
      ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ → Thin μ (modulus L x y) C := by
  obtain ⟨μ,C,r,hs,h⟩ := defect_fast h₀ hr
  let B := (boxCost 1 μ * 2) * ((boxCost 1 μ * 2) * (C*(1-r)⁻¹))
  refine ⟨μ,max 1 B,hs.pos,le_max_left _ _,?_⟩
  intro L _ x y ht
  have hm := coupling_thin L μ ht hr
  have he : modulus L x y = star (coupling L x y) * (coupling L x y * R L x y) := by
    funext g
    have hk := (coupling_norm g x y).trans ht
    rw [Pi.mul_apply,Pi.star_apply,Pi.mul_apply,R,modulus,← mul_assoc,← root_gram,mul_assoc,
      mul_eq_one_comm.mp (invr_root hk hr),mul_one]
  rw [he]
  exact (hm.adjoint.mul (hm.mul ((h L x y ht).invr hs ht hr))).mono (le_max_right _ _)

end AngleCost
end Paths

end SparsePolar

section Arc

/-! ## Endpoint signs without expanding a sum into individual walks -/

section SignClosure
variable {d : Type} [Fintype d] {A B C : Op d} {s t : Bit}

theorem Cross.sub_left (h : Cross A C s) (k : Cross B C s) : Cross (A-B) C s := by
  unfold Cross at *
  rw [sub_mul,mul_sub,h,k,smul_sub]

theorem Cross.sandwich (h : Cross A C s) (k : Cross B C t) : Cross (B*A*B) C s := by
  have he : t+s+t = s := by rw [add_comm t s,add_assoc,bit_pair,add_zero]
  simpa only [he] using (k.mul_left h).mul_left k

end SignClosure

namespace Paths
section Arc
variable {L : ℕ} [NeZero L] {i j k l : Cell L} {A B : Obs L}

structure Arc (i j : Cell L) (A : Obs L) : Prop where
  path : ∀ {k l B}, Path k l B → Cross A B (overlap i j k l)
  dimer : ∀ k, Cross A (az k) (δ i k + δ j k)

theorem rep_arc (M : Mat L) (i j : Cell L) : Arc i j (rep L M i j) where
  path h := Cross.comm_mul_left (h.comm_z _).symm ((segment_path i j).cross h)
  dimer k := rep_dimer M i j k

theorem Arc.rep_cross (h : Arc i j A) (M : Mat L) (k l : Cell L) :
    Cross A (rep L M k l) (overlap i j k l) := by
  apply Cross.comm_mul_right _ (h.path (segment_path k l))
  apply center_commute
  intro r
  have he := h.path (loop_path r.1 r.2)
  rw [overlap,bit_pair,cross_zero] at he
  exact he

theorem Arc.flux (h : Arc i j A) (hL : 2 ≤ L) (k : Cell L) : Commute A (W k) := by
  have he := h.path (W_path hL k)
  rwa [overlap,bit_pair,cross_zero] at he

theorem Arc.rev (h : Arc i j A) : Arc j i A where
  path := by intro k l B hb; rw [overlap_flip]; exact h.path hb
  dimer k := by rw [add_comm]; exact h.dimer _

theorem Arc.join (h : Arc i j A) (k' : Arc j k B) : Arc i k (A*B) where
  path := by
    intro l m C hc
    simpa only [overlap_add] using (h.path hc).mul_left (k'.path hc)
  dimer l := by
    have he : ∀ a b c : Bit, a+b+(b+c) = a+c := by decide
    simpa only [he] using (h.dimer l).mul_left (k'.dimer l)

theorem Arc.sub (h : Arc i j A) (k : Arc i j B) : Arc i j (A-B) :=
  ⟨fun p => (h.path p).sub_left (k.path p),fun l => (h.dimer l).sub_left (k.dimer l)⟩

theorem Arc.smul (h : Arc i j A) (z : ℂ) : Arc i j (z • A) :=
  ⟨fun p => ((h.path p).symm.smul_right z).symm, fun l => ((h.dimer l).symm.smul_right z).symm⟩

theorem Arc.bracket (h : Arc i j A) (k' : Arc j k B) : Arc i k ⁅A,B⁆ :=
  (h.join k').sub (k'.rev.join h.rev).rev

theorem pauli_dimer (u : Site L) (a : Axis) (i : Cell L) :
    ∃ t, Cross (σ u a) (az i) t :=
  ⟨_,(σ_cross _ (i,false) a 2).mul_right (σ_cross _ (i,true) a 2)⟩

theorem Path.pauli (h : Path i j A) (u : Site L) (a : Axis) : ∃ t, Cross (σ u a) A t := by
  induction h with
  | refl => exact ⟨0,cross_zero.mpr (Commute.one_right _)⟩
  | single i b =>
    obtain ⟨_,hd⟩ := pauli_dimer u a (i+step b)
    exact ⟨_,((σ_cross _ _ _ _).mul_right (σ_cross _ _ _ _)).mul_right hd⟩
  | join _ _ ha hb =>
    obtain ⟨_,ha⟩ := ha
    obtain ⟨_,hb⟩ := hb
    exact ⟨_,ha.mul_right hb⟩
  | rev _ h => exact h
  | neg _ h =>
    obtain ⟨_,h⟩ := h
    exact ⟨_,by simpa only [neg_one_smul] using h.smul_right (-1)⟩

theorem Arc.conj (h : Arc i j A) (u : Site L) (a : Axis) :
    Arc i j (σ u a * A * σ u a) where
  path p := (h.path p).sandwich (p.pauli u a).choose_spec
  dimer k := (h.dimer k).sandwich (pauli_dimer u a k).choose_spec

end Arc
end Paths

namespace Paths
open Real

section Bracket
variable {L : ℕ} [NeZero L] {i j k l u : Cell L} {A B : Obs L} {M : Mat L}
  {S T : Finset (Cell L)} {m n : ℕ} {a b μ : ℝ}

def arcCost (u : Cell L) (μ : ℝ) (A : Obs L) (b : ℝ) :=
  ∃ n S i j, Shape S n ∧ u ∈ S ∧ i ∈ S ∧ j ∈ S ∧ Arc i j A ∧ On S A ∧ exp (μ*n)*‖A‖ ≤ b

theorem comm_norm {d : Type} [Fintype d] [DecidableEq d] (A B : Op d) :
    ‖⁅A,B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  exact le_of_eq (by ring)

theorem Arc.attached (ha : Arc i j A) (hb : Arc j k B)
    (hs : Shape S n) (ht : Shape T m) (hi : i ∈ S) (hj : j ∈ S) (hj' : j ∈ T) (hk : k ∈ T)
    (hu : u ∈ T) (hA : On S A) (hB : On T B) :
    ∃ U r s, Shape U (n+m) ∧ u ∈ U ∧ r ∈ U ∧ s ∈ U ∧ Arc r s ⁅A,B⁆ ∧ On U ⁅A,B⁆ := by
  refine ⟨S ∪ T,i,k,hs.glue ht hj hj',Finset.mem_union_right _ hu,
    Finset.mem_union_left _ hi, Finset.mem_union_right _ hk,ha.bracket hb,?_⟩
  rw [Ring.lie_def]
  exact (hA.times hB).sub (by rw [Finset.union_comm]; exact hB.times hA)

theorem Arc.overlap_cost (ha : Arc i j A) (hb : Arc k l B)
    (hs : Shape S n) (ht : Shape T m) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ T) (hl : l ∈ T)
    (hu : u ∈ T) (hA : On S A) (hB : On T B) (he : i=k ∨ i=l ∨ j=k ∨ j=l)
    (hn : exp (μ*n)*‖A‖ ≤ a) (hm : exp (μ*m)*‖B‖ ≤ b) :
    arcCost u μ ⁅A,B⁆ (2*a*b) := by
  have hz : ∃ U r s, Shape U (n+m) ∧ u ∈ U ∧ r ∈ U ∧ s ∈ U ∧ Arc r s ⁅A,B⁆ ∧ On U ⁅A,B⁆ := by
    rcases he with e|e|e|e
    · subst k; exact ha.rev.attached hb hs ht hj hi hk hl hu hA hB
    · subst l; exact ha.rev.attached hb.rev hs ht hj hi hl hk hu hA hB
    · subst k; exact ha.attached hb hs ht hi hj hk hl hu hA hB
    subst l; exact ha.attached hb.rev hs ht hi hj hl hk hu hA hB
  obtain ⟨U,r,s,hU,hu,hr,hs,he,ho⟩ := hz
  refine ⟨n+m,U,r,s,hU,hu,hr,hs,he,ho,?_⟩
  rw [Nat.cast_add,mul_add,Real.exp_add]
  calc
    _ ≤ exp (μ*n)*exp (μ*m)*(2*‖A‖*‖B‖) :=
      mul_le_mul_of_nonneg_left (comm_norm _ _) (by positivity)
    _ = 2*(exp (μ*n)*‖A‖)*(exp (μ*m)*‖B‖) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hm
      (by positivity) (mul_nonneg (by norm_num) ((by positivity : 0 ≤ exp (μ*n)*‖A‖).trans hn))

theorem Strip.rotor_eq (h : Strip M n S i) :
    rotor L M = (4 : ℂ)⁻¹ • ∑ j, rep L M j (j+i) := by
  rw [Paths.rotor_eq]
  apply congrArg ((4 : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (j+i)]
  · exact fun k _ hk => rep_zero (h.off _ _ hk)
  simp

theorem fourth {A : Obs L} (h : Budget (arcCost u μ) A a) :
    Budget (arcCost u μ) ((4 : ℂ)⁻¹ • A) a := by
  have hv : ‖(4 : ℂ)⁻¹‖ ≤ 1 := by norm_num
  refine (h.scale (4:ℂ)⁻¹ ?_).mono (mul_le_of_le_one_left h.nonneg hv)
  rintro X c ⟨n,S,i,j,hS,hu,hi,hj,hx,ho,hc⟩ _
  refine ⟨_,_,_,_,hS,hu,hi,hj,hx.smul _,ho.smul _,?_⟩
  rw [norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

end Bracket
end Paths

namespace Paths
open Real

section ArcAction
variable {L : ℕ} [NeZero L] {u : Cell L} {A : Obs L} {M : Mat L}
  {a b μ : ℝ}

def hit (i j r : Cell L) : Finset (Cell L) := {i,j,i-r,j-r}

omit [NeZero L] in
theorem hit_card (i j r : Cell L) : (hit i j r).card ≤ 4 := by
  unfold hit
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  simp

omit [NeZero L] in
theorem mem_hit {i j r k : Cell L} :
    k ∈ hit i j r ↔ k=i ∨ k=j ∨ k+r=i ∨ k+r=j := by
  simp [hit,eq_sub_iff_add_eq]

theorem packet_arc (hm : packet μ M a) (ha : 0 ≤ a) (hx : arcCost u μ A b) (hb : 0 ≤ b) :
    Budget (arcCost u μ) ⁅rotor L M,A⁆ (8*a*b) := by
  obtain ⟨n,S,r,hM,hn⟩ := hm
  obtain ⟨m,T,i,j,hT,hu,hi,hj,hA,ho,hb'⟩ := hx
  rw [hM.rotor_eq,Ring.lie_def,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply fourth
  have he : ∀ k ∈ Finset.univ, k ∉ hit i j r → rep L M k (k+r) * A - A * rep L M k (k+r) = 0 := by
    intro k _ hk
    have hh := (hA.rep_cross M k (k+r)).symm
    rw [mem_hit] at hk
    push Not at hk
    rw [overlap_symm] at hh
    simp [overlap,δ,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2] at hh
    exact sub_eq_zero.mpr hh.eq
  rw [← Finset.sum_subset (Finset.subset_univ _) he]
  have hc : ((hit i j r).card:ℝ) ≤ 4 := by exact_mod_cast hit_card i j r
  have hc' : (hit i j r).card * (2*a*b) ≤ 8*a*b :=
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*a*b)).trans (le_of_eq (by ring))
  refine Budget.mono ?_ hc'
  apply Budget.finite_sum
  intro k hk
  have hk₁ : k ∈ moveBy k S := by simpa [mem_move] using hM.start
  have hk₂ : k+r ∈ moveBy k S := by simpa [mem_move] using hM.finish
  exact Budget.atom ((rep_arc M k (k+r)).overlap_cost hA (hM.shape.move _) hT hk₁ hk₂ hi hj hu
    (hM.inside k) ho (mem_hit.mp hk)
    ((mul_le_mul_of_nonneg_left (rep_entry M k _) (exp_pos _).le).trans hn) hb') (by positivity)

theorem Thin.act (h : Thin μ M a) (hx : Budget (arcCost u μ) A b) :
    Budget (arcCost u μ) ⁅rotor L M,A⁆ (8*a*b) := by
  have hc := (rotor L).continuous_of_finiteDimensional
  refine Budget.bilinear h hx (fun V B => ⁅rotor L V,B⁆) ?_ ?_ ?_ (by norm_num)
    (fun _ _ _ _ h k i j => packet_arc h i k j)
  · simp only [Ring.lie_def]
    exact ((hc.comp continuous_fst).mul continuous_snd).sub
      (continuous_snd.mul (hc.comp continuous_fst))
  · intro U V X
    rw [map_add,Ring.lie_def,Ring.lie_def,Ring.lie_def,add_mul,mul_add]
    abel
  intro U V X
  rw [Ring.lie_def,Ring.lie_def,Ring.lie_def,add_mul,mul_add]
  abel

end ArcAction
end Paths

namespace Paths
open Real

section Injection
variable {L : ℕ} [NeZero L] {A : Obs L} {M : Mat L} {a μ : ℝ}

def injCost (μ : ℝ) := 2 * (1+μ⁻¹)

theorem injCost_pos (hμ : 0 < μ) : 0 < injCost μ := by unfold injCost; positivity

theorem exp_count (hμ : 0 < μ) (n : ℝ) (hn : 0 ≤ n) :
    (n+1) * exp (μ*n) * 2 ≤ injCost μ * exp ((2*μ)*n) := by
  have he := add_one_le_exp (μ*n)
  have hi : n+1 ≤ (1+μ⁻¹)*exp (μ*n) := by
    have he' : n ≤ μ⁻¹ * exp (μ*n) := by rw [le_inv_mul_iff₀ hμ]; linarith
    nlinarith
  rw [injCost,mul_assoc 2 μ, two_mul (μ*n),exp_add]
  linarith [mul_le_mul_of_nonneg_right hi (exp_pos (μ*n)).le]

def meets (i : Cell L) (S : Finset (Cell L)) := S.image (i - ·)

omit [NeZero L] in
theorem mem_meets {i k : Cell L} {S : Finset (Cell L)} :
    k ∈ meets i S ↔ i ∈ moveBy k S := by
  rw [meets,Finset.mem_image,mem_move]
  constructor
  · rintro ⟨a,ha,rfl⟩; simpa
  exact fun h => ⟨_,h,by simp⟩

def changeAt (u : Site L) (a : Axis) (A : Obs L) := A - σ u a * A * σ u a

theorem change_norm (u : Site L) (a : Axis) (A : Obs L) : ‖changeAt u a A‖ ≤ 2*‖A‖ := by
  have he : ‖σ u a * A * σ u a‖ = ‖A‖ := by
    simpa only [dress,show star (σ u a) = σ u a from σ_hermitian _ _] using
      norm_dress (σ_unitary u a) A
  exact (norm_sub_le _ _).trans (by rw [he,two_mul])

theorem packet_change (h : packet (2*μ) M a) (hμ : 0 < μ) (u : Site L) (p : Axis) :
    Budget (arcCost u.1 μ) (changeAt u p (rotor L M)) (injCost μ * a) := by
  obtain ⟨n,S,r,hm,ht⟩ := h
  rw [hm.rotor_eq,changeAt,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply fourth
  have he : ∀ k ∈ Finset.univ, k ∉ meets u.1 S →
      rep L M k (k+r) - σ u p * rep L M k (k+r) * σ u p = 0 := by
    intro k _ hk
    rw [mem_meets] at hk
    rw [((hm.inside k) u hk p).symm.eq,mul_assoc,σ_sq,mul_one,sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ _) he]
  have hc : ((meets u.1 S).card:ℝ) ≤ n+1 := by
    exact_mod_cast (show (meets u.1 S).card ≤ n+1 from Finset.card_image_le.trans hm.shape.card)
  have hcost : (meets u.1 S).card * (exp (μ*n) * (2*‖M‖)) ≤ injCost μ * a := by
    calc
      _ ≤ (n+1:ℝ) * (exp (μ*n) * (2*‖M‖)) := by gcongr
      _ = ((n+1:ℝ)*exp (μ*n)*2)*‖M‖ := by ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right (exp_count hμ _ (Nat.cast_nonneg n)) (norm_nonneg _)).trans
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ht (injCost_pos hμ).le
  refine Budget.mono ?_ hcost
  apply Budget.finite_sum
  intro k hk
  have hu := mem_meets.mp hk
  have hi : k ∈ moveBy k S := by simpa [mem_move] using hm.start
  have hj : k+r ∈ moveBy k S := by simpa [mem_move] using hm.finish
  have ho := On.spin (i := u) hu p
  have ha := rep_arc M k (k+r)
  exact Budget.atom ⟨n,_,_,_,hm.shape.move _,hu,hi,hj, ha.sub (ha.conj u p),
    (hm.inside k).sub ((ho.mul (hm.inside k)).mul ho),mul_le_mul_of_nonneg_left
      ((change_norm _ _ _).trans
        (mul_le_mul_of_nonneg_left (rep_entry M k _) (by norm_num))) (exp_pos _).le⟩
    (by positivity)

theorem Thin.change (h : Thin (2*μ) M a) (hμ : 0 < μ) (u : Site L) (p : Axis) :
    Budget (arcCost u.1 μ) (changeAt u p (rotor L M)) (injCost μ * a) := by
  apply Budget.map h (fun Z => changeAt u p (rotor L Z)) _ _ (injCost_pos hμ).le
  · exact fun Z b h _ => packet_change h hμ u p
  · have hc := (rotor L).continuous_of_finiteDimensional
    exact hc.sub ((continuous_const.mul hc).mul continuous_const)
  · intro U V
    simp only [changeAt,map_add,mul_add,add_mul]
    abel

end Injection
end Paths

end Arc

end Kitaev
