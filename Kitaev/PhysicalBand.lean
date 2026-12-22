module

public import Kitaev.Reference

/-!
# Local tests and spectral transport

This module proves factorization for separated local observables in the reference code,
computes the exact compression of bonds and fields onto aligned dimers, and bounds the
perturbation of a four-state spectral band under an operator-norm error.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Clustering

/-! ## Periodic geometry and local supports -/

section Distance
variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem ringDist_symm (s t : ZMod L) : ringDist s t = ringDist t s := min_comm _ _

theorem ringDist_sub_le (s t : ZMod L) : ringDist s t ≤ s.val + t.val := by
  unfold ringDist
  rcases le_total t.val s.val with h | h
  · rw [ZMod.val_sub h]; omega
  rw [ZMod.val_sub h]; omega

theorem ringDist_triangle (s t u : ZMod L) :
    ringDist s u ≤ ringDist s t + ringDist t u := by
  have h₁ := ZMod.val_add_le (s-t) (t-u)
  have h₂ := ZMod.val_add_le (u-t) (t-s)
  have h₃ := ringDist_sub_le (s-t) (u-t)
  have h₄ := ringDist_sub_le (t-s) (t-u)
  simp only [sub_add_sub_cancel,ringDist,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_left] at *
  omega

omit [NeZero L] in
theorem separation_symm (i k : Site L) : separation i k = separation k i := by
  unfold separation
  rw [ringDist_symm i.1.1, ringDist_symm i.1.2]

omit [NeZero L] in
@[simp] theorem separation_self (i : Site L) : separation i i = 0 := by
  simp [separation,ringDist]

theorem separation_triangle (i j k : Site L) :
    separation i k ≤ separation i j + separation j k := by
  apply max_le
  · exact (ringDist_triangle _ j.1.1 _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  exact (ringDist_triangle _ j.1.2 _).trans
    (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem separation_le (i j : Site L) : separation i j ≤ L := by
  exact max_le ((min_le_left _ _).trans (ZMod.val_le _))
    ((min_le_left _ _).trans (ZMod.val_le _))

omit [NeZero L] in
theorem ringDist_succ (s : ZMod L) : ringDist s (s+1) ≤ 1 := by
  refine (min_le_right _ _).trans ?_
  rw [add_sub_cancel_left, ← Nat.cast_one (R := ZMod L), ZMod.val_natCast]
  exact Nat.mod_le _ _

theorem local_spin (i : Site L) (a : Axis) : Local i 0 (σ i a) := by
  intro j h k
  exact σ_commute (by rintro rfl; simp at h) _ _

theorem Local.mono {i j : Site L} {r s : ℕ} {O : Obs L}
    (h : Local i r O) (hs : r + separation i j ≤ s) : Local j s O := by
  intro k hk
  have := separation_triangle j i k
  rw [separation_symm j i] at this
  exact h k (by omega)

theorem Local.mul {i : Site L} {r : ℕ} {A B : Obs L}
    (ha : Local i r A) (hb : Local i r B) : Local i r (A*B) :=
  fun j hj b => (ha j hj b).mul_left (hb j hj b)

theorem Local.smul {i : Site L} {r : ℕ} {A : Obs L}
    (ha : Local i r A) (c : ℂ) : Local i r (c • A) :=
  fun j hj b => (ha j hj b).smul_left c

theorem Local.add {i : Site L} {r : ℕ} {A B : Obs L}
    (ha : Local i r A) (hb : Local i r B) : Local i r (A+B) :=
  fun j hj b => (ha j hj b).add_left (hb j hj b)

end Distance

section Insertion
variable {α d : Type} [Fintype d] [DecidableEq d] {f : α → Op d}
variable {X Y : Op d}

theorem Checks.insert (hc : Checks f) (l : List α)
    (h : ∀ i, Commute X (f i) ∨ Commute Y (f i)) :
    vacuum l f * X * Y * vacuum l f = vacuum l f * X * vacuum l f * Y * vacuum l f := by
  suffices ∀ k : List α, k ⊆ l →
      vacuum l f * X * vacuum k f * Y * vacuum l f = vacuum l f * X * Y * vacuum l f from
    (this l (List.Subset.refl _)).symm
  intro k hk
  induction k with
  | nil => simp
  | cons i k ih =>
    have hi := hk List.mem_cons_self
    have hp : Commute (vacuum l f) (f i) :=
      (vacuum_commute fun j _ => hc.commute i j).symm
    have he := accept_fixed (hc.fixed hi)
    rw [vacuum_cons]
    rcases h i with h | h
    · rw [← mul_assoc, (accept_commute (hp.mul_left h)).eq, ← mul_assoc, he]
      exact ih (List.subset_of_cons_subset hk)
    have ht : Commute (vacuum k f) (f i) :=
      (vacuum_commute fun j _ => hc.commute i j).symm
    rw [← mul_assoc, mul_assoc _ (vacuum k f) Y, mul_assoc _ (accept (f i)),
      (accept_commute (ht.mul_left h)).symm.eq, ← mul_assoc, mul_assoc _ (accept (f i)),
      he, ← mul_assoc]
    exact ih (List.subset_of_cons_subset hk)

end Insertion

section Clustering
variable {L : ℕ} [NeZero L] {X Y : Obs L} {i j : Site L} {k m : ℕ}

theorem Local.check_far (hL : 2 ≤ L) (hx : Local i k X) (hd : k+1 < separation i j) :
    Commute X (physicalCheck j) := by
  obtain ⟨r,p⟩ := j
  have ht (s : Cell L) (h : separation (r,p) (s,false) ≤ 1) (q : Bool) (a : Axis) :
      Commute X (σ (s,q) a) := by
    have he := separation_triangle i (s,q) (r,p)
    rw [separation_symm (s,q)] at he
    have : separation (r,p) (s,q) ≤ 1 := h
    exact hx _ (by omega) _
  have hor : separation (r,p) (r+ex,false) ≤ 1 := by
    simp [separation, ex, ringDist_succ, show ringDist r.2 r.2 = 0 by simp [ringDist]]
  have ver : separation (r,p) (r+ey,false) ≤ 1 := by
    simp [separation, ey, ringDist_succ, show ringDist r.1 r.1 = 0 by simp [ringDist]]
  have dg : separation (r,p) (r+diagStep,false) ≤ 1 := by
    simp [separation,diagStep,ex,ey,ringDist_succ]
  have h₀ : separation (r,p) (r,false) ≤ 1 := by simp [separation,ringDist]
  cases p
  · exact (ht _ h₀ false 2).mul_right (ht _ h₀ true 2)
  change Commute X (W r)
  rw [W_hexagon hL]
  exact ((ht _ h₀ false 2).mul_right ((ht _ hor true 1).mul_right (ht _ hor false 0))).mul_right
    ((ht _ dg true 2).mul_right ((ht _ ver false 1).mul_right (ht _ ver true 0)))

theorem code_insert (hL : 2 ≤ L) (hx : Local i k X) (hy : Local j m Y)
    (hd : k+m+2 < separation i j) :
    code L * X * Y * code L = code L * X * code L * Y * code L := by
  apply (physical_checks L).insert
  intro s
  by_cases h : k+1 < separation i s
  · exact Or.inl (hx.check_far hL h)
  have ht := separation_triangle i s j
  rw [separation_symm s j] at ht
  exact Or.inr (hy.check_far hL (by omega))

theorem code_product (hL : 2 ≤ L) (hx : Local i k X) (hy : Local j m Y)
    (hd : k+m+2 < separation i j) {c d : ℂ} (hc : code L * X * code L = c • code L)
    (hd' : code L * Y * code L = d • code L) :
    code L * (X * Y) * code L = (c*d) • code L := by
  rw [← mul_assoc, code_insert hL hx hy hd, hc, Matrix.smul_mul, Matrix.smul_mul,
    hd', smul_smul]

theorem code_clustering (hL : 2 ≤ L) (hl : Even L) {R : Obs L}
    (hr : State R) (hp : code L * R = R) (hx : Local i k X) (hy : Local j m Y)
    (hd : k+m+2 < separation i j) (hk : 2*k+3 ≤ L) :
    mean R (X*Y) = mean R X * mean R Y := by
  have hh := (physical_checks L).hermitian (sites L)
  change (code L).IsHermitian at hh
  obtain ⟨c,hc⟩ := code_scalar hl hL hk hx
  have h₁ := hr.compress hh hp
  have he : mean R (code L) = 1 := by rw [mean, trace_mul_comm, hp,hr.2]
  rw [← h₁ (X*Y), ← h₁ X, ← mul_assoc, code_insert hL hx hy hd, hc,
    Matrix.smul_mul, Matrix.smul_mul, mean_smul, h₁, mean_smul, he, mul_one]

theorem code_connected (hL : 2 ≤ L) (hl : Even L) {R : Obs L}
    (hr : State R) (hp : code L * R = R) (hd : 2 < separation i j) (a b : Axis) :
    connected R i j a b = 0 := by
  have hs := separation_le i j
  exact sub_eq_zero.mpr (code_clustering hL hl hr hp (local_spin i a)
    (local_spin j b) hd (by omega))

end Clustering

section OneSpin
variable {L : ℕ} [NeZero L]

theorem transverse_az (i : Site L) {a : Axis} (ha : a ≠ 2) (r : Cell L) :
    Cross (σ i a) (az r) (δ i.1 r) := by
  obtain ⟨s,p⟩ := i
  cases p
  · apply Cross.mul_right_comm _ (sa_sb s r a 2)
    simpa [δ,ha] using sa_cross s r a 2
  apply Cross.comm_mul_right (sa_sb r s 2 a).symm
  simpa [δ,ha] using sb_cross s r a 2

theorem spin_code_zero (hL : 2 ≤ L) (i : Site L) (a : Axis) :
    code L * σ i a * code L = 0 := by
  by_cases ha : a = 2
  · subst a
    obtain ⟨r,p⟩ := i
    cases p
    · exact tz_killed hL r
    change code L * sb r 2 * code L = 0
    rw [← tz_az, ← mul_assoc, mul_assoc _ (az r), az_code, tz_killed hL]
  refine (physical_checks L).killed (mem_sites (i.1,false)) ?_
  simpa [physicalCheck] using (transverse_az i ha i.1).symm

end OneSpin

theorem penalty_eq {L : ℕ} [NeZero L] (hL : 2 ≤ L) (a b : ℝ) :
    penalty L a b = reference L a b := by
  have hh (r : Cell L) : hexagon r = W r := (W_hexagon hL r).symm
  simp only [penalty, reference, Q, F, reject, accept, sub_eq_add_neg, hh]
  rfl

end Clustering

section Dimer

/-! ## Global dimer parity and the action of transverse fields -/

section Parity
variable {L : ℕ} [NeZero L]

def parity (L : ℕ) [NeZero L] : Obs L := word (cells L) az
def reverseXY (h : Triple) : Triple := ![-h 0,-h 1,h 2]

theorem parity_reflect (L : ℕ) [NeZero L] : Reflection (parity L) :=
  (dimer_checks _).word_reflect _

theorem parity_aligned (L : ℕ) [NeZero L] : parity L * aligned L = aligned L :=
  word_fixed fun _ _ => az_aligned _

theorem aligned_parity (L : ℕ) [NeZero L] : aligned L * parity L = aligned L := by
  have hh := (dimer_checks L).hermitian (cells L)
  change (aligned L).IsHermitian at hh
  simpa only [conjTranspose_mul, hh.eq, (parity_reflect L).herm.eq] using
    congrArg conjTranspose (parity_aligned L)

theorem parity_spin (i : Site L) (a : Axis) :
    Cross (parity L) (σ i a) (if a = 2 then 0 else 1) := by
  by_cases ha : a = 2
  · subst a
    simp only [ite_true,cross_zero]
    obtain ⟨r,p⟩ := i
    cases p
    · exact (word_commute fun _ _ => (az_tz _ _).symm).symm
    exact (word_commute fun _ _ => (sa_sb _ _ _ _).symm.mul_right (sb_same _ _ _)).symm
  have hh := (cross_word (cells L) _ (fun r _ => transverse_az i ha r)).symm
  have hs : (Finset.univ.sum (δ i.1)) = 1 := by
    change (∑ r, δ i.1 r) = 1
    simp [δ]
  simpa [parity,cells,ha,← List.sum_toFinset _ (Finset.nodup_toList _),hs] using hh

theorem parity_pair (e : Site L × Site L) (a : Axis) : Commute (parity L) (pair e a) := by
  simpa [pair] using (parity_spin e.1 a).mul_right (parity_spin e.2 a)

theorem parity_H (K : Triple) (J : ℝ) (h : Triple) :
    parity L * H K J h L = H K J (reverseXY h) L * parity L := by
  have he (i : Site L) (a : Axis) :
      parity L * ((h a : ℂ) • σ i a) = ((reverseXY h a : ℂ) • σ i a) * parity L := by
    rw [Matrix.mul_smul, Matrix.smul_mul, parity_spin]
    fin_cases a <;> simp [reverseXY,Axis]
  unfold H
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, Finset.mul_sum,
    Finset.sum_mul, he, Matrix.mul_smul, Matrix.smul_mul, (parity_pair _ _).eq]

theorem parity_kill {U X : Obs L} (hu : Commute (parity L) U) (hx : Cross (parity L) X 1) :
    aligned L * (Uᴴ * X * U) * aligned L = 0 := by
  have hh : Commute (parity L) Uᴴ :=
    cross_zero.mp ((cross_zero.mpr hu).star_right (parity_reflect _).herm)
  have hc := cross_one.mp ((Cross.comm_mul_right hh hx).mul_right_comm hu)
  apply neg_matrix_eq_self
  calc
    _ = aligned L * (parity L * (Uᴴ * X * U)) * aligned L := by
      rw [hc, mul_neg, neg_mul, mul_assoc (aligned L) (_ * parity L), mul_assoc _ (parity L),
        parity_aligned, mul_assoc]
    _ = _ := by rw [← mul_assoc, aligned_parity]

end Parity

/-! ## The exact compression before any change of basis -/

section DimerCompression
variable {L : ℕ} [NeZero L]

def pin (A : Obs L) := aligned L * A * aligned L

theorem pin_add (A B : Obs L) : pin (A+B) = pin A + pin B := by
  rw [pin, mul_add, add_mul]; rfl

theorem pin_sub (A B : Obs L) : pin (A-B) = pin A - pin B := by
  rw [pin, mul_sub, sub_mul]; rfl

theorem pin_neg (A : Obs L) : pin (-A) = -pin A := by
  rw [pin, mul_neg, neg_mul]; rfl

theorem pin_smul (c : ℂ) (A : Obs L) : pin (c • A) = c • pin A := by
  rw [pin, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem pin_sum {α : Type} [Fintype α] (A : α → Obs L) :
    pin (∑ i, A i) = ∑ i, pin (A i) := by
  simp only [pin, Finset.mul_sum, Finset.sum_mul]

theorem tz_aligned (r : Cell L) : Commute (tz r) (aligned L) :=
  vacuum_commute fun _ _ => (az_tz _ _).symm

theorem pin_spin_z (i : Site L) : pin (σ i 2) = tz i.1 * aligned L := by
  obtain ⟨r,p⟩ := i
  have hh : σ (r,p) 2 * aligned L = tz r * aligned L := by
    cases p
    · rfl
    change sb r 2 * _ = _
    rw [← tz_az, mul_assoc, az_aligned]
  rw [pin, mul_assoc, hh, ← mul_assoc, (tz_aligned _).symm.eq,
    mul_assoc, (aligned_proj _).isIdempotentElem.eq]

theorem pin_spin_xy (i : Site L) {a : Axis} (ha : a ≠ 2) : pin (σ i a) = 0 :=
  (dimer_checks L).killed (mem_cells i.1) (by simpa using (transverse_az i ha i.1).symm)

theorem pin_zz (r s : Cell L) :
    pin (sa r 2 * sb s 2) = tz r * tz s * aligned L := by
  rw [pin, ← tz_az, ← mul_assoc (sa r 2), ← mul_assoc, mul_assoc _ (az s), az_aligned]
  change aligned L * (tz r * tz s) * _ = _
  rw [((tz_aligned r).mul_left (tz_aligned s)).symm.eq,
    mul_assoc, (aligned_proj _).isIdempotentElem.eq]

theorem pin_other {r s : Cell L} (hn : r ≠ s) {a : Axis} (ha : a ≠ 2) :
    pin (sa r a * sb s a) = 0 := by
  refine (dimer_checks L).killed (mem_cells r) ?_
  have h := (transverse_az (r,false) ha r).mul_left (transverse_az (s,true) ha r)
  simpa [sa,sb,δ,Ne.symm hn] using h.symm

theorem yy_dimer (r : Cell L) : sa r 1 * sb r 1 = -(tx r * az r) := by
  have ha : sa r 0 * sa r 2 = -(Complex.I • sa r 1) := σ_countercyclic (r,false) 2
  have hb : sb r 0 * sb r 2 = -(Complex.I • sb r 1) := σ_countercyclic (r,true) 2
  rw [tx, az, (sa_sb _ _ _ _).symm.mul_mul_mul_comm, ha, hb, neg_mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem pin_dimer_xy (r : Cell L) :
    pin (sa r 0 * sb r 0) + pin (sa r 1 * sb r 1) = 0 := by
  rw [yy_dimer, pin_neg, ← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  rw [pin, pin, ← mul_assoc (aligned L) (tx r), mul_assoc _ (az r), az_aligned]; rfl

theorem pin_dimer_z (r : Cell L) : pin (sa r 2 * sb r 2) = aligned L := by
  rw [pin_zz, (tz_reflect r).sq, one_mul]

theorem pin_HK (hL : 2 ≤ L) (K : Triple) (r : Cell L) :
    pin (∑ a, (K a : ℂ) • pair (bond L r a) a) = (K 2 : ℂ) • aligned L := by
  have hx : r ≠ r+ex := (ne_eq _ _).mpr (fun e => ex_ne hL (add_left_cancel (e.symm.trans (add_zero r).symm)))
  have hy : r ≠ r+ey := (ne_eq _ _).mpr (fun e => ey_ne hL (add_left_cancel (e.symm.trans (add_zero r).symm)))
  have hz : pair (bond L r 2) 2 = sa r 2 * sb r 2 := by simp [bond,pair,sa,sb,show r+(0,0) = r from add_zero r]
  rw [Fin.sum_univ_three, pin_add, pin_add, pin_smul, pin_smul, pin_smul, hz, pin_dimer_z,
    show pair (bond L r 0) 0 = sa r 0 * sb (r+ex) 0 from rfl,
    show pair (bond L r 1) 1 = sa r 1 * sb (r+ey) 1 from rfl, pin_other hx (by decide),
    pin_other hy (by decide), smul_zero, smul_zero, add_zero, zero_add]

theorem pin_HJ (hL : 2 ≤ L) (r : Cell L) :
    pin (∑ a, ∑ b, pair (bond L r a) b) =
      (tz r * tz (r+ex) + tz r * tz (r+ey)) * aligned L + aligned L := by
  have he (s : Cell L) (hn : r ≠ s) :
      pin (∑ b, sa r b * sb s b) = tz r * tz s * aligned L := by
    rw [Fin.sum_univ_three, pin_add, pin_add, pin_other hn (by decide), pin_other hn (by decide),
      pin_zz, add_zero, zero_add]
  have hz (a : Axis) : pair (bond L r 2) a = sa r a * sb r a := by simp [bond,pair,sa,sb,show r+(0,0) = r from add_zero r]
  rw [Fin.sum_univ_three, pin_add, pin_add]
  simp only [hz]
  change pin (∑ b, sa r b * sb (r+ex) b) + pin (∑ b, sa r b * sb (r+ey) b) + _ = _
  rw [he _ (fun e => ex_ne hL (add_left_cancel (e.symm.trans (add_zero r).symm))),
    he _ (fun e => ey_ne hL (add_left_cancel (e.symm.trans (add_zero r).symm))), Fin.sum_univ_three, pin_add, pin_add,
    pin_dimer_xy, pin_dimer_z, zero_add, add_mul]

theorem pin_field (h : Triple) (r : Cell L) :
    pin (∑ p : Bool, ∑ a, (h a : ℂ) • σ (r,p) a) = (2 * (h 2 : ℂ)) • (tz r * aligned L) := by
  simp only [Fintype.sum_bool, Fin.sum_univ_three, pin_add, pin_smul,
    pin_spin_xy _ (show (0 : Axis) ≠ 2 by decide),
    pin_spin_xy _ (show (1 : Axis) ≠ 2 by decide), smul_zero, add_zero, zero_add,
    pin_spin_z, mul_smul, two_smul]

end DimerCompression

theorem pin_H {L : ℕ} [NeZero L] (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) :
    pin (H K J h L) = Hτ K J h L * aligned L := by
  rw [H, pin_sub, pin_add, pin_neg, pin_sum, pin_smul, pin_sum,
    Fintype.sum_prod_type (α₁ := Cell L) (α₂ := Bool), pin_sum, Hτ]
  simp only [pin_HK hL, pin_HJ hL, pin_field, ← Finset.sum_neg_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  conv_rhs =>
    rw [sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, sub_smul]
  rw [smul_add]
  change -((K 2 : ℂ) • aligned L) + ((J : ℂ) •
    ((tz r * tz (r+ex) + tz r * tz (r+ey)) * aligned L) + (J : ℂ) • aligned L) -
      (2 * (h 2 : ℂ)) • (tz r * aligned L) =
    (J : ℂ) • aligned L - (K 2 : ℂ) • aligned L + (J : ℂ) •
    ((tz r * tz (r+ex) + tz r * tz (r+ey)) * aligned L) -
      (2 * (h 2 : ℂ)) • (tz r * aligned L)
  abel

end Dimer

section Transport

/-! ## Transport of an isolated space by a unitary -/

section Dressing
open scoped MatrixOrder
variable {d : Type} [Fintype d] {U A B P : Op d}

def dress (U A : Op d) := U * A * star U

theorem dress_add (U A B : Op d) : dress U (A+B) = dress U A + dress U B := by
  simp only [dress, mul_add, add_mul]

theorem dress_sub (U A B : Op d) : dress U (A-B) = dress U A - dress U B := by
  simp only [dress, mul_sub, sub_mul]

theorem dress_smul {R : Type} [Monoid R] [DistribMulAction R ℂ] [IsScalarTower R ℂ ℂ] [SMulCommClass R ℂ ℂ]
    (U A : Op d) (z : R) : dress U (z • A) = z • dress U A := by
  rw [dress, Matrix.mul_smul, Matrix.smul_mul]; rfl

variable [DecidableEq d]

theorem dress_mul (hu : U ∈ unitary (Op d)) (A B : Op d) :
    dress U (A*B) = dress U A * dress U B := by
  simp only [dress]
  rw [← mul_assoc (U*A*star U), ← mul_assoc (U*A*star U), mul_assoc (U*A), hu.1,
    mul_one, mul_assoc U A B]

theorem dress_one (hu : U ∈ unitary (Op d)) : dress U 1 = 1 := by
  rw [dress, mul_one, hu.2]

theorem star_unit {U : Op d} (hu : U ∈ unitary (Op d)) : star U ∈ unitary (Op d) := by
  constructor <;> rw [star_star]
  · exact hu.2
  exact hu.1

theorem dress_cancel (hu : U ∈ unitary (Op d)) (A : Op d) :
    dress U (dress (star U) A) = A := by
  rw [dress, dress, star_star, ← mul_assoc, ← mul_assoc, hu.2, one_mul, mul_assoc,
    hu.2, mul_one]

theorem dress_cancel' (hu : U ∈ unitary (Op d)) (A : Op d) :
    dress (star U) (dress U A) = A := by
  simpa only [star_star] using dress_cancel (star_unit hu) A

theorem norm_dress (hu : U ∈ unitary (Op d)) (A : Op d) : ‖dress U A‖ = ‖A‖ := by
  exact (CStarRing.norm_mul_coe_unitary (U*A) ⟨star U, star_unit hu⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨U,hu⟩ A)

omit [DecidableEq d] in
theorem dress_herm (U : Op d) (h : A.IsHermitian) : (dress U A).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, dress, star_mul, star_star, star_mul,
    star_eq_conjTranspose A, h.eq, mul_assoc]

omit [DecidableEq d] in
theorem dress_mono (U : Op d) (h : A ≤ B) : dress U A ≤ dress U B := by
  rw [← sub_nonneg, ← dress_sub]
  exact nonneg_iff_posSemidef.mpr ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same U)

theorem Isolated.dress_unitary {e g : ℝ} (h : Isolated A P e g) (hu : U ∈ unitary (Op d)) :
    Isolated (dress U A) (dress U P) e g where
  herm := dress_herm _ h.herm
  proj := unitary_projector hu h.proj
  rank := (unitary_rank hu h.proj).trans h.rank
  positive := h.positive
  ground := by rw [← dress_mul hu, h.ground, dress_smul]
  bound := by
    have hh := dress_mono U h.bound
    rwa [dress_add, dress_smul, dress_smul, dress_sub, dress_one hu] at hh

end Dressing

/-! ## Compression onto a nearby band -/

section Leakage
variable {d : Type} [Fintype d] [DecidableEq d] {B P U X Y : Op d}
  {δ η : ℝ} {z : ℂ}

theorem proj_mul_left (hp : IsStarProjection P) (X : Op d) : ‖P*X‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ hp))

theorem proj_mul_right (hp : IsStarProjection P) (X : Op d) : ‖X*P‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _ hp))

theorem proj_compress (hp : IsStarProjection P) (X : Op d) : ‖P*X*P‖ ≤ ‖X‖ :=
  (proj_mul_right hp _).trans (proj_mul_left hp _)

theorem proj_norm_one (hp : IsStarProjection P) (hn : P ≠ 0) : ‖P‖ = 1 := by
  have h := norm_mul_le P P
  rw [hp.isIdempotentElem.eq] at h
  exact (IsStarProjection.norm_le P hp).antisymm (le_of_mul_le_mul_left
    (by rw [mul_one]; exact h) (norm_pos_iff.mpr hn))

theorem scalar_norm (hp : IsStarProjection P) (hn : P ≠ 0)
    (he : P * X * P = z • P) : ‖z‖ ≤ ‖X‖ := by
  have h := proj_compress hp X
  rwa [he, norm_smul, proj_norm_one hp hn, mul_one] at h

theorem proj_smul_one (hp : IsStarProjection P) (z : ℂ) :
    P * (z • (1 : Op d)) * P = z • P := by
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hp.isIdempotentElem.eq]

theorem transfer_norm (hp : IsStarProjection P) (hb : IsStarProjection B)
    (hleak : ‖(1-P) * B‖ ≤ δ) (X : Op d) :
    ‖B * X * B‖ ≤ ‖P*X*P‖ + 2 * δ * ‖X‖ := by
  have ht : ‖B*(1-P)‖ ≤ δ := by
    rwa [← norm_star, star_mul, hp.one_sub.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq]
  have h₁ : ‖B * (P*X*P) * B‖ ≤ ‖P*X*P‖ := proj_compress hb _
  have h₂ : ‖B*(1-P) * X * B‖ ≤ δ * ‖X‖ :=
    (proj_mul_right hb _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
  have h₃ : ‖B*(P * (X * ((1-P)*B)))‖ ≤ δ * ‖X‖ :=
    (proj_mul_left hb _).trans ((proj_mul_left hp _).trans
      ((norm_mul_le _ _).trans (by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left hleak (norm_nonneg _))))
  have he : B * X * B = B * (P*X*P) * B + B*(1-P) * X * B + B*(P * (X * ((1-P)*B))) := by
    simp only [mul_assoc, sub_mul, one_mul, mul_sub]
    abel
  rw [he, show 2 * δ * ‖X‖ = δ * ‖X‖ + δ * ‖X‖ by ring, ← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

theorem transfer_scalar [Nonempty d] (hp : IsStarProjection P) (hb : IsStarProjection B)
    (hleak : ‖(1-P) * B‖ ≤ δ) (he : ‖P*X*P-z • P‖ ≤ η) :
    ‖B*X*B-z • B‖ ≤ η + 2 * δ * (‖X‖ + ‖z‖) := by
  have h := transfer_norm hp hb hleak (X - z • 1)
  rw [mul_sub, sub_mul, proj_smul_one hb, mul_sub, sub_mul, proj_smul_one hp] at h
  refine h.trans (add_le_add he (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans hleak))))
  exact (norm_sub_le _ _).trans (by rw [norm_smul, norm_one, mul_one])

theorem dress_scalar (hp : IsStarProjection P) (hu : U ∈ unitary (Op d))
    (hd : ‖dress (star U) X - Y‖ ≤ η) (he : P * Y * P = z • P) :
    ‖dress U P * X * dress U P - z • dress U P‖ ≤ η := by
  have hh := (proj_compress hp _).trans hd
  rwa [← norm_dress hu, mul_sub, sub_mul, he, dress_sub, dress_smul, dress_mul hu,
    dress_mul hu, dress_cancel hu] at hh

end Leakage

section MeanTransfer
variable {d : Type} [Fintype d] [DecidableEq d] {R P U X Y S T : Op d}
  {δ η : ℝ} {z w : ℂ} {V : Frame d}

theorem InBand.scalar (hr : InBand V R) (he : ‖band V * X * band V - z • band V‖ ≤ η) :
    ‖mean R X - z‖ ≤ η := by
  have hm := (norm_mean_le hr.1 _).trans he
  have h₁ : mean R (band V) = 1 := by rw [mean, trace_mul_comm, hr.2, hr.1.2]
  rwa [mean_sub, hr.1.compress (band_hermitian _) hr.2, mean_smul, h₁, mul_one] at hm

theorem error_prod {E : Type} [NormedRing E] {A B C D : E}
    (h₁ : ‖A‖ ≤ 1) (h₂ : ‖D‖ ≤ 2) (h₃ : ‖A-B‖ ≤ η) (h₄ : ‖C-D‖ ≤ η) :
    ‖A*C-B*D‖ ≤ 3*η := by
  have hAC := (norm_mul_le A (C-D)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₄)
  have hBD := (norm_mul_le (A-B) D).trans (mul_le_mul h₃ h₂ (norm_nonneg _)
    ((norm_nonneg _).trans h₃))
  rw [show A*C-B*D = A*(C-D)+(A-B)*D by rw [mul_sub,sub_mul]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hAC hBD).trans (by linarith))

theorem transfer_connected [Nonempty d] (hp : IsStarProjection P) (hn : P ≠ 0)
    (hu : U ∈ unitary (Op d)) (hr : InBand V R)
    (hleak : ‖(1-dress U P) * band V‖ ≤ δ)
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (hs : ‖S‖ ≤ 2) (ht : ‖T‖ ≤ 2)
    (hxs : ‖dress (star U) X - S‖ ≤ η) (hyt : ‖dress (star U) Y - T‖ ≤ η)
    (hz : P*S*P = z • P) (hw : P*T*P = w • P) (hzw : P*(S*T)*P = (z*w) • P) :
    ‖mean R (X*Y) - mean R X * mean R Y‖ ≤ 6*η + 28*δ := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans hleak
  have hZ := (scalar_norm hp hn hz).trans hs
  have hW := (scalar_norm hp hn hw).trans ht
  have hXY : ‖X*Y‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)
  have hZW : ‖z*w‖ ≤ 4 := by
    rw [norm_mul]
    exact (mul_le_mul hZ hW (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hP : IsStarProjection (dress U P) := unitary_projector hu hp
  have h₁ : ‖mean R X - z‖ ≤ η + 6*δ :=
    (hr.scalar (transfer_scalar hP (band_proj V) hleak (dress_scalar hp hu hxs hz))).trans
      (by rw [show 6*δ = 2*δ*(1+2) by ring]; gcongr)
  have h₂ : ‖mean R Y - w‖ ≤ η + 6*δ :=
    (hr.scalar (transfer_scalar hP (band_proj V) hleak (dress_scalar hp hu hyt hw))).trans
      (by rw [show 6*δ = 2*δ*(1+2) by ring]; gcongr)
  have h₃ : ‖dress (star U) (X*Y) - S*T‖ ≤ 3*η := by
    rw [dress_mul (star_unit hu)]
    exact error_prod ((norm_dress (star_unit hu) X).le.trans hx) ht hxs hyt
  have h₄ : ‖mean R (X*Y) - z*w‖ ≤ 3*η + 10*δ :=
    (hr.scalar (transfer_scalar hP (band_proj V) hleak (dress_scalar hp hu h₃ hzw))).trans
      (by rw [show 10*δ = 2*δ*(1+4) by ring]; gcongr)
  have h₅ := error_prod ((norm_mean_le hr.1 X).trans hx) hW h₁ h₂
  rw [norm_sub_rev _ (z*w)] at h₅
  exact (norm_sub_le_norm_sub_add_norm_sub _ (z*w) _).trans
    ((add_le_add h₄ h₅).trans (le_of_eq (by ring)))

end MeanTransfer

end Transport

section NormalForm

/-! ## Quasilocal action on observables -/

section Localizing
variable {L : ℕ} [NeZero L] {U : Obs L} {a : ℝ} {G : ℕ → ℝ}

/-- A uniform estimate for the local truncation of a conjugated observable.
No relation between n and the initial radius r is required. -/
def Localizes (U : Obs L) (a : ℝ) (G : ℕ → ℝ) : Prop :=
  ∀ (r : ℕ) (i : Site L) (O : Obs L), Local i r O → ∀ n : ℕ,
    ∃ T : Obs L, Local i n T ∧ ‖dress (star U) O - T‖ ≤ G r * ‖O‖ * Real.exp (-a * n)

theorem Localizes.truncate (hl : Localizes U a G) (hu : U ∈ unitary (Obs L))
    {r : ℕ} {i : Site L} {O : Obs L} (ho : Local i r O) (n : ℕ) :
    ∃ T : Obs L, Local i n T ∧ ‖dress (star U) O - T‖ ≤ G r * ‖O‖ * Real.exp (-a * n) ∧
      ‖T‖ ≤ 2 * ‖O‖ := by
  by_cases he : ‖O‖ ≤ G r * ‖O‖ * Real.exp (-a * n)
  · exact ⟨0, fun _ _ _ => Commute.zero_left _, by rwa [sub_zero,norm_dress (star_unit hu)],
      by rw [norm_zero]; positivity⟩
  obtain ⟨T,ht,hh⟩ := hl r i O ho n
  refine ⟨T,ht,hh,?_⟩
  have hn := norm_sub_norm_le T (dress (star U) O)
  rw [norm_sub_rev, norm_dress (star_unit hu)] at hn
  linarith only [hn,hh,not_le.mp he]

theorem code_ne (hL : 2 ≤ L) (hl : Even L) : code L ≠ 0 := by
  intro he
  have h := code_rank hL hl
  rw [he, rank_zero] at h
  contradiction

theorem Localizes.compress (hl : Localizes U a G) (hu : U ∈ unitary (Obs L))
    (hL : 2 ≤ L) (hev : Even L) {V : Frame (Space L)} {δ : ℝ}
    (hleak : ‖(1-dress U (code L)) * band V‖ ≤ δ)
    {r : ℕ} {i : Site L} {O : Obs L} (ho : Local i r O) {n : ℕ} (hn : 2*n+3 ≤ L) :
    ∃ z : ℂ, ‖band V * O * band V - z • band V‖ ≤
      (G r * Real.exp (-a * n) + 6 * δ) * ‖O‖ := by
  obtain ⟨T,ht,hh,hT⟩ := hl.truncate hu ho n
  obtain ⟨z,hz⟩ := code_scalar hev hL hn ht
  have hZ := (scalar_norm (code_proj L) (code_ne hL hev) hz).trans hT
  have hp : IsStarProjection (dress U (code L)) := unitary_projector hu (code_proj _)
  refine ⟨z,(transfer_scalar hp (band_proj _) hleak (dress_scalar (code_proj _) hu hh hz)).trans ?_⟩
  have hd : 0 ≤ δ := (norm_nonneg _).trans hleak
  calc
    _ ≤ G r * ‖O‖ * Real.exp (-a * n) + 2 * δ * (‖O‖ + 2 * ‖O‖) := by gcongr
    _ = _ := by ring

theorem Localizes.connected (hl : Localizes U a G) (hu : U ∈ unitary (Obs L))
    (hL : 2 ≤ L) (hev : Even L) {V : Frame (Space L)} {δ : ℝ}
    (hleak : ‖(1-dress U (code L)) * band V‖ ≤ δ) {R : Obs L} (hr : InBand V R)
    (i j : Site L) (p q : Axis) {n : ℕ} (hn : 2*n+2 < separation i j) :
    ‖connected R i j p q‖ ≤ 6 * (G 0 * Real.exp (-a * n)) + 28 * δ := by
  have hs := separation_le i j
  obtain ⟨S,hs₁,hs₂,hs₃⟩ := hl.truncate hu (local_spin i p) n
  obtain ⟨T,ht₁,ht₂,ht₃⟩ := hl.truncate hu (local_spin j q) n
  obtain ⟨z,hz⟩ := code_scalar hev hL (by omega) hs₁
  obtain ⟨w,hw⟩ := code_scalar hev hL (by omega) ht₁
  have he := code_product hL hs₁ ht₁ (by omega) hz hw
  rw [norm_σ, mul_one] at hs₂ hs₃ ht₂ ht₃
  exact transfer_connected (code_proj L) (code_ne hL hev) hu hr hleak
    (norm_σ i p).le (norm_σ j q).le hs₃ ht₃ hs₂ ht₂ hz hw he

end Localizing

/-! ## Converting exponential remainders into a uniform decay rate -/

section Rates
open Filter Topology

theorem exp_le_one (c : ℝ) (h : 0 < c) (n : ℕ) : Real.exp (-c*n) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem exp_mono_length {c : ℝ} (hc : 0 < c) {m n : ℕ} (h : m ≤ n) :
    Real.exp (-c*n) ≤ Real.exp (-c*m) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast h) (neg_nonpos.mpr hc.le))

theorem quarter_exp {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 8 ≤ n) :
    Real.exp (-a * (↑(n/4 : ℕ) : ℝ)) ≤ Real.exp (-(a/8)*n) := by
  have h : (n : ℝ) ≤ 8 * (↑(n/4 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 8 * (n/4) by omega)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

theorem polynomial_exp_zero (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => C * (n : ℝ)^2 * Real.exp (-a * n)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have hh := h.const_mul (C/a^2)
  rw [mul_zero] at hh
  apply hh.congr
  intro n
  simp only [Function.comp_apply, neg_mul]
  field_simp

theorem eventually_small (C : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 2 * (C * (n : ℝ)^2 * Real.exp (-a*n)) ≤
      t * Real.exp (-(a/8)*n)^2 := by
  have h := (polynomial_exp_zero (2*C) (show 0 < a-2*(a/8) by linarith)).eventually
    (ge_mem_nhds ht)
  filter_upwards [h] with n hn
  change 2*C*(n : ℝ)^2 * Real.exp (-(a-2*(a/8))*n) ≤ t at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  rw [mul_assoc (2*C*(n : ℝ)^2), sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
    show -(a-2*(a/8))*(n : ℝ) + (-(a/8)*n + -(a/8)*n) = -a*n by ring]
  exact le_of_eq (by ring)

theorem absorb {r c t k g d : ℝ} {L : ℕ} (hL : 2 ≤ L) (hc : 0 < c) (ht : 0 < t)
    (hk : t ≤ k) (hg : t ≤ g) (hd : t ≤ d) (hr : 2*r ≤ t * Real.exp (-c*L)^2) :
    2*r ≤ k*(L : ℝ)^2*Real.exp (-c*L) ∧ 2*r ≤ d ∧
      Real.sqrt (2*r/g) ≤ Real.exp (-c*L) := by
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have he := exp_le_one c hc L
  have he' := Real.exp_pos (-c*L)
  have hh := hr.trans (mul_le_mul_of_nonneg_left
    (show Real.exp (-c*L)^2 ≤ Real.exp (-c*L) by
      rw [sq]; exact mul_le_of_le_one_left he'.le he) ht.le)
  refine ⟨hh.trans (mul_le_mul_of_nonneg_right (hk.trans
    (le_mul_of_one_le_right (ht.le.trans hk) (one_le_pow₀ hl))) he'.le),
    (hh.trans (mul_le_of_le_one_right ht.le he)).trans hd, ?_⟩
  rw [Real.sqrt_le_iff, div_le_iff₀ (ht.trans_le hg), mul_comm _ g]
  exact ⟨he'.le, hr.trans (mul_le_mul_of_nonneg_right hg (sq_nonneg _))⟩

end Rates

section RatesOfDressing
variable {L : ℕ} [NeZero L] {U : Obs L} {a : ℝ} {G : ℕ → ℝ}

theorem Localizes.li_rate (ha : 0 < a) (hg : ∀ r, 0 < G r) (hl : Localizes U a G)
    (hu : U ∈ unitary (Obs L)) (hL : 8 ≤ L) (hev : Even L) {V : Frame (Space L)}
    (hleak : ‖(1-dress U (code L)) * band V‖ ≤ Real.exp (-(a/8)*L))
    (r : ℕ) (i : Site L) (O : Obs L) (ho : Local i r O) :
    ∃ z : ℂ, ‖band V * O * band V - z • band V‖ ≤
      (G r + 6) * ‖O‖ * Real.exp (-(a/8)*L) := by
  obtain ⟨z,hz⟩ := hl.compress hu (by omega) hev hleak ho (n := L/4) (by omega)
  refine ⟨z,hz.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left (quarter_exp ha hL) (hg r).le
  refine (mul_le_mul_of_nonneg_right (add_le_add ht le_rfl) (norm_nonneg O)).trans ?_
  exact le_of_eq (by ring)

theorem Localizes.corr_rate (ha : 0 < a) (hg : ∀ r, 0 < G r) (hl : Localizes U a G)
    (hu : U ∈ unitary (Obs L)) (hL : 2 ≤ L) (hev : Even L) {V : Frame (Space L)}
    (hleak : ‖(1-dress U (code L)) * band V‖ ≤ Real.exp (-(a/8)*L))
    (R : Obs L) (hr : InBand V R) (i j : Site L) (p q : Axis) :
    ‖Kitaev.connected R i j p q‖ ≤ (6 * G 0 + 28 + 2 * Real.exp a) *
      Real.exp (-(a/8)*separation i j) := by
  have he := Real.exp_pos (-(a/8)*separation i j)
  have hg' := hg 0
  by_cases hd : 8 ≤ separation i j
  · have ht := hl.connected hu hL hev hleak hr i j p q (n := separation i j / 4) (by omega)
    have h₁ := quarter_exp ha hd
    have h₂ := exp_mono_length (show 0 < a/8 by positivity) (separation_le i j)
    refine ht.trans ?_
    calc
      _ ≤ 6 * (G 0 * Real.exp (-(a/8)*separation i j)) +
          28 * Real.exp (-(a/8)*separation i j) := by gcongr
      _ = (6 * G 0 + 28) * Real.exp (-(a/8)*separation i j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le
  have hn : (separation i j : ℝ) ≤ 8 := by
    exact_mod_cast (show separation i j ≤ 8 by omega)
  refine (connected_bound hr.1 i j p q).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (show 0 ≤ 6 * G 0 + 28 by positivity)) he.le)
  rw [mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hn ha.le]))

end RatesOfDressing

/-! ## From a microscopic normal form to the estimates for every ordered basis -/

section NormalForm
open Filter
variable {K : Triple} {J : ℝ} {h : Triple} {a g : ℝ}

/-- Here the energy margin d, starting size and prefactors may depend on the
couplings. The decay exponent a is kept separate, so that uniformity in the
choice of K, J, h is preserved through the argument. -/
def Controlled (K : Triple) (J : ℝ) (h : Triple) (a g : ℝ) : Prop :=
  ∃ (d C : ℝ) (G : ℕ → ℝ) (N : ℕ), 0 < d ∧ (∀ r, 0 < G r) ∧
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → N ≤ L → Even L →
      ∃ (U A : Obs L) (e : ℝ), U ∈ unitary (Obs L) ∧ Localizes U a G ∧
        Isolated A (code L) e (g+d) ∧
        ‖dress (star U) (H K J h L) - A‖ ≤ C * (L : ℝ)^2 * Real.exp (-a*L)

theorem Controlled.stable (hc : Controlled K J h a g)
    (hk : 0 < K 2) (ha : 0 < a) (hg : 0 < g) :
    Stable K J h (a/8) 1 g := by
  obtain ⟨d,C,G,N,hd,hG,hc⟩ := hc
  let t := min (K 2) (min (g+d) d)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_small C ha ht)
  refine ⟨hg, max 8 (max N M), 6*G 0+28+2*Real.exp a, fun r => G r + 6,
    by have := hG 0; positivity, fun r => by have := hG r; positivity, ?_⟩
  intro L _ hL hlen hev
  obtain ⟨U,A,e,hu,hl,his,herr⟩ := hc L hL (by omega) hev
  have hh := H_hermitian L K J h
  have hdi := five_le_dim L hL
  have hs := his.dress_unitary hu
  rw [← norm_dress hu, dress_sub, dress_cancel hu] at herr
  have he := hs.gaps hdi hh herr
  obtain ⟨hw,hgd,hp⟩ := absorb hL (show 0 < a/8 by positivity) ht (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left (g+d) d))
    ((min_le_right _ _).trans (min_le_right (g+d) d)) (hM L (by omega))
  rw [← one_mul (K 2)] at hw
  refine ⟨he.1.trans hw, (le_sub_iff_add_le.mpr (add_le_add le_rfl hgd)).trans he.2,
    eigenbasis_exists hh, ?_⟩
  intro V hV
  have hp' := (hs.leakage hdi hh herr hV).trans hp
  exact ⟨hl.li_rate ha hG hu (by omega) hev hp', hl.corr_rate ha hG hu hL hev hp'⟩

end NormalForm

end NormalForm

end Kitaev
