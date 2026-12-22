module

public import Kitaev.LocalControl
public import Kitaev.Interactions

/-!
# From the enlarged space back to the physical spin levels

This module proves a no-crossing criterion for the fourth ordered eigenvalue on a reducing
summand, transfers local observable and correlation bounds back to the microscopic spins,
and constructs the tensor-product corner and matrix units for the auxiliary registers.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Sector

/-! ## Compression to a reducing summand

The image of an observable acts on the whole enlarged Hilbert space.
The image of a spectral projection is taken in the physical corner. -/

structure Sector (d D : Type) [Fintype d] [Fintype D] [DecidableEq d] [DecidableEq D] where
  act : Op d →⋆ₐ[ℂ] Op D
  inc : Op d →⋆ₙₐ[ℂ] Op D
  faithful : Function.Injective inc
  trace_inc : ∀ A, trace (inc A) = trace A
  left : ∀ A B, act A * inc B = inc (A*B)

namespace Sector
open scoped MatrixOrder
variable {d D : Type} [Fintype d] [Fintype D] [DecidableEq d] [DecidableEq D]
  {S : Sector d D} {A B P : Op d} {X Y Q : Op D} {a b g : ℝ}

theorem right (S : Sector d D) (A B : Op d) : S.inc A * S.act B = S.inc (A*B) := by
  simpa only [star_mul,← map_star,star_star] using congrArg star (S.left (star B) (star A))

theorem norm_inc (S : Sector d D) (A : Op d) : ‖S.inc A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map _ S.faithful _

theorem norm_act (S : Sector d D) (A : Op d) : ‖S.act A‖ = ‖A‖ := by
  apply NonUnitalStarAlgHom.norm_map
  intro X Y h
  have he := S.left X 1
  rw [h,S.left,mul_one,mul_one] at he
  exact S.faithful he.symm

theorem proj (S : Sector d D) (hp : IsStarProjection P) : IsStarProjection (S.inc P) :=
  hp.map S.inc

theorem rank_inc (S : Sector d D) (hp : IsStarProjection P) : (S.inc P).rank = P.rank := by
  have hh := S.trace_inc P
  rw [trace_projector (S.proj hp).isSelfAdjoint (S.proj hp).isIdempotentElem,
      trace_projector hp.isSelfAdjoint hp.isIdempotentElem] at hh
  exact_mod_cast hh

theorem dim (S : Sector d D) : Fintype.card d ≤ Fintype.card D := by
  have h := rank_le_card_width (S.inc 1)
  rwa [S.rank_inc (.one _),rank_one] at h

theorem inc_real (S : Sector d D) (a : ℝ) (A : Op d) :
    S.inc (a • A) = a • S.inc A := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

def Reduces (S : Sector d D) (A : Op d) (X : Op D) : Prop :=
  ∀ B, X * S.inc B = S.inc (A*B)

theorem Reduces.upper (h : S.Reduces A X) {V : Frame d} (hV : Diagonalizes A V)
    (ha : A.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card d) :
    S.inc (cut V k) * X * S.inc (cut V k) ≤ E A k • S.inc (cut V k) := by
  rw [mul_assoc,h _,← map_mul,← S.inc_real,← mul_assoc]
  exact (NonUnitalStarAlgHom.map_le_map_iff _ S.faithful).mpr (hV.upper ha hk)

theorem Reduces.level (h : S.Reduces A X)
    (ha : A.IsHermitian) (hx : X.IsHermitian) {k : ℕ} (hk : k+1 ≤ Fintype.card d) :
    E X (k+1) ≤ E A (k+1) := by
  obtain ⟨V,hv⟩ := eigenbasis_exists ha
  exact upper_by_subspace hx (S.proj (cut_proj V _))
    (by rw [S.rank_inc (cut_proj V _),cut_rank _ hk]; omega) (h.upper hv ha hk)

end Sector
namespace Sector
open scoped MatrixOrder
variable {d D : Type} [Fintype d] [Fintype D] [DecidableEq d] [DecidableEq D]
  {S : Sector d D} {A B P : Op d} {X Y Q : Op D} {a b g : ℝ}

theorem level_image (h : S.Reduces A X) {V : Frame d} (hv : Diagonalizes A V)
    (i : Fin (Fintype.card d)) :
    X * S.inc (pure (V i)) = E A (i.val+1) • S.inc (pure (V i)) := by
  rw [h _,pure,Matrix.mul_vecMulVec,hv.real_action,Matrix.smul_vecMulVec,S.inc_real]

theorem pure_ne (S : Sector d D) (V : Frame d) (i : Fin (Fintype.card d)) :
    S.inc (pure (V i)) ≠ 0 := by
  intro h
  have he := (pure_state (V i) (V.orthonormal.1 i)).2
  rw [← S.trace_inc,h,trace_zero] at he
  exact zero_ne_one he

theorem cut_comm {V : Frame D} (hv : Diagonalizes X V) (k : ℕ) : Commute X (cut V k) := by
  apply frame_ext V
  intro i
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hv.real_action,Matrix.mulVec_smul,
    cut_action]
  split
  · exact hv.real_action _
  simp

theorem below_cut {V : Frame D} (hv : Diagonalizes X V) (hx : X.IsHermitian)
    (h : X * Y = a • Y) (hb : a < E X 5) : band V * Y = Y := by
  let P := 1-cut V 4
  have hc : Commute X P := (Commute.one_right _).sub_right (cut_comm hv _)
  have hp : P * P = P := (cut_proj V 4).one_sub.isIdempotentElem
  have hz : P*Y = 0 := by
    by_contra hn
    apply hb.not_ge
    apply Flow.eigen_order hn (hv.lower hx 4)
    · change E X 5 • P * (P*Y) = _
      rw [Matrix.smul_mul,← mul_assoc,hp]
    change P * X * P * (P*Y) = _
    rw [mul_assoc,← mul_assoc P P,hp,mul_assoc,← mul_assoc X,hc.eq,mul_assoc P X,h,
      Matrix.mul_smul,Matrix.mul_smul,← mul_assoc,hp]
  exact (sub_eq_zero.mp ((show Y - band V * Y = P * Y by
    rw [show P = 1-band V from rfl,sub_mul,one_mul]).trans hz)).symm

theorem level_alternative (h : S.Reduces A X) (ha : A.IsHermitian) (hx : X.IsHermitian)
    (hd : 5 ≤ Fintype.card d) (hb : E A 4 < E X 5) : E A 4 ≤ E X 4 := by
  obtain ⟨V,hv⟩ := eigenbasis_exists ha
  obtain ⟨W,hw⟩ := eigenbasis_exists hx
  let i : Fin (Fintype.card d) := ⟨3,by omega⟩
  have e : X * S.inc (pure (V i)) = E A 4 • S.inc (pure (V i)) := level_image h hv i
  have he : cut W 4 * S.inc (pure (V i)) = _ := below_cut hw hx e hb
  have hD := hd.trans S.dim
  apply Flow.eigen_order (S.pure_ne V i) (hw.upper hx (k := 4) (by omega))
  · rw [mul_assoc,he,mul_assoc,e,Matrix.mul_smul,he]
  rw [Matrix.smul_mul,he]

theorem band_inclusion (h : S.Reduces A X) (ha : A.IsHermitian) (hx : X.IsHermitian)
    (hd : 5 ≤ Fintype.card d) (hb : E A 4 < E X 5)
    {V : Frame d} {W : Frame D} (hv : Diagonalizes A V) (hw : Diagonalizes X W) :
    band W * S.inc (band V) = S.inc (band V) := by
  unfold band
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  next hi =>
    exact below_cut hw hx (level_image h hv i)
      ((E_mono ha (Nat.succ_pos _) (l := 4) hi (by omega)).trans_lt hb)
  simp

end Sector
namespace Sector
open scoped MatrixOrder
variable {d D : Type} [Fintype d] [Fintype D] [DecidableEq d] [DecidableEq D]
  {S : Sector d D} {A B P : Op d} {X Y Q : Op D} {a b g : ℝ}

theorem cont_level {H : ℝ → Op d} (hc : ContinuousOn H (Set.Icc 0 1))
    (hh : ∀ s ∈ Set.Icc (0:ℝ) 1, (H s).IsHermitian)
    (hd : 5 ≤ Fintype.card d) :
    ContinuousOn (fun s => E (H s) 4) (Set.Icc (0:ℝ) 1) := by
  rw [Metric.continuousOn_iff] at hc ⊢
  intro b hb ε he
  obtain ⟨δ,hp,h⟩ := hc b hb ε he
  refine ⟨δ,hp,fun a ha hu => ?_⟩
  rw [Real.dist_eq]
  exact (spectral_weyl (hh a ha) (hh b hb) (k := 3) (by omega)).trans_lt
    (by rw [← dist_eq_norm]; exact h a ha hu)

theorem no_crossing {H : ℝ → Op d} {G : ℝ → Op D}
    (hd : 5 ≤ Fintype.card d) (hh : ContinuousOn H (Set.Icc 0 1))
    (hg : ContinuousOn G (Set.Icc 0 1))
    (hp : ∀ s ∈ Set.Icc (0:ℝ) 1, (H s).IsHermitian)
    (hq : ∀ s ∈ Set.Icc (0:ℝ) 1, (G s).IsHermitian)
    (hr : ∀ s ∈ Set.Icc (0:ℝ) 1, S.Reduces (H s) (G s))
    (hgap : ∀ s ∈ Set.Icc (0:ℝ) 1, g ≤ E (G s) 5 - E (G s) 4)
    (h₀ : E (H 0) 4 < E (G 0) 5) (hg' : 0 < g) :
    E (H 1) 4 < E (G 1) 5 := by
  have ha : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hb : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have he := level_alternative (hr _ ha) (hp _ ha) (hq _ ha) hd h₀
  by_contra! hn
  have hc := (cont_level hh hp hd).sub (cont_level hg hq (hd.trans S.dim))
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc zero_le_one hc
    (show g/2 ∈ Set.Icc (E (H 0) 4-E (G 0) 4) (E (H 1) 4-E (G 1) 4) from
      ⟨by linarith,by linarith [hgap 1 hb]⟩)
  change E (H s) 4-E (G s) 4 = g/2 at hs'
  have hm := level_alternative (hr _ hs) (hp _ hs) (hq _ hs) hd
    (by linarith [hgap s hs])
  linarith

theorem band_leak {V : Frame d} {W : Frame D} (S : Sector d D)
    (hb : band W * S.inc (band V) = S.inc (band V)) (h : ‖(1-Q)*band W‖ ≤ a) :
    ‖(1-Q)*S.inc (band V)‖ ≤ a := by
  exact (by rw [← hb,← mul_assoc]
            exact (proj_mul_right (S.proj (band_proj V)) _).trans h)

end Sector

end Sector

section BandTransport

namespace Sector
open scoped MatrixOrder
variable {d D : Type} [Fintype d] [Fintype D] [DecidableEq d] [DecidableEq D]
  {S : Sector d D} {A B P : Op d} {X Y Q : Op D} {a b g : ℝ}

theorem state (S : Sector d D) (h : State A) : State (S.inc A) := by
  have hp := (NonUnitalStarAlgHom.map_le_map_iff _ S.faithful).mpr h.1.nonneg
  rw [map_zero] at hp
  exact ⟨hp.posSemidef,(S.trace_inc A).trans h.2⟩

theorem mean_act (S : Sector d D) (A B : Op d) : mean (S.inc A) (S.act B) = mean A B := by
  rw [mean,mean,S.right,S.trace_inc]

variable {V : Frame d} {W : Frame D}

theorem in_band (hb : band W * S.inc (band V) = S.inc (band V)) (h : InBand V A) :
    InBand W (S.inc A) := by
  refine ⟨S.state h.1,?_⟩
  have he : S.inc (band V) * S.inc A = S.inc A := by rw [← map_mul,h.2]
  simpa only [mul_assoc,he] using congrArg (· * S.inc A) hb

theorem compression (hb : band W * S.inc (band V) = S.inc (band V)) (A : Op d) (z : ℂ) :
    ‖band V*A*band V - z • band V‖ ≤ ‖band W*S.act A*band W - z • band W‖ := by
  have hp := S.proj (band_proj V)
  have he := congrArg star hb
  rw [star_mul,hp.isSelfAdjoint.star_eq,(band_proj W).isSelfAdjoint.star_eq] at he
  have ht := proj_compress hp (band W*S.act A*band W - z • band W)
  rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc,he,mul_assoc _ (band W),hb,
    Matrix.mul_smul,he,Matrix.smul_mul,hp.isIdempotentElem.eq,S.right,← map_mul,
    ← map_smul,← map_sub,S.norm_inc] at ht
  exact ht

end Sector
namespace Sector
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {S : Sector (Space L) D} {P U : Op D} {a δ : ℝ} {G : ℕ → ℝ}
  {W : Frame D} {V : Frame (Space L)}
  {ball : Site L → ℕ → Op D → Prop}

structure Balls (P : Op D) (ball : Site L → ℕ → Op D → Prop) : Prop where
  zero : ∀ i n, ball i n 0
  scalar : ∀ {i n X}, 2*n+3 ≤ L → ball i n X → ∃ z : ℂ, P*X*P = z • P
  pair : ∀ {i j n X Y z w}, 2*n+2 < separation i j → ball i n X → ball j n Y →
    P*X*P = (z:ℂ) • P → P*Y*P = (w:ℂ) • P → P*(X*Y)*P = (z*w) • P

def LocalAction (S : Sector (Space L) D) (U : Op D) (a : ℝ) (G : ℕ → ℝ)
    (ball : Site L → ℕ → Op D → Prop) :=
  ∀ (r : ℕ) (i : Site L) (O : Obs L), Local i r O → ∀ n : ℕ,
    ∃ T, ball i n T ∧ ‖dress (star U) (S.act O) - T‖ ≤ G r * ‖O‖ * Real.exp (-a * n)

theorem LocalAction.truncate (hl : LocalAction S U a G ball) (hu : U ∈ unitary (Op D))
    (hb : Balls P ball) {r : ℕ} {i : Site L} {O : Obs L} (ho : Local i r O) (n : ℕ) :
    ∃ T, ball i n T ∧ ‖dress (star U) (S.act O) - T‖ ≤ G r * ‖O‖ * Real.exp (-a * n) ∧
      ‖T‖ ≤ 2 * ‖O‖ := by
  by_cases he : ‖O‖ ≤ G r * ‖O‖ * Real.exp (-a * n)
  · exact ⟨0,hb.zero _ _, by rwa [sub_zero,norm_dress (star_unit hu),S.norm_act],
      by rw [norm_zero]; positivity⟩
  obtain ⟨T,ht,hh⟩ := hl r i O ho n
  refine ⟨T,ht,hh,?_⟩
  have hn := norm_sub_norm_le T (dress (star U) (S.act O))
  rw [norm_sub_rev, norm_dress (star_unit hu),S.norm_act] at hn
  linarith only [hn,hh,not_le.mp he]

variable [Nonempty D]

structure NearBand (S : Sector (Space L) D) (P U : Op D) (a : ℝ) (G : ℕ → ℝ)
    (ball : Site L → ℕ → Op D → Prop) (V : Frame (Space L)) (W : Frame D) (δ : ℝ) : Prop where
  balls : Balls P ball
  localize : LocalAction S U a G ball
  proj : IsStarProjection P
  nonzero : P ≠ 0
  unit : U ∈ unitary (Op D)
  lift_band : band W * S.inc (band V) = S.inc (band V)
  leak : ‖(1-dress U P) * band W‖ ≤ δ

theorem NearBand.compress (h : NearBand S P U a G ball V W δ)
    {r : ℕ} {i : Site L} {O : Obs L} (ho : Local i r O) {n : ℕ} (hn : 2*n+3 ≤ L) :
    ∃ z : ℂ, ‖band V * O * band V - z • band V‖ ≤
      (G r * Real.exp (-a * n) + 6 * δ) * ‖O‖ := by
  obtain ⟨T,ht,hh,hT⟩ := h.localize.truncate h.unit h.balls ho n
  obtain ⟨z,hz⟩ := h.balls.scalar hn ht
  have hZ := (scalar_norm h.proj h.nonzero hz).trans hT
  have hp := unitary_projector h.unit h.proj
  refine ⟨z,(compression h.lift_band O z).trans ((transfer_scalar hp (band_proj _) h.leak
    (dress_scalar h.proj h.unit hh hz)).trans ?_)⟩
  have hd : 0 ≤ δ := (norm_nonneg _).trans h.leak
  rw [S.norm_act]
  calc
    _ ≤ G r * ‖O‖ * Real.exp (-a * n) + 2 * δ * (‖O‖ + 2 * ‖O‖) := by gcongr
    _ = _ := by ring

theorem NearBand.connected (h : NearBand S P U a G ball V W δ)
    {R : Obs L} (hr : InBand V R)
    (i j : Site L) (p q : Axis) {n : ℕ} (hn : 2*n+2 < separation i j) :
    ‖connected R i j p q‖ ≤ 6 * (G 0 * Real.exp (-a * n)) + 28 * δ := by
  have hs := separation_le i j
  obtain ⟨X,hx,hx',hx''⟩ := h.localize.truncate h.unit h.balls (local_spin i p) n
  obtain ⟨Y,hy,hy',hy''⟩ := h.localize.truncate h.unit h.balls (local_spin j q) n
  obtain ⟨z,hz⟩ := h.balls.scalar (by omega) hx
  obtain ⟨w,hw⟩ := h.balls.scalar (by omega) hy
  have he := h.balls.pair hn hx hy hz hw
  rw [norm_σ, mul_one] at hx' hx'' hy' hy''
  have ht := transfer_connected h.proj h.nonzero h.unit (in_band h.lift_band hr) h.leak
    (by rw [S.norm_act,norm_σ]) (by rw [S.norm_act,norm_σ]) hx'' hy'' hx' hy' hz hw he
  rwa [← map_mul,S.mean_act,S.mean_act,S.mean_act] at ht

end Sector
namespace Sector
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {S : Sector (Space L) D} {P U : Op D} {a δ : ℝ} {G : ℕ → ℝ}
  {W : Frame D} {V : Frame (Space L)}
  {ball : Site L → ℕ → Op D → Prop}

theorem NearBand.li_rate (h : NearBand S P U a G ball V W (Real.exp (-(a/8)*L)))
    (ha : 0 < a) (hg : ∀ r, 0 < G r) (hL : 8 ≤ L)
    (r : ℕ) (i : Site L) (O : Obs L) (ho : Local i r O) :
    ∃ z : ℂ, ‖band V * O * band V - z • band V‖ ≤
      (G r + 6) * ‖O‖ * Real.exp (-(a/8)*L) := by
  obtain ⟨z,hz⟩ := h.compress ho (n := L/4) (by omega)
  refine ⟨z,hz.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left (quarter_exp ha hL) (hg r).le
  refine (mul_le_mul_of_nonneg_right (add_le_add ht le_rfl) (norm_nonneg O)).trans ?_
  exact le_of_eq (by ring)

theorem NearBand.corr_rate (h : NearBand S P U a G ball V W (Real.exp (-(a/8)*L)))
    (ha : 0 < a) (hg : ∀ r, 0 < G r)
    (R : Obs L) (hr : InBand V R) (i j : Site L) (p q : Axis) :
    ‖Kitaev.connected R i j p q‖ ≤ (6 * G 0 + 28 + 2 * Real.exp a) *
      Real.exp (-(a/8)*separation i j) := by
  have he := Real.exp_pos (-(a/8)*separation i j)
  have hg' := hg 0
  by_cases hd : 8 ≤ separation i j
  · have ht := h.connected hr i j p q (n := separation i j / 4) (by omega)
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

end Sector

end BandTransport

section Extension

/-! ## Returning to the ordered levels of the microscopic Hamiltonian -/

namespace Sector
open Filter
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {S : Sector (Space L) D} {P : Op D} {a g r : ℝ} {C : ℕ → ℝ}
  {K : Triple} {J : ℝ} {h : Triple} {X : ℝ → Op D}
  {ball : Site L → ℕ → Op D → Prop}

def path (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] (s : ℝ) :=
  H K (s*J) (s • h) L

theorem path_cont (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] :
    Continuous (path K J h L) := by
  unfold path H
  simp only [Pi.smul_apply,smul_eq_mul]
  fun_prop

@[simp] theorem path_zero : path K J h L 0 = H K 0 0 L := by simp [path]
@[simp] theorem path_one : path K J h L 1 = H K J h L := by simp [path]

structure Extension (S : Sector (Space L) D) (K : Triple) (J : ℝ) (h : Triple)
    (X : ℝ → Op D) (P : Op D) (ball : Site L → ℕ → Op D → Prop)
    (a g r : ℝ) (C : ℕ → ℝ) : Prop where
  cont : Continuous X
  herm : ∀ s, (X s).IsHermitian
  reduce : ∀ s, S.Reduces (path K J h L s) (X s)
  start : ∃ Y e, Isolated Y P e g ∧ ‖X 0-Y‖ ≤ r ∧ E (H K 0 0 L) 4 ≤ e+r
  balls : Balls P ball
  normal : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ U Y e, U ∈ unitary (Op D) ∧
    LocalAction S U a C ball ∧ Isolated Y P e g ∧ ‖dress (star U) (X s) - Y‖ ≤ r

theorem Extension.absolute (w : Extension S K J h X P ball a g r C)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ U Y e, U ∈ unitary (Op D) ∧ LocalAction S U a C ball ∧ Isolated Y P e g ∧
      Isolated (dress U Y) (dress U P) e g ∧ ‖X s - dress U Y‖ ≤ r := by
  obtain ⟨U,Y,e,hu,hl,he,hr⟩ := w.normal s hs
  rw [← norm_dress hu,dress_sub,dress_cancel hu] at hr
  exact ⟨U,Y,e,hu,hl,he,he.dress_unitary hu,hr⟩

theorem Extension.conclusion (w : Extension S K J h X P ball a g r C)
    (hd : 5 ≤ Fintype.card (Space L)) (hs : 2*r < g) :
    let A := H K J h L
    E A 4 - E A 1 ≤ 2*r ∧ g-2*r ≤ E A 5 - E A 4 ∧
      ∀ V, Diagonalizes A V → ∃ U W, NearBand S P U a C ball V W (Real.sqrt (2*r/g)) := by
  have hD := hd.trans S.dim
  have he (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) : g-2*r ≤ E (X s) 5 - E (X s) 4 := by
    obtain ⟨_,_,_,_,_,_,hi,herr⟩ := w.absolute s ht
    exact (hi.gaps hD (w.herm _) herr).2
  obtain ⟨_,e,h₀,hr,he₀⟩ := w.start
  have ht : E (path K J h L 0) 4 < E (X 0) 5 := by
    rw [path_zero]
    linarith [(h₀.perturbed hD (w.herm _) hr).2.2]
  have ht' := no_crossing hd (path_cont K J h L).continuousOn w.cont.continuousOn
    (fun _ _ => H_hermitian _ _ _ _) (fun s _ => w.herm s) (fun s _ => w.reduce s)
    he ht (sub_pos.mpr hs)
  rw [path_one] at ht'
  have hr' := w.reduce 1
  rw [path_one] at hr'
  have hh := H_hermitian L K J h
  have hx := w.herm 1
  have h₁ := hr'.level hh hx (k := 0) (by omega)
  have h₄ := level_alternative hr' hh hx hd ht'
  have h₅ := hr'.level hh hx (k := 4) hd
  obtain ⟨U,Y,e',hu,hc,hy,hi,herr⟩ := w.absolute 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨h₁',h₅'⟩ := hi.gaps hD hx herr
  refine ⟨(sub_le_sub h₄ h₁).trans h₁',h₅'.trans (sub_le_sub h₅ h₄),?_⟩
  intro V hv
  obtain ⟨W,hw⟩ := eigenbasis_exists hx
  have hn : P ≠ 0 := by
    intro h
    have hr := hy.rank
    rw [h,rank_zero] at hr
    contradiction
  exact ⟨U,W,w.balls,hc,hy.proj,hn,hu,band_inclusion hr' hh hx hd ht' hv hw,
    hi.leakage hD hx herr hw⟩

end Sector
namespace Sector
open Filter
variable {K : Triple} {J : ℝ} {h : Triple} {a g : ℝ}

/-- Both the local prefactors and the dimension of the ancillary space are
kept out of the decay rate. Only fixed couplings are sent to infinite size. -/
def Uniform (K : Triple) (J : ℝ) (h : Triple) (a g : ℝ) :=
  ∃ (d C : ℝ) (G : ℕ → ℝ) (N : ℕ), 0 < d ∧ (∀ r, 0 < G r) ∧
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → N ≤ L → Even L →
      ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
        (S : Sector (Space L) D) (X : ℝ → Op D) (P : Op D) (ball : Site L → ℕ → Op D → Prop),
        Extension S K J h X P ball a (g+d) (C * (L:ℝ)^2 * Real.exp (-a*L)) G

theorem Uniform.stable (hc : Uniform K J h a g)
    (hk : 0 < K 2) (ha : 0 < a) (hg : 0 < g) :
    Stable K J h (a/8) 1 g := by
  obtain ⟨d,C,G,N,hd,hG,hc⟩ := hc
  let t := min (K 2) (min (g+d) d)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_small C ha ht)
  refine ⟨hg, max 8 (max N M), 6*G 0+28+2*Real.exp a, fun r => G r + 6,
    by have := hG 0; positivity, fun r => by have := hG r; positivity, ?_⟩
  intro L _ hL hlen hev
  obtain ⟨D,f,e,n,S,X,P,ball,w⟩ := hc L hL (by omega) hev
  have hdi := five_le_dim L hL
  obtain ⟨hw,hgd,hp⟩ := absorb hL (show 0 < a/8 by positivity) ht (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left (g+d) d))
    ((min_le_right _ _).trans (min_le_right (g+d) d)) (hM L (by omega))
  obtain ⟨h₁,h₂,h₃⟩ := w.conclusion hdi (by linarith)
  rw [← one_mul (K 2)] at hw
  refine ⟨h₁.trans hw, (le_sub_iff_add_le.mpr (add_le_add le_rfl hgd)).trans h₂,
    eigenbasis_exists (H_hermitian L _ _ _),?_⟩
  intro V hV
  obtain ⟨U,W,hU⟩ := h₃ V hV
  have h' : NearBand S P U a G ball V W (Real.exp (-(a/8)*L)) :=
    { hU with leak := hU.leak.trans hp }
  exact ⟨h'.li_rate ha hG (by omega),h'.corr_rate ha hG⟩

end Sector

end Extension

section Tensor

/-! ## A tensor factor and its distinguished empty state -/

namespace Tensor
open scoped Kronecker
variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

def up (e : Type) [Fintype e] [DecidableEq e] : Op d →⋆ₐ[ℂ] Op (d × e) where
  toFun A := A ⊗ₖ (1 : Op e)
  map_one' := one_kronecker_one
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul,one_mul]
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_kronecker,one_kronecker_one]
  map_star' A := by rw [star_eq_conjTranspose,star_eq_conjTranspose,
    conjTranspose_kronecker,conjTranspose_one]

def down (d : Type) [Fintype d] [DecidableEq d] : Op e →⋆ₐ[ℂ] Op (d × e) where
  toFun B := (1 : Op d) ⊗ₖ B
  map_one' := one_kronecker_one
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ A B
  map_mul' A B := by rw [← mul_kronecker_mul,one_mul]
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    kronecker_smul,one_kronecker_one]
  map_star' B := by rw [star_eq_conjTranspose,star_eq_conjTranspose,
    conjTranspose_kronecker,conjTranspose_one]

theorem up_apply (A : Op d) : up e A = A ⊗ₖ (1 : Op e) := rfl
theorem down_apply (B : Op e) : down d B = (1 : Op d) ⊗ₖ B := rfl

theorem up_down (A : Op d) (B : Op e) : up e A * down d B = A ⊗ₖ B := by
  rw [up_apply,down_apply,← mul_kronecker_mul,mul_one,one_mul]

theorem commute (A : Op d) (B : Op e) : Commute (up e A) (down d B) := by
  rw [Commute,SemiconjBy,up_down,up_apply,down_apply,
    ← mul_kronecker_mul,one_mul,mul_one]

def pin (s : e) : Op e := Matrix.single s s 1

theorem pin_proj (s : e) : IsStarProjection (pin s) := by
  refine ⟨show pin s * pin s = _ from ?_,show star (pin s) = _ from ?_⟩
  · rw [pin,single_mul_single_same,one_mul]
  rw [pin,star_eq_conjTranspose,conjTranspose_single,star_one]

theorem pin_trace (s : e) : trace (pin s) = 1 := by
  simp [pin,trace]

def corner (s : e) : Op d →⋆ₙₐ[ℂ] Op (d × e) where
  toFun A := A ⊗ₖ pin s
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul,(pin_proj s).isIdempotentElem.eq]
  map_smul' z A := smul_kronecker _ _ _
  map_star' A := by rw [star_eq_conjTranspose,star_eq_conjTranspose,
    conjTranspose_kronecker,show (pin s)ᴴ = pin s from (pin_proj s).isSelfAdjoint]

omit [DecidableEq d] in
theorem corner_apply (s : e) (A : Op d) : corner s A = A ⊗ₖ pin s := rfl

theorem up_pin (s : e) (A : Op d) : up e A * down d (pin s) = corner s A :=
  up_down _ _

theorem up_corner (s : e) (A B : Op d) : up e A * corner s B = corner s (A*B) := by
  rw [← up_pin,← mul_assoc,← map_mul,up_pin]

omit [DecidableEq d] in
theorem corner_trace (s : e) (A : Op d) : trace (corner s A) = trace A := by
  rw [corner_apply,trace_kronecker,pin_trace,mul_one]

omit [DecidableEq d] in
theorem corner_inj (s : e) : Function.Injective (corner s (d := d)) := by
  intro A B h
  ext i j
  simpa [corner_apply,kronecker_apply,pin] using congrArg (fun X : Op (d × e) => X (i,s) (j,s)) h

def fixedSector (s : e) : Sector d (d × e) :=
  ⟨up e,corner s,corner_inj s,corner_trace s,up_corner s⟩

end Tensor
namespace Sector
variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
  {U : Op d} {W : Op e}

def rotation (hu : U ∈ unitary (Op d)) : Op d →⋆ₐ[ℂ] Op d where
  toFun := dress U
  map_zero' := by simp [dress]
  map_one' := dress_one hu
  map_add' := dress_add U
  map_mul' := dress_mul hu
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one,dress_smul,dress_one hu]
  map_star' A := by rw [dress,dress,star_mul,star_mul,star_star,mul_assoc]

theorem trace_dress (hu : U ∈ unitary (Op d)) (A : Op d) : trace (dress U A) = trace A := by
  rw [dress,trace_mul_cycle,hu.1,one_mul]

theorem rotation_inj (hu : U ∈ unitary (Op d)) : Function.Injective (rotation hu) :=
  Function.LeftInverse.injective (show Function.LeftInverse (dress (star U)) (rotation hu) from
    dress_cancel' hu)

def transform (S : Sector d e) (hu : U ∈ unitary (Op d)) (hw : W ∈ unitary (Op e)) :
    Sector d e where
  act := (rotation hw).comp (S.act.comp (rotation hu))
  inc := (rotation hw).toNonUnitalStarAlgHom.comp
    (S.inc.comp (rotation hu).toNonUnitalStarAlgHom)
  faithful := (rotation_inj hw).comp (S.faithful.comp (rotation_inj hu))
  trace_inc A := (trace_dress hw _).trans ((S.trace_inc _).trans (trace_dress hu _))
  left A B := by
    change dress W (S.act (dress U A)) * dress W (S.inc (dress U B)) =
      dress W (S.inc (dress U (A*B)))
    rw [← dress_mul hw,S.left,dress_mul hu]

theorem transform_act (S : Sector d e) (hu : U ∈ unitary (Op d)) (hw : W ∈ unitary (Op e))
    (A : Op d) : (S.transform hu hw).act A = dress W (S.act (dress U A)) := rfl

theorem transform_inc (S : Sector d e) (hu : U ∈ unitary (Op d)) (hw : W ∈ unitary (Op e))
    (A : Op d) : (S.transform hu hw).inc A = dress W (S.inc (dress U A)) := rfl

theorem transform_reduce (S : Sector d e) (hu : U ∈ unitary (Op d)) (hw : W ∈ unitary (Op e))
    {A : Op d} {X : Op e} (h : X * W * S.inc 1 = W * S.inc (dress U A)) :
    (S.transform hu hw).Reduces A X := by
  intro B
  have e (Z : Op e) : dress W Z = W * Z * star W := rfl
  rw [transform_inc,transform_inc,e,e,dress_mul hu,map_mul,← mul_assoc W,
    ← h,mul_assoc (X*W) (S.inc 1),← map_mul,one_mul,mul_assoc X,mul_assoc X]

end Sector
namespace Tensor
open scoped Kronecker
variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

def entry (s t : e) (A : Op (d × e)) : Op d := Matrix.of fun i j => A (i,s) (j,t)

omit [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e] in
theorem ext {A B : Op (d × e)} (h : ∀ s t, entry s t A = entry s t B) : A = B := by
  ext ⟨i,s⟩ ⟨j,t⟩
  exact congrArg (fun X : Op d => X i j) (h s t)

omit [DecidableEq d] [DecidableEq e] in
theorem entry_mul (s t : e) (A B : Op (d × e)) :
    entry s t (A*B) = ∑ u, entry s u A * entry u t B := by
  ext i j
  simp only [entry,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e] in
theorem entry_kron (s t : e) (A : Op d) (B : Op e) :
    entry s t (A ⊗ₖ B) = B s t • A := by
  ext i j
  exact mul_comm _ _

theorem entry_up_left (s t : e) (A : Op d) (X : Op (d × e)) :
    entry s t (up e A * X) = A * entry s t X := by
  simp [entry_mul,up_apply,entry_kron,Matrix.one_apply,ite_smul,ite_mul]

theorem entry_up_right (s t : e) (A : Op d) (X : Op (d × e)) :
    entry s t (X * up e A) = entry s t X * A := by
  simp [entry_mul,up_apply,entry_kron,Matrix.one_apply,ite_smul,mul_ite]

theorem entry_down_left (s t : e) (A : Op e) (X : Op (d × e)) :
    entry s t (down d A * X) = ∑ u, A s u • entry u t X := by
  simp only [entry_mul,down_apply,entry_kron,Matrix.smul_mul,one_mul]

theorem entry_down_right (s t : e) (A : Op e) (X : Op (d × e)) :
    entry s t (X * down d A) = ∑ u, A u t • entry s u X := by
  simp only [entry_mul,down_apply,entry_kron,Matrix.mul_smul,mul_one]

omit [DecidableEq d] in
theorem corner_pair (s t : e) (A B : Op d) (X : Op (d × e)) :
    corner s A * X * corner t B = (A*entry s t X*B) ⊗ₖ Matrix.single s t 1 := by
  apply ext
  intro i j
  by_cases hi : s = i <;> by_cases hj : t = j <;>
    simp [entry_mul,corner_apply,entry_kron,pin,single_apply,ite_smul,mul_ite,ite_mul,hi,hj]

omit [DecidableEq d] in
theorem corner_sandwich (s : e) (A B : Op d) (X : Op (d × e)) :
    corner s A * X * corner s B = corner s (A*entry s s X*B) :=
  corner_pair _ _ _ _ _

end Tensor

end Tensor

section Registers

/-! ## Matrix units of a finite-state variable in each cell -/

namespace Registers
open Function
variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]
  {i j : I} {a b c : α} {s t : I → α}

def changeAt (i : I) (a b : α) : Op (I → α) :=
  Matrix.of fun s t => if t i = b ∧ s = update t i a then 1 else 0

omit [Fintype α] in
theorem change_apply (i : I) (a b : α) (s t : I → α) :
    changeAt i a b s t = if t i = b ∧ s = update t i a then 1 else 0 := rfl

omit [Fintype I] [Fintype α] [DecidableEq α] in
theorem update_iff : t i = b ∧ s = update t i a ↔ s i = a ∧ t = update s i b := by
  constructor
  · rintro ⟨rfl,rfl⟩
    simp
  rintro ⟨rfl,rfl⟩
  simp

omit [Fintype α] in
theorem change_star (i : I) (a b : α) : star (changeAt i a b) = changeAt i b a := by
  ext s t
  simp only [Matrix.star_apply,change_apply,update_iff (s := t)]
  split <;> simp

theorem change_right (M : Op (I → α)) (i : I) (a b : α) (s t : I → α) :
    (M * changeAt i a b) s t = if t i = b then M s (update t i a) else 0 := by
  by_cases he : t i = b
  · simp [Matrix.mul_apply,change_apply,he,mul_ite]
  simp [Matrix.mul_apply,change_apply,he]

theorem change_left (M : Op (I → α)) (i : I) (a b : α) (s t : I → α) :
    (changeAt i a b * M) s t = if s i = a then M (update s i b) t else 0 := by
  have h := change_right (star M) i b a t s
  have he := congrArg star h
  rw [← Matrix.star_apply,star_mul,star_star,change_star] at he
  split <;> simp_all [Matrix.star_apply]

theorem change_mul (i : I) (a b c d : α) :
    changeAt i a b * changeAt i c d = if b = c then changeAt i a d else 0 := by
  ext s t
  rw [change_right,change_apply,update_self,update_idem]
  by_cases e : b = c <;> by_cases k : t i = d <;> simp [change_apply,e,k,Ne.symm]

theorem change_comm (h : i ≠ j) (a b c d : α) :
    Commute (changeAt i a b) (changeAt j c d) := by
  change _ * _ = _ * _
  ext s t
  rw [change_right,change_right,change_apply,change_apply,update_of_ne h,update_of_ne h.symm,
    update_comm h.symm]
  split <;> split <;> simp_all

omit [Fintype α] in
theorem change_diag (i : I) (a : α) (s t : I → α) :
    changeAt i a a s t = if t i = a then (1 : Op (I → α)) s t else 0 := by
  by_cases he : t i = a
  · subst a; simp [change_apply,Matrix.one_apply]
  simp [change_apply,he]

theorem change_sum (i : I) : (∑ a : α, changeAt i a a) = 1 := by
  ext s t
  rw [Matrix.sum_apply]
  simp [change_diag]

end Registers
namespace Registers
open Tensor
variable {I α d : Type} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]
  [Fintype d] [DecidableEq d] {i j : I} {a b c : α} {s t : I → α}

def slot (d : Type) [Fintype d] [DecidableEq d] (i : I) (a b : α) :=
  down d (changeAt i a b)

theorem slot_mul (i : I) (a b c e : α) :
    slot d i a b * slot d i c e = if b = c then slot d i a e else 0 := by
  rw [slot,slot,← map_mul,change_mul]
  split <;> simp [slot]

theorem slot_star (i : I) (a b : α) : star (slot d i a b) = slot d i b a := by
  rw [slot,← map_star,change_star]; rfl

theorem slot_comm (h : i ≠ j) (a b c e : α) :
    Commute (slot d i a b) (slot d j c e) := (change_comm h a b c e).map _

theorem slot_proj (i : I) (a : α) : IsStarProjection (slot d i a a) :=
  ⟨by change _ * _ = _; rw [slot_mul,ite_eq_left rfl],slot_star _ _ _⟩

theorem slot_sum (i : I) : (∑ a : α, slot d i a a) = 1 := by
  simp only [slot,← map_sum,change_sum,map_one]

theorem up_slot (A : Op d) (i : I) (a b : α) : Commute (up _ A) (slot d i a b) :=
  Tensor.commute _ _

theorem slot_entry_left (i : I) (a b : α) (s t : I → α) (X : Op (d × (I → α))) :
    entry s t (slot d i a b * X) = if s i = a then entry (Function.update s i b) t X else 0 := by
  rw [slot,entry_down_left]
  by_cases h : s i = a
  · simp only [change_apply,update_iff (s := s),h,true_and,ite_smul,one_smul,zero_smul,
      Fintype.sum_ite_eq',ite_true]
  simp only [change_apply,update_iff (s := s),h,false_and,ite_false,zero_smul,
    Finset.sum_const_zero]

theorem slot_entry_right (i : I) (a b : α) (s t : I → α) (X : Op (d × (I → α))) :
    entry s t (X * slot d i a b) = if t i = b then entry s (Function.update t i a) X else 0 := by
  rw [slot,entry_down_right]
  by_cases h : t i = b <;> simp [change_apply,h,ite_smul]

end Registers
namespace Registers
open Tensor
variable {I α d : Type} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]
  [Fintype d] [DecidableEq d] {i j : I} {a b c : α} {s t : I → α}

open Function
variable {S T : Finset I} {X Y : Op (d × (I → α))}

def Silent (S : Finset I) (X : Op (d × (I → α))) :=
  ∀ i ∈ S, ∀ a b, Commute X (slot d i a b)

theorem Silent.mono (h : Silent S X) (k : T ⊆ S) : Silent T X := fun i hi => h i (k hi)

theorem Silent.eq (h : Silent S X) (hi : i ∈ S) (he : entry s t X ≠ 0) : s i = t i := by
  have hh := congrArg (entry s t) (h i hi (t i) (t i)).eq
  rw [slot_entry_right,slot_entry_left,update_eq_self,ite_eq_left rfl] at hh
  exact by_contra fun hz => he (by rwa [ite_eq_right hz] at hh)

theorem Silent.update (h : Silent S X) (hi : i ∈ S) (he : s i = t i) (a : α) :
    entry (Function.update s i a) (Function.update t i a) X = entry s t X := by
  have hh := congrArg (entry s (Function.update t i a)) (h i hi (t i) a).eq
  rw [slot_entry_right,slot_entry_left,update_self,update_idem,update_eq_self,ite_eq_left rfl,
    ite_eq_left he] at hh
  exact hh.symm

theorem Silent.fill (h : Silent S X) (he : ∀ i ∈ S, s i = t i) (w : I → α) :
    entry (S.piecewise w s) (S.piecewise w t) X = entry s t X := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.piecewise_insert,Finset.piecewise_insert,h.update (Finset.mem_insert_self ..)]
    · exact ih (h.mono (Finset.subset_insert ..)) (fun j hj => he j (Finset.mem_insert_of_mem hj))
    rw [Finset.piecewise_eq_of_notMem _ _ _ hi,Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact he _ (Finset.mem_insert_self ..)

theorem Silent.product (h : Silent Sᶜ X) (k : Silent S Y) (s t : I → α) :
    entry s t (X*Y) = entry s (S.piecewise t s) X * entry (S.piecewise t s) t Y := by
  rw [entry_mul,Finset.sum_eq_single (S.piecewise t s)]
  · intro u _ hu
    by_cases e : entry s u X = 0
    · rw [e,zero_mul]
    by_cases f : entry u t Y = 0
    · rw [f,mul_zero]
    apply (hu _).elim
    funext i
    by_cases hi : i ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi,k.eq hi f]
    rw [Finset.piecewise_eq_of_notMem _ _ _ hi,h.eq (Finset.mem_compl.mpr hi) e]
  simp

theorem Silent.comm (h : Silent Sᶜ X) (k : Silent S Y)
    (hc : ∀ s t u v, Commute (entry s t X) (entry u v Y)) : Commute X Y := by
  apply Tensor.ext
  intro s t
  have H : Silent Sᶜᶜ Y := by simpa using k
  rw [h.product k,H.product h,Finset.piecewise_compl]
  have he := h.fill (s := s) (t := S.piecewise t s)
    (fun i hi => (Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.mp hi)).symm) t
  have hf := k.fill (s := S.piecewise t s) (t := t)
    (fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi) s
  simp only [Finset.piecewise_compl,Finset.piecewise_piecewise_of_subset_left (s := S) (t := S) le_rfl,
    Finset.piecewise_same,Finset.piecewise_piecewise_of_subset_right (s := S) (t := S) le_rfl] at he hf
  rw [← he,← hf,(hc _ _ _ _).eq]

end Registers

end Registers

end Kitaev
