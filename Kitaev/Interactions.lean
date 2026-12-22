module

public import Kitaev.Iteration
public import Kitaev.RotationBounds

/-!
# Changes of particle numbers and fluxes

This module classifies local interactions by the commutation relations of their
translates, extracts the components that create excitations out of the vacuum, and bounds
the remaining interaction terms.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Labels

/-! ## Number changes and flux signs -/

namespace Flow
section Elementary
variable {d : Type} [Fintype d] [DecidableEq d] {N A B : Op d} {k l : ℤ}

def Change (N A : Op d) (k : ℤ) := ⁅N,A⁆ = (k:ℝ) • A

omit [DecidableEq d] in
@[simp] theorem change_zero : Change N A 0 ↔ Commute N A := by
  simp [Change,Ring.lie_def,sub_eq_zero,Commute,SemiconjBy]

theorem Change.mul (h : Change N A k) (g : Change N B l) : Change N (A*B) (k+l) := by
  rw [Change,← Evolution.ad_eq,Evolution.ad_leibniz,Evolution.ad_eq,Evolution.ad_eq,
    show ⁅N,A⁆ = _ from h,show ⁅N,B⁆ = _ from g,Int.cast_add,add_smul,
    Matrix.smul_mul,Matrix.mul_smul]

omit [DecidableEq d] in
theorem Change.smul {R : Type} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] [SMulCommClass R ℝ ℂ] (h : Change N A k) (c : R) :
    Change N (c • A) k := by
  unfold Change at *
  rw [Ring.lie_def,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,← Ring.lie_def,h,smul_comm]

omit [DecidableEq d] in
theorem Change.sub (h : Change N A k) (g : Change N B k) : Change N (A-B) k := by
  unfold Change at *
  rw [Ring.lie_def,mul_sub,sub_mul,sub_sub_sub_comm,← Ring.lie_def,← Ring.lie_def,h,g,smul_sub]

omit [DecidableEq d] in
theorem Change.adjoint (h : Change N A k) (hn : N.IsHermitian) : Change N (star A) (-k) := by
  have he : star N = N := hn
  have hx := congrArg star (show ⁅N,A⁆ = _ from h)
  rw [Ring.lie_def,star_sub,star_mul,star_mul,he,star_smul,star_trivial (k:ℝ)] at hx
  rw [Change,Int.cast_neg,neg_smul,← hx,Ring.lie_def,neg_sub]

theorem Change.apply (h : Change N A k) {Z : Op d} (hz : N * Z = 0) :
    N * (A*Z) = (k:ℝ) • (A*Z) := by
  have he := congrArg (· * Z) (show ⁅N,A⁆ = _ from h)
  rwa [Ring.lie_def,sub_mul,mul_assoc,mul_assoc,hz,mul_zero,sub_zero,Matrix.smul_mul] at he

omit [DecidableEq d] in
theorem Change.vanish (h : Change N A k) (hc : Commute N A) (hk : k ≠ 0) : A = 0 := by
  rw [Change,Ring.lie_def,hc.eq,sub_self] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hk)

theorem _root_.Kitaev.Cross.vanish {t : Bit} (h : Cross N A t) (hn : Reflection N)
    (hc : Commute N A) (ht : t ≠ 0) : A = 0 := by
  rw [show t = 1 from (show ∀ t : Bit, t ≠ 0 → t = 1 by decide) _ ht,cross_one,hc.eq] at h
  have hh := neg_matrix_eq_self h.symm
  simpa [mul_assoc,hn.sq] using congrArg (· * N) hh

end Elementary
end Flow

namespace Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

/-- Kinematics common to the two scales. The flag selects which vacuum is
used in the cancellation. All loop labels are retained at both scales. -/
structure Tests (L : ℕ) [NeZero L] (d : Type) [Fintype d] [DecidableEq d] where
  net : Net L d
  num : Cell L → Op d
  face : Cell L → Op d
  loop : Site L → Op d
  pos : ∀ i, 0 ≤ num i
  ref : Checks face
  cycles : Checks loop
  N_N : ∀ i j, Commute (num i) (num j)
  N_W : ∀ i j, Commute (num i) (face j)
  N_loop : ∀ i j, Commute (num i) (loop j)
  W_loop : ∀ i j, Commute (face i) (loop j)
  Pi : Op d
  P : Op d
  low : Bool
  pi_proj : IsStarProjection Pi
  p_proj : IsStarProjection P
  pi_vac : ∀ X, Pi * X = X ↔ ∀ i, num i * X = 0
  vac : ∀ X, P * X = X ↔ (∀ i, num i * X = 0) ∧
    (low = true → ∀ i, face i * X = X)
  M : ℝ
  Mge : 1 ≤ M

variable {F : Tests L d} {i : Cell L} {A B : Op d}

theorem Tests.mpos (F : Tests L d) : 0 < F.M := zero_lt_one.trans_le F.Mge

theorem Tests.herm (F : Tests L d) (i : Cell L) : (F.num i).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (F.pos i)).isHermitian

theorem Tests.num_P (F : Tests L d) (i : Cell L) : F.num i * F.P = 0 :=
  ((F.vac _).mp F.p_proj.isIdempotentElem.eq).1 i

theorem Tests.face_P (h : F.low = true) (i : Cell L) : F.face i * F.P = F.P :=
  ((F.vac _).mp F.p_proj.isIdempotentElem.eq).2 h i

theorem Tests.num_Pi (F : Tests L d) (i : Cell L) : F.num i * F.Pi = 0 :=
  (F.pi_vac _).mp F.pi_proj.isIdempotentElem.eq i

theorem Tests.incl (F : Tests L d) : F.Pi * F.P = F.P := (F.pi_vac _).mpr F.num_P

omit [DecidableEq d] in
theorem proj_commute {P : Op d} (hp : P.IsHermitian) {X : Op d}
    (h : P * (X * P) = X * P) (k : P * (star X * P) = star X * P) : Commute X P := by
  have h' := congrArg star k
  rw [star_mul,star_mul,star_star,show star P = P from hp,mul_assoc] at h'
  exact h.symm.trans h'

theorem Tests.Pi_eq (F : Tests L d) (h : F.low ≠ true) : F.Pi = F.P := by
  have he := (F.vac F.Pi).mpr ⟨F.num_Pi,fun e => (h e).elim⟩
  have he' := congrArg star he
  rw [star_mul,show star F.Pi = _ from F.pi_proj.isSelfAdjoint,
    show star F.P = _ from F.p_proj.isSelfAdjoint] at he'
  exact he'.symm.trans F.incl

theorem Tests.comm_pi (h : ∀ i, Commute (F.num i) A) : Commute A F.Pi := by
  have e {X : Op d} (hx : ∀ i, Commute (F.num i) X) : F.Pi * (X * F.Pi) = X * F.Pi :=
    (F.pi_vac _).mpr fun i => by rw [← mul_assoc,(hx i).eq,mul_assoc,F.num_Pi,mul_zero]
  apply proj_commute F.pi_proj.isSelfAdjoint (e h)
  exact e fun i => Commute.star_right (by rw [show star _ = _ from F.herm i]; exact h _)

theorem Tests.comm_p (h : ∀ i, Commute (F.num i) A)
    (k : F.low = true → ∀ i, Commute (F.face i) A) : Commute A F.P := by
  have e {X : Op d} (hx : ∀ i, Commute (F.num i) X)
      (hy : F.low = true → ∀ i, Commute (F.face i) X) :
      F.P * (X * F.P) = X * F.P :=
    (F.vac _).mpr ⟨fun i => by rw [← mul_assoc,(hx i).eq,mul_assoc,F.num_P,mul_zero],
      fun h i => by rw [← mul_assoc,(hy h i).eq,mul_assoc,F.face_P h]⟩
  apply proj_commute F.p_proj.isSelfAdjoint (e h k)
  exact e (fun i => Commute.star_right (by rw [show star _ = _ from F.herm i]; exact h _))
    fun l i => Commute.star_right (by rw [show star _ = _ from (F.ref.reflect i).herm]; exact k l _)

end Flow

namespace Flow

structure Label (L : ℕ) where
  k : Cell L → ℤ
  face : Cell L → Bit
  loop : Cell L → Site L → Bit

variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

instance : Zero (Label L) := ⟨⟨0,0,0⟩⟩
instance : Add (Label L) := ⟨fun p q => ⟨p.k+q.k,p.face+q.face,p.loop+q.loop⟩⟩
instance : Neg (Label L) := ⟨fun p => ⟨-p.k,p.face,p.loop⟩⟩

def Label.move (p : Label L) (t : Cell L) : Label L :=
  ⟨fun i => p.k (i-t),fun i => p.face (i-t),fun r => p.loop (r+t)⟩

def Idle (F : Tests L d) (p : Label L) :=
  p.k = 0 ∧ (F.low = true → p.face = 0)

structure Graded (F : Tests L d) (p : Label L) (r : Cell L) (A : Op d) : Prop where
  particle : ∀ i, Change (F.num i) A (p.k (i-r))
  face : ∀ i, Cross (F.face i) A (p.face (i-r))
  loop : ∀ j, Cross (F.loop j) A (p.loop r j)

def Homog (F : Tests L d) (p : Label L) (X : Family L d) :=
  ∀ r, Graded F p r (X r)

structure Neutral (F : Tests L d) (A : Op d) : Prop where
  particle : ∀ i, Commute (F.num i) A
  face : ∀ i, Commute (F.face i) A
  loop : ∀ j, Commute (F.loop j) A

variable {F : Tests L d} {p q : Label L} {r : Cell L} {A B : Op d} {X Y : Family L d}

theorem Graded.zero (F : Tests L d) (p : Label L) (r : Cell L) : Graded F p r 0 :=
  ⟨fun i => by simp [Change,Ring.lie_def],fun _ => by simp [Cross],fun _ => by simp [Cross]⟩

theorem Neutral.graded (h : Neutral F A) (r : Cell L) : Graded F 0 r A :=
  ⟨fun _ => change_zero.mpr (h.particle _),fun _ => cross_zero.mpr (h.face _),
    fun _ => cross_zero.mpr (h.loop _)⟩

theorem Graded.neutral (h : Graded F 0 r A) : Neutral F A :=
  ⟨fun _ => change_zero.mp (h.particle _),fun _ => cross_zero.mp (h.face _),
    fun _ => cross_zero.mp (h.loop _)⟩

theorem Graded.rev (h : Graded F p r A) : Graded F (-p) r (star A) :=
  ⟨fun i => (h.particle _).adjoint (F.herm i),
    fun i => (h.face _).star_right (F.ref.reflect i).herm,
    fun i => (h.loop _).star_right (F.cycles.reflect i).herm⟩

theorem Graded.scale (h : Graded F p r A) (z : ℝ) : Graded F p r (z • A) :=
  ⟨fun _ => (h.particle _).smul _,
    fun _ => by rw [← Complex.coe_smul]; exact (h.face _).smul_right _,
    fun _ => by rw [← Complex.coe_smul]; exact (h.loop _).smul_right _⟩

theorem Graded.times (h : Graded F p r A) (g : Graded F q r B) :
    Graded F (p+q) r (A*B) :=
  ⟨fun _ => (h.particle _).mul (g.particle _),
    fun _ => (h.face _).mul_right (g.face _),fun _ => (h.loop _).mul_right (g.loop _)⟩

theorem Graded.sub (h : Graded F p r A) (g : Graded F p r B) :
    Graded F p r (A-B) :=
  ⟨fun _ => (h.particle _).sub (g.particle _),
    fun _ => ((h.face _).symm.sub_left (g.face _).symm).symm,
    fun _ => ((h.loop _).symm.sub_left (g.loop _).symm).symm⟩

omit [NeZero L] in
theorem label_comm (p q : Label L) : p+q=q+p := by
  change Label.mk (p.k+q.k) (p.face+q.face) (p.loop+q.loop) =
    Label.mk (q.k+p.k) (q.face+p.face) (q.loop+p.loop)
  rw [add_comm,add_comm p.face,add_comm p.loop]

theorem Graded.bracket (h : Graded F p r A) (g : Graded F q r B) :
    Graded F (p+q) r ⁅A,B⁆ := by
  rw [Ring.lie_def]
  exact (h.times g).sub ((label_comm q p) ▸ (g.times h))

theorem Graded.right (h : Graded F p r A) (g : Neutral F B) : Graded F p r (A*B) := by
  have he : p + 0 = p := by
    change Label.mk (p.k+0) (p.face+0) (p.loop+0) = _
    simp
  simpa only [he] using h.times (g.graded r)

theorem Graded.left (h : Graded F p r A) (g : Neutral F B) : Graded F p r (B*A) := by
  have he : 0 + p = p := by
    change Label.mk (0+p.k) (0+p.face) (0+p.loop) = _
    simp
  simpa only [he] using (g.graded r).times h

theorem Graded.moved (t : Cell L) (h : Graded F p (r+t) A) :
    Graded F (p.move t) r A := by
  refine ⟨?_,?_,h.loop⟩
  · intro i; simpa only [Label.move,sub_sub] using h.particle i
  intro i; simpa only [Label.move,sub_sub] using h.face i

theorem Graded.comm_pi (h : Graded F p r A) (hk : p.k = 0) : Commute A F.Pi :=
  Tests.comm_pi fun i => by simpa [hk] using h.particle i

theorem Graded.comm_p (h : Graded F p r A) (hk : Idle F p) : Commute A F.P :=
  Tests.comm_p (fun i => by simpa [hk.1] using h.particle i)
    (fun e i => by simpa [hk.2 e] using h.face i)

theorem Homog.shift (h : Homog F p X) (t : Cell L) :
    Homog F (p.move t) (fun i => X (i+t)) := fun _ => (h _).moved t

theorem Homog.rev (h : Homog F p X) : Homog F (-p) (star X) := fun i => (h i).rev

theorem Homog.scale (h : Homog F p X) (z : ℝ) : Homog F p (z • X) := fun i => (h i).scale _

theorem Homog.bracket (h : Homog F p X) (g : Homog F q Y) (t : Cell L) :
    Homog F (q.move t + p) (fun i => ⁅Y (i+t),X i⁆) :=
  fun i => (g.shift t i).bracket (h i)

end Flow

end Labels

section Interactions

/-! ## Two energy scales and the three kinds of interaction -/

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

def Kills (P A : Op d) := A * P = 0 ∧ P * A = 0

def Short (F : Tests L d) (n : ℕ) := 100 * F.net.D * n < L

def Passive (F : Tests L d) (A : Op d) :=
  ∃ z : ℂ, (F.low ≠ true → z = 0) ∧ A * F.P = z • F.P ∧ F.P * A = z • F.P

def SmallNorm (X : Family L d) (u : ℝ) := ∀ i, ‖X i‖ ≤ u

def Large (F : Tests L d) (n : ℕ) (X : Family L d) (u : ℝ) :=
  SmallNorm X (F.M*u) ∧ (Short F n → ∀ i, Kills F.Pi (X i))

/-- Hamiltonian terms with a large allowance must annihilate the full
particle vacuum, unless their range already makes them exponentially small. -/
def Term (F : Tests L d) : Kind L d := fun _ n X u =>
  ∃ p, Homog F p X ∧ (SmallNorm X u ∨ Large F n X u)

def Kept (F : Tests L d) : Kind L d := fun _ n X u =>
  ∃ p, Homog F p X ∧ ((SmallNorm X u ∧ (Short F n → ∀ i, Passive F (X i))) ∨ Large F n X u)

def Maker (F : Tests L d) : Kind L d := fun _ _ X u =>
  ∃ p, Homog F p X ∧ SmallNorm X u ∧ (p.k ≠ 0 → ∀ i, F.M * ‖X i‖ ≤ u)

def Source (F : Tests L d) : Kind L d := fun _ _ X u =>
  ∃ p, Homog F p X ∧ SmallNorm X u ∧ ∀ i, F.P * X i = 0

abbrev Ham (F : Tests L d) := ListCost F.net (Term F)
abbrev Done (F : Tests L d) := ListCost F.net (Kept F)
abbrev Gen (F : Tests L d) := ListCost F.net (Maker F)
abbrev Seed (F : Tests L d) := ListCost F.net (Source F) 0

variable {F : Tests L d} {A B P : Op d} {X : Family L d} {u v μ : ℝ}
  {S : Finset (Cell L)} {n m : ℕ}

theorem Short.le (h : Short F n) (he : m ≤ n) : Short F m :=
  (Nat.mul_le_mul_left _ he).trans_lt h

omit [NeZero L] [DecidableEq d] in
theorem Kills.adjoint (h : Kills P A) (hp : P.IsHermitian) : Kills P (star A) := by
  have e : star P = P := hp
  exact ⟨by simpa [e] using congrArg star h.2,by simpa [e] using congrArg star h.1⟩

omit [NeZero L] [DecidableEq d] in
theorem Kills.bracket (h : Kills P A) (hc : Commute B P) : Kills P ⁅B,A⁆ := by
  constructor
  · rw [Ring.lie_def,sub_mul,mul_assoc,mul_assoc,hc.eq,← mul_assoc A,h.1,mul_zero,zero_mul,sub_zero]
  rw [Ring.lie_def,mul_sub,← mul_assoc,← mul_assoc,hc.symm.eq,mul_assoc B,h.2,mul_zero,
    zero_mul,sub_zero]

theorem Passive.of_kills (h : Kills F.P A) : Passive F A :=
  ⟨0,fun _ => rfl,by rw [h.1,zero_smul],by rw [h.2,zero_smul]⟩

theorem Passive.adjoint (h : Passive F A) : Passive F (star A) := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  have e : star F.P = F.P := F.p_proj.isSelfAdjoint
  exact ⟨star z,fun l => by simp [hz l],by simpa [e] using congrArg star h₂,
    by simpa [e] using congrArg star h₁⟩

theorem Passive.scale (h : Passive F A) (c : ℝ) : Passive F (c • A) := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  exact ⟨c • z, fun l => by simp [hz l],by rw [Matrix.smul_mul,h₁,smul_assoc],
    by rw [Matrix.mul_smul,h₂,smul_assoc]⟩

omit [NeZero L] in
theorem SmallNorm.adjoint (h : SmallNorm X u) : SmallNorm (star X) u :=
  fun i => by rw [Pi.star_apply,norm_star]; exact h i

omit [NeZero L] in
theorem SmallNorm.scale (h : SmallNorm X u) {c : ℝ} (hc : 0 ≤ c) : SmallNorm (c • X) (c*u) :=
  fun i => by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (h i) hc

theorem Large.adjoint (h : Large F n X u) : Large F n (star X) u :=
  ⟨h.1.adjoint,fun hs i => (h.2 hs i).adjoint F.pi_proj.isSelfAdjoint⟩

theorem Large.scale (h : Large F n X u) {c : ℝ} (hc : 0 ≤ c) : Large F n (c • X) (c*u) := by
  refine ⟨by rw [mul_left_comm]; exact h.1.scale hc,fun hs i => ?_⟩
  obtain ⟨h₁,h₂⟩ := h.2 hs i
  exact ⟨by rw [Pi.smul_apply,Matrix.smul_mul,h₁,smul_zero],
    by rw [Pi.smul_apply,Matrix.mul_smul,h₂,smul_zero]⟩

theorem Kept.term (h : Kept F S n X u) : Term F S n X u := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,h.imp_left And.left⟩

theorem Term.norm (h : Term F S n X u) (hu : 0 ≤ u) : SmallNorm X (F.M*u) := by
  obtain ⟨_,_,h|h⟩ := h
  · exact fun i => (h i).trans (le_mul_of_one_le_left hu F.Mge)
  exact h.1

theorem Maker.norm (h : Maker F S n X u) : SmallNorm X u := h.choose_spec.2.1

end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {A : Op d} {μ u : ℝ}

theorem ham_bounds (F : Tests L d) : Bounds (Ham F) := by
  apply list_bounds
  rintro S n X u ⟨p,hp,h⟩ _ c hc
  exact ⟨p,hp.scale _,h.imp (fun he => he.scale hc) (fun he => he.scale hc)⟩

theorem done_bounds (F : Tests L d) : Bounds (Done F) := by
  apply list_bounds
  rintro S n X u ⟨p,hp,h⟩ _ c hc
  exact ⟨p,hp.scale _,h.imp (fun he => ⟨he.1.scale hc,fun hs i => (he.2 hs i).scale c⟩)
    (fun he => he.scale hc)⟩

theorem gen_bounds (F : Tests L d) : Bounds (Gen F) := by
  apply list_bounds
  rintro S n X u ⟨p,hp,h,hk⟩ _ c hc
  refine ⟨p,hp.scale _,h.scale hc,fun ha i => ?_⟩
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hk ha i) hc

theorem Done.ham (h : Done F μ A u) : Ham F μ A u := by
  apply Budget.lift h
  rintro _ _ ⟨S,n,X,v,hs,hx,hp,hv,rfl,rfl⟩ _
  exact priced hs hx hp.term hv

theorem ham_cost (F : Tests L d) (hm : 0 ≤ μ) : ControlledCost (Ham F μ) :=
  cost_bound _ _ F.mpos.le hm fun _ _ _ _ h => h.norm

theorem done_cost (F : Tests L d) (hm : 0 ≤ μ) : ControlledCost (Done F μ) :=
  cost_bound _ _ F.mpos.le hm fun _ _ _ _ h => h.term.norm

theorem gen_cost (F : Tests L d) (hm : 0 ≤ μ) : ControlledCost (Gen F μ) :=
  cost_bound _ _ zero_le_one hm fun _ _ _ _ h _ i => by rw [one_mul]; exact h.norm i

theorem seed_cost (F : Tests L d) (hm : 0 ≤ μ) : ControlledCost (Seed F μ) :=
  cost_bound _ _ zero_le_one hm fun _ _ _ _ h _ i => by rw [one_mul]; exact h.choose_spec.2.1 i

theorem ham_action (F : Tests L d) : Action (Gen F) (Ham F) (bracketCost F.net.D) := by
  apply list_action (ham_bounds F)
  rintro S T n m X Y a b _ _ _ _ ⟨p,hp,hx⟩ ⟨q,hq,hy,hk⟩ ha hb r _
  refine ⟨_,hp.bracket hq r,?_⟩
  rcases hx with h|h
  · left
    intro i
    exact (bracket_norm _ _).trans (by rw [mul_right_comm]; gcongr; exact h _; exact hy _)
  have hm := F.mpos
  by_cases he : q.k = 0
  · right
    constructor
    · intro i
      apply (bracket_norm _ _).trans
      calc
        _ ≤ 2*b*(F.M*a) := by gcongr; exact hy _; exact h.1 _
        _ = _ := by ring
    exact fun hs i => (h.2 (hs.le (Nat.le_add_right _ _)) i).bracket ((hq _).comm_pi he)
  left
  intro i
  apply (bracket_norm _ _).trans
  calc
    _ ≤ 2*‖Y (i+r)‖*(F.M*a) := mul_le_mul_of_nonneg_left (h.1 i) (by positivity)
    _ = 2*a*(F.M*‖Y (i+r)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hk he _) (by positivity)

theorem obs_action (F : Tests L d) (i : Cell L) :
    Action (Gen F) (Observable F.net i) (bracketCost F.net.D) :=
  point_action _ _ fun _ _ _ _ h _ => h.norm

theorem list_star {N : Net L d} {P : Kind L d} {m : ℕ} (h : ListCost N P m μ A u)
    (k : ∀ S n X a, P S n X a → P S n (star X) a) :
    ListCost N P m μ (star A) u := by
  apply Budget.linear h star continuous_star star_add
  rintro _ _ ⟨S,n,X,a,hs,hx,hp,ha,rfl,rfl⟩ _
  rw [star_sum]
  exact priced hs hx.adjoint (k _ _ _ _ hp) ha

theorem Done.adjoint (h : Done F μ A u) : Done F μ (star A) u := by
  apply list_star h
  rintro S n X a ⟨p,hp,h⟩
  exact ⟨_,hp.rev,h.imp (fun h => ⟨h.1.adjoint,fun hs i => (h.2 hs i).adjoint⟩)
    Large.adjoint⟩

theorem Gen.negstar (h : Gen F μ A u) : Gen F μ (-star A) u := by
  apply Budget.linear h (fun A => -star A) (by fun_prop)
    (fun _ _ => by rw [star_add,neg_add])
  rintro _ _ ⟨S,n,X,a,hs,hx,⟨p,hp,h,hk⟩,ha,rfl,rfl⟩ _
  have hb : Maker F S n ((-1:ℝ) • star X) a := by
    refine ⟨_,hp.rev.scale _,fun i => ?_,fun he i => ?_⟩
    · simpa using h i
    have hk' : p.k ≠ 0 := by
      intro h
      apply he
      change -p.k = _
      rw [h,neg_zero]
    simpa using hk hk' i
  simpa [ListCost,star_sum] using (priced (μ := μ) (p := 2) hs (hx.adjoint.scale _) hb ha)

end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {Z X A : Op d} {μ u : ℝ}

/-- The witness need not be skew until the two sides have been recombined. -/
theorem remove_skew (hz : Z.IsHermitian) (hx : X.IsHermitian) (ha : Gen F μ A u)
    (hd : Done F μ (X - ⁅Z,A⁆) u) : Removal (Gen F) (Done F) Z X μ u := by
  let Y := (1/2:ℝ) • (A + -star A)
  have he : star Y = -Y := by simp [Y,star_smul,← smul_neg,add_comm]
  have hr : star (X - ⁅Z,A⁆) = X - ⁅Z,-star A⁆ := by
    rw [Ring.lie_def,Ring.lie_def,star_sub,star_sub,star_mul,star_mul,show star X = X from hx,
      show star Z = Z from hz,mul_neg,neg_mul]
    abel
  have hb := (gen_bounds F).scale ((budgetCone _).add ha ha.negstar)
    (by norm_num : (0:ℝ) ≤ 1/2)
  have hc := (done_bounds F).scale ((budgetCone _).add hd hd.adjoint)
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [show (1/2:ℝ)*(u+u) = u by ring] at hb hc
  refine ⟨Y,he,hb,?_⟩
  rw [hr] at hc
  convert hc using 1
  simp only [Y,Ring.lie_def,Matrix.mul_smul,Matrix.smul_mul,add_mul,mul_add,smul_add,smul_sub]
  module

end Flow

end Interactions

section Kernels

/-! ## Local inverses inside finite-dimensional operator algebras -/

namespace Flow
open scoped MatrixOrder
section Inversion
variable {d : Type} [Fintype d] [DecidableEq d] {A B : Op d} {a : ℝ}

theorem inv_mem (R : StarSubalgebra ℂ (Op d)) (h : A ∈ R) (ha : IsUnit A) :
    A⁻¹ ∈ R := by
  let _ : FiniteDimensional ℂ R := FiniteDimensional.of_injective
    (R.toSubalgebra.val.toLinearMap) (fun _ _ he => Subtype.ext he)
  let T := LinearMap.mulLeft ℂ (⟨A,h⟩ : R)
  have ht : Function.Injective T := by
    intro X Y he
    apply Subtype.ext
    exact ha.mul_right_inj.mp (congrArg Subtype.val he)
  obtain ⟨X,hx⟩ := LinearMap.surjective_of_injective ht 1
  have he : A * (X:Op d) = 1 := congrArg Subtype.val hx
  rw [Matrix.inv_eq_right_inv he]
  exact X.property

theorem commute_inv (h : Commute B A) (ha : IsUnit A) : Commute B A⁻¹ := by
  obtain ⟨U,rfl⟩ := ha
  rw [Matrix.inv_eq_right_inv U.val_inv]
  exact h.units_inv_right

omit [Fintype d] in
theorem pos_given (ha : 0 < a) (h : a • (1:Op d) ≤ A) : A.PosDef := by
  simpa using (PosDef.one.smul ha).add_posSemidef (Matrix.le_iff.mp h)

theorem inverse_norm (ha : 0 < a) (h : a • (1:Op d) ≤ A) : ‖A⁻¹‖ ≤ a⁻¹ := by
  have hp := pos_given ha h
  have hn := PosDef.one (n := d) (R := ℂ) |>.smul ha
  obtain ⟨U,hu⟩ := hp.isUnit
  obtain ⟨V,hv⟩ := hn.isUnit
  have h₀ : 0 ≤ (V:Op d) := hv.symm ▸ Matrix.nonneg_iff_posSemidef.mpr hn.posSemidef
  have he := CStarAlgebra.inv_le_inv (a := V) (b := U) h₀ (by rwa [hu,hv])
  have e₁ : A⁻¹ = (↑U⁻¹ : Op d) := Matrix.inv_eq_right_inv (by rw [← hu]; exact U.val_inv)
  have e₂ : (↑V⁻¹ : Op d) = a⁻¹ • (1:Op d) := by
    apply Units.inv_eq_of_mul_eq_one_left
    rw [hv,Matrix.smul_mul,one_mul,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
    (Matrix.nonneg_iff_posSemidef.mpr hp.inv.posSemidef),Algebra.algebraMap_eq_smul_one,
    e₁,← e₂]
  exact he

end Inversion
end Flow

namespace Flow
open Estimates Filter Topology
open scoped MatrixOrder
section Kernel
variable {d : Type} [Fintype d] [DecidableEq d] {A B : Op d}

theorem mem_real (R : StarSubalgebra ℂ (Op d)) (h : A ∈ R) (a : ℝ) :
    a • A ∈ R := by rw [← Complex.coe_smul]; exact R.smul_mem h _

/-- A kernel projection, together with the properties needed to keep it
local and to avoid changing any other simultaneous labels. -/
structure Cut (A B : Op d) : Prop where
  proj : IsStarProjection B
  kill : A * B = 0
  fix : ∀ X, A * X = 0 → B * X = X
  comm : ∀ X, Commute X A → Commute X B
  mem : ∀ R : StarSubalgebra ℂ (Op d), A ∈ R → B ∈ R

theorem cut_exists (ha : 0 ≤ A) : ∃ E, Cut A E := by
  let G := fun n : ℕ => 1 + ((n:ℝ)+1) • A
  have hg (n : ℕ) : (1:ℝ) • (1:Op d) ≤ G n := by
    rw [one_smul]
    exact le_add_of_nonneg_right (smul_nonneg (by positivity) ha)
  have hu (n : ℕ) := (pos_given zero_lt_one (hg n)).isUnit
  let V := fun n => (G n)⁻¹
  have hb (n : ℕ) : V n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa [V] using inverse_norm zero_lt_one (hg n)
  obtain ⟨E,_,φ,hφ,he⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have h₁ (n) : G n * V n = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hu n))
  have hk : A * E = 0 := by
    have hv (n) : A * V n = (1/((n:ℝ)+1)) • ((1:Op d)-V n) := by
      have hh := h₁ n
      simp only [G,add_mul,one_mul,Matrix.smul_mul] at hh
      rw [← eq_sub_of_add_eq' hh,smul_smul,one_div,inv_mul_cancel₀ (by positivity),one_smul]
    have hs : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    apply tendsto_nhds_unique (he.const_mul A)
    simpa only [Function.comp_def,hv,zero_smul] using hs.smul (he.const_sub 1)
  have hf (X : Op d) (hx : A * X = 0) : E * X = X := by
    have h (n) : V n * X = X := by
      apply (hu n).mul_right_inj.mp
      rw [← mul_assoc,h₁,one_mul]
      simp [G,add_mul,hx]
    exact tendsto_nhds_unique (he.mul_const X) (by simp [h])
  have hh : star E = E := by
    have h (n) : star (V n) = V n := (pos_given zero_lt_one (hg n)).inv.isHermitian
    exact tendsto_nhds_unique he.star (by simpa only [Function.comp_def,h] using he)
  refine ⟨E,⟨hf E hk,hh⟩,hk,hf,?_,?_⟩
  · intro X hx
    have h (n) : Commute X (V n) :=
      commute_inv ((Commute.one_right _).add_right (hx.smul_right _)) (hu n)
    apply tendsto_nhds_unique (he.const_mul X)
    exact (he.mul_const X).congr' (Eventually.of_forall fun n => (h _).symm.eq)
  intro R hr
  apply R.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto he
  exact Eventually.of_forall fun n => inv_mem R
    (add_mem (one_mem _) (mem_real R hr _)) (hu (φ n))

end Kernel
end Flow

namespace Flow
open scoped MatrixOrder
section Order
variable {d : Type} [Fintype d] [DecidableEq d] {X A B : Op d} {a b : ℝ}

theorem zero_of_squeeze (ha : 0 ≤ A) (h : A ≤ B) (hz : B * X = 0) : A * X = 0 := by
  have he := star_left_conjugate_le_conjugate h X
  rw [mul_assoc (star X) B,hz,mul_zero] at he
  have h₀ := le_antisymm he (star_left_conjugate_nonneg ha X)
  obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [hY,← mul_assoc, mul_assoc _ Y X,← star_mul,star_mul_self_eq_zero] at h₀
  rw [hY,mul_assoc,h₀,mul_zero]

theorem scalar_order (hx : 0 ≤ X) (hne : X ≠ 0) (he : a • X ≤ b • X) : a ≤ b := by
  by_contra! h
  have hf := smul_le_smul_of_nonneg_right h.le hx
  have h₀ : (a-b) • X = 0 := by rw [sub_smul,le_antisymm he hf,sub_self]
  exact (smul_ne_zero (sub_pos.mpr h).ne' hne) h₀

theorem eigen_order (hx : X ≠ 0) (h : A ≤ B) (ha : A * X = a • X)
    (hb : B * X = b • X) : a ≤ b := by
  have he := star_left_conjugate_le_conjugate h X
  rw [mul_assoc,mul_assoc,ha,hb,Matrix.mul_smul,Matrix.mul_smul] at he
  exact scalar_order (X := star X * X) (star_mul_self_nonneg X) (mt star_mul_self_eq_zero.mp hx) he

theorem eigen_nonneg (hx : X ≠ 0) (h : 0 ≤ A) (ha : A * X = a • X) : 0 ≤ a :=
  eigen_order hx h (by rw [zero_mul,zero_smul]) ha

theorem annihilates_iff (A X : Op d) : reject A * X = 0 ↔ A * X = X := by
  constructor
  · intro h
    have he := congrArg (· * X) (double_reject A)
    rwa [add_mul,h,zero_add,sub_mul,one_mul,eq_comm,sub_eq_zero,eq_comm] at he
  exact reject_fixed

end Order
end Flow

end Kernels

section Patterns

/-! ## The cost of one excitation pattern -/

namespace Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

def particles (p : Label L) := Finset.univ.filter (fun i => p.k i ≠ 0)
def flips (F : Tests L d) (p : Label L) :=
  Finset.univ.filter (fun i => F.low = true ∧ p.face i ≠ 0)

def mass (p : Label L) : ℝ := ∑ i, ((p.k i).toNat:ℝ)
def load (F : Tests L d) (p : Label L) := F.M * mass p + (flips F p).card

variable {F : Tests L d} {p : Label L} {r i : Cell L} {A X : Op d}

@[simp] theorem mem_particles : i ∈ particles p ↔ p.k i ≠ 0 := by simp [particles]

@[simp] theorem mem_flips : i ∈ flips F p ↔ F.low = true ∧ p.face i ≠ 0 := by simp [flips]

theorem mass_nonneg (p : Label L) : 0 ≤ mass p := by unfold mass; positivity

theorem load_nonneg (F : Tests L d) (p : Label L) : 0 ≤ load F p :=
  add_nonneg (mul_nonneg F.mpos.le (mass_nonneg _)) (by positivity)

theorem Idle.iff_sets :
    Idle F p ↔ particles p = ∅ ∧ flips F p = ∅ := by
  simp [Idle,Finset.eq_empty_iff_forall_notMem,funext_iff]
  grind

def Feasible (p : Label L) := ∀ i, 0 ≤ p.k i

theorem mass_sum (h : Feasible p) : mass p = ∑ i ∈ particles p, (p.k i:ℝ) := by
  unfold mass
  rw [Finset.sum_subset (Finset.subset_univ _) (by
    intro i _ hi
    simp at hi
    simp [hi] : ∀ i ∈ Finset.univ, i ∉ particles p → (p.k i:ℝ) = 0)]
  exact Finset.sum_congr rfl fun i _ => by exact_mod_cast Int.toNat_of_nonneg (h i)

theorem card_particles (h : Feasible p) : ((particles p).card:ℝ) ≤ mass p := by
  rw [mass_sum h]
  simpa using (Finset.sum_le_sum (s := particles p) (f := fun _ => (1:ℝ))
    (g := fun i => (p.k i:ℝ)) (by
      intro i hi
      have h₀ := h i
      have h₁ := mem_particles.mp hi
      exact_mod_cast (show 1 ≤ p.k i by omega)))

theorem load_high (F : Tests L d) (h : Feasible p) (hk : p.k ≠ 0) :
    F.M ≤ load F p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  have h₁ : (1:ℝ) ≤ (particles p).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i,mem_particles.mpr hi⟩ : 1 ≤ _)
  exact (le_mul_of_one_le_right F.mpos.le (h₁.trans (card_particles h))).trans
    (le_add_of_nonneg_right (by positivity))

theorem load_one (h : Feasible p) (ha : ¬ Idle F p) : 1 ≤ load F p := by
  by_cases hk : p.k = 0
  · have hn : (flips F p).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      exact fun e => ha (Idle.iff_sets.mpr ⟨by simp [particles,hk], e⟩)
    exact (show (1:ℝ) ≤ (flips F p).card by exact_mod_cast hn.card_pos).trans
      (le_add_of_nonneg_left (mul_nonneg F.mpos.le (mass_nonneg p)))
  exact F.Mge.trans (load_high F h hk)

theorem Graded.number (h : Graded F p r A) (i : Cell L) (he : F.num (r+i) * X = 0) :
    F.num (r+i) * (A*X) = (p.k i:ℝ) • (A*X) := by
  simpa using (h.particle (r+i)).apply he

theorem Graded.feasible (h : Graded F p r A) (hn : A * F.P ≠ 0) : Feasible p := by
  intro i
  exact_mod_cast eigen_nonneg hn (F.pos _) (h.number i (F.num_P _))

theorem Graded.flux (h : Graded F p r A) (i : Cell L) (he : F.face (r+i) * X = X) :
    F.face (r+i) * (A*X) = sign₂ (p.face i) • (A*X) := by
  have hc := h.face (r+i)
  rw [add_sub_cancel_left] at hc
  rw [← mul_assoc,hc,smul_mul_assoc,mul_assoc,he]

theorem Graded.no_number (h : Graded F p r A) (hi : i ∉ particles p) :
    F.num (r+i) * (A*F.P) = 0 := by
  simp at hi
  rw [h.number i (F.num_P _),hi,Int.cast_zero,zero_smul]

theorem Graded.no_flux (h : Graded F p r A) (hl : F.low = true) (hi : i ∉ flips F p) :
    F.face (r+i) * (A*F.P) = A*F.P := by
  simp [hl] at hi
  rw [h.flux i (F.face_P hl _),hi,sign₂_zero,one_smul]

end Flow

namespace Flow
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {r i : Cell L} {A B X : Op d}

def defects (F : Tests L d) (p : Label L) (r : Cell L) :=
  (∑ i ∈ particles p, F.num (r+i)) + ∑ i ∈ flips F p, reject (F.face (r+i))

theorem Tests.defect (F : Tests L d) (i : Cell L) : 0 ≤ reject (F.face i) :=
  (F.ref.reflect i).defect.nonneg

theorem defects_pos (F : Tests L d) (p : Label L) (r : Cell L) :
    0 ≤ defects F p r :=
  add_nonneg (Finset.sum_nonneg fun _ _ => F.pos _)
    (Finset.sum_nonneg fun _ _ => F.defect _)

theorem defects_P (F : Tests L d) (p : Label L) (r : Cell L) :
    defects F p r * F.P = 0 := by
  rw [defects,add_mul,Finset.sum_mul,Finset.sum_mul]
  rw [Finset.sum_eq_zero (f := fun i => F.num (r+i) * F.P) (fun _ _ => F.num_P _),zero_add]
  exact Finset.sum_eq_zero fun _ h => reject_fixed (F.face_P (mem_flips.mp h).1 _)

theorem tests_comm (h : ∀ i, Commute X (F.num i)) (k : ∀ i, Commute X (F.face i))
    (p : Label L) (r : Cell L) : Commute X (defects F p r) :=
  (Commute.sum_right _ _ _ fun _ _ => h _).add_right
    (Commute.sum_right _ _ _ fun _ _ => accept_commute (k _).neg_right)

abbrev Lock (F : Tests L d) (p : Label L) (r : Cell L) := Cut (defects F p r)

theorem lock_exists (F : Tests L d) (p : Label L) (r : Cell L) :
    ∃ E, Lock F p r E := cut_exists (defects_pos F p r)

theorem lock_vac (h : Lock F p r B) : B * F.P = F.P := h.fix _ (defects_P _ _ _)

theorem lock_neutral (h : Lock F p r B) : Neutral F B :=
  ⟨fun i => h.comm _ (tests_comm (F.N_N i) (F.N_W i) p r),
    fun i => h.comm _ (tests_comm (fun j => (F.N_W j i).symm) (F.ref.commute i) p r),
    fun i => h.comm _ (tests_comm (fun j => (F.N_loop j i).symm)
      (fun j => (F.W_loop j i).symm) p r)⟩

theorem lock_num (h : Lock F p r B) (hi : i ∈ particles p) : F.num (r+i) * B = 0 := by
  apply zero_of_squeeze (F.pos _) _ h.kill
  exact (Finset.single_le_sum (f := fun j => F.num (r+j))
    (fun j _ => F.pos _) hi).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => F.defect _))

theorem lock_face (h : Lock F p r B) (hi : i ∈ flips F p) : F.face (r+i) * B = B := by
  apply (annihilates_iff _ _).mp
  apply zero_of_squeeze (F.defect _) _ h.kill
  exact (Finset.single_le_sum (f := fun j => reject (F.face (r+j)))
    (fun j _ => F.defect _) hi).trans (le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => F.pos _))

theorem Graded.left_zero (ha : Graded F p r A) (hp : ¬ Idle F p) (h : Lock F p r B) :
    F.P * (A*B) = 0 := by
  rw [Idle.iff_sets,not_and_or] at hp
  rcases hp with hk|hi
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hk
    have hz : F.P * F.num (r+i) = 0 := by
      simpa only [star_mul,star_zero,show star F.P = F.P from F.p_proj.isSelfAdjoint,
        show star (F.num (r+i)) = _ from F.herm _] using congrArg star (F.num_P (r+i))
    have he := congrArg (F.P * ·) (ha.number i (lock_num h hi))
    rw [← mul_assoc,hz,zero_mul,Matrix.mul_smul,eq_comm,smul_eq_zero] at he
    exact he.resolve_left (by exact_mod_cast mem_particles.mp hi)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hi
  obtain ⟨hl,hf⟩ := mem_flips.mp hi
  have hz : F.P * F.face (r+i) = F.P := by
    simpa only [star_mul,show star F.P = F.P from F.p_proj.isSelfAdjoint,
      show star (F.face (r+i)) = _ from (F.ref.reflect _).herm] using
        congrArg star (F.face_P hl (r+i))
  have he := congrArg (F.P * ·) (ha.flux i (lock_face h hi))
  rw [← mul_assoc,hz,sign₂,ite_eq_right hf,neg_one_smul,mul_neg] at he
  exact neg_matrix_eq_self he.symm

end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {r i : Cell L} {A B : Op d} {S : Finset (Cell L)}

/-- A test that can change under a local operator belongs to the local algebra. -/
structure Access (F : Tests L d) : Prop where
  num : ∀ {S i A}, A ∈ F.net.reg S → ¬ Commute (F.num i) A → F.num i ∈ F.net.reg S
  face : ∀ {S i A}, A ∈ F.net.reg S → ¬ Commute (F.face i) A → F.face i ∈ F.net.reg S

theorem Graded.active (ha : Graded F p r A) (hn : A ≠ 0) (hi : i ∈ particles p) :
    ¬ Commute (F.num (r+i)) A := by
  have h := ha.particle (r+i)
  rw [add_sub_cancel_left] at h
  exact fun hc => hn (h.vanish hc (mem_particles.mp hi))

theorem Access.lock_mem (h : Access F) (ha : Graded F p r A) (hx : A ∈ F.net.reg S)
    (hn : A ≠ 0) (hb : Lock F p r B) : B ∈ F.net.reg S := by
  apply hb.mem
  apply add_mem
  · exact sum_mem fun _ hi => h.num hx (ha.active hn hi)
  apply sum_mem
  intro i hi
  have hc : ¬ Commute (F.face (r+i)) A := by
    have hk := ha.face (r+i)
    rw [add_sub_cancel_left] at hk
    exact fun hc => hn (hk.vanish (F.ref.reflect _) hc (mem_flips.mp hi).2)
  exact (F.net.reg _).smul_mem (add_mem (one_mem _) (neg_mem (h.face hx hc))) _

theorem Access.product (h : Access F) (ha : Graded F p r A) (hx : A ∈ F.net.reg S)
    (hb : Lock F p r B) : A*B ∈ F.net.reg S := by
  by_cases he : A = 0
  · simp [he]
  exact mul_mem hx (h.lock_mem ha hx he hb)

end Flow

end Patterns

section Extraction

/-! ## Splitting the two sides of the vacuum block -/

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {X Y : Family L d} {r : Cell L}
  {S : Finset (Cell L)} {u : ℝ} {A : Op d}

omit [NeZero L] in
theorem label_neg_neg (p : Label L) : -(-p) = p := by
  change Label.mk (-(-p.k)) p.face p.loop = _
  simp

theorem idle_neg (F : Tests L d) (p : Label L) : Idle F (-p) ↔ Idle F p := by
  change -p.k = 0 ∧ _ ↔ p.k = 0 ∧ _
  rw [neg_eq_zero]; rfl

theorem extract (h : Access F) (hp : Homog F p X) (hs : Supported F.net S X)
    (hn : SmallNorm X u) (ha : ¬ Idle F p) :
    ∃ R, Supported F.net S R ∧ Homog F p R ∧ SmallNorm R u ∧
      (∀ i, F.P * R i = 0) ∧ ∀ i, R i * F.P = X i * F.P := by
  choose E he using lock_exists F p
  refine ⟨fun i => X i * E i,
    fun i => h.product (hp _) (hs _) (he _),fun i => (hp _).right (lock_neutral (he _)),
    fun i => (proj_mul_right (he i).proj _).trans (hn i),
    fun i => (hp _).left_zero ha (he _),?_⟩
  intro i; dsimp only; rw [mul_assoc,lock_vac (he _)]

theorem extract_both (h : Access F) (hp : Homog F p X) (hs : Supported F.net S X)
    (hn : SmallNorm X u) (ha : ¬ Idle F p) (n : ℕ) :
    ∃ R T Y, Supported F.net S R ∧ Source F S n R u ∧
      Supported F.net S T ∧ Source F S n T u ∧
      Supported F.net S Y ∧ Kept F S n Y (3*u) ∧
      (∑ i, X i) = (∑ i, R i) + star (∑ i, T i) + (∑ i, Y i) := by
  obtain ⟨R,hr,hR,h₁,hrp,hpr⟩ := extract h hp hs hn ha
  obtain ⟨T,ht,hT,h₂,htp,hpt⟩ := extract h hp.rev hs.adjoint hn.adjoint
    (mt (idle_neg F p).mp ha)
  let Y := fun i => X i - R i - star (T i)
  have hh : Homog F p (star T) := by simpa only [label_neg_neg] using hT.rev
  have hz : star F.P = F.P := F.p_proj.isSelfAdjoint
  refine ⟨R,T,Y,hr,⟨_,hR,h₁,hrp⟩,ht,⟨_,hT,h₂,htp⟩,
    fun i => sub_mem (sub_mem (hs _) (hr _)) (star_mem (ht _)),
    ⟨p,fun i => ((hp i).sub (hR i)).sub (hh i),Or.inl ⟨?_,?_⟩⟩,?_⟩
  · intro i
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star]
    linarith [norm_sub_le (X i) (R i),hn i,h₁ i,h₂ i]
  · intro _ i
    apply Passive.of_kills
    have he := congrArg star (htp i)
    have hf := congrArg star (hpt i)
    rw [star_mul,hz,star_zero] at he
    rw [star_mul,hz,Pi.star_apply,star_mul,star_star,hz] at hf
    unfold Y
    constructor
    · rw [sub_mul,sub_mul,hpr,he,sub_self,sub_zero]
    rw [mul_sub,mul_sub,hrp,sub_zero,hf,sub_self]
  simp only [Y,Finset.sum_sub_distrib,star_sum]
  abel

end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {Z X A : Op d} {u μ ν a b : ℝ}

def Cancel (F : Tests L d) (Z : Op d) (μ : ℝ) (X : Op d) (u : ℝ) :=
  ∃ A, Gen F μ A u ∧ Done F μ (X - ⁅Z,A⁆) u

theorem cancel_cone (F : Tests L d) (Z : Op d) (hm : 0 ≤ μ) : Cone (Cancel F Z μ) := by
  have h := liftCone ((gen_bounds F).cone μ) (gen_cost F hm)
    ((done_bounds F).cone μ) (T := fun A => ⁅Z,A⁆)
    (by simp only [Ring.lie_def]; fun_prop)
    (by intro A B; simp only [Ring.lie_def,add_mul,mul_add]; abel)
    zero_le_one zero_le_one
  rwa [show Lift (Gen F μ) (Done F μ) (fun A => ⁅Z,A⁆) 1 1 = Cancel F Z μ by
    funext X u; simp [Lift,Cancel]] at h

theorem Cancel.adjoint (h : Cancel F Z μ X u) (hz : Z.IsHermitian) :
    Cancel F Z μ (star X) u := by
  obtain ⟨A,ha,h⟩ := h
  refine ⟨-star A,ha.negstar,?_⟩
  convert h.adjoint using 1
  rw [star_sub,Ring.lie_def,Ring.lie_def,star_sub,star_mul,star_mul,show star Z = Z from hz,
    mul_neg,neg_mul]
  abel

theorem Done.cancel (Z : Op d) (h : Done F μ X u) : Cancel F Z μ X u :=
  ⟨0,Budget.zero_le (Budget.nonneg h),by simpa [Ring.lie_def]⟩

def Resolve (F : Tests L d) (Z : Op d) (μ ν a : ℝ) :=
  ∀ X u, Seed F μ X u → Cancel F Z ν X (a*u)

/-- One generation returns a generator, a still active source, and a sum of
terms that can be kept. In particular the active weight uses no size moment. -/
def Generation (F : Tests L d) (Z : Op d) (μ ν b : ℝ) :=
  ∀ S n X u, Size F.net.D S n → Supported F.net S X → Source F S n X u → 0 ≤ u →
    ∃ A Y, Gen F ν A (b * price 0 μ n u) ∧ Seed F μ Y (price 0 μ n u / 2) ∧
      Done F ν ((∑ i, X i) - ⁅Z,A⁆ - Y) (b * price 0 μ n u)

theorem Generation.resolve (h : Generation F Z μ ν b) (hm : 0 ≤ μ) (hn : 0 ≤ ν)
    (hb : 0 ≤ b) : Resolve F Z μ ν (2*b) := by
  intro X u hx
  rw [show 2*b*u = b*(2*u) by ring]
  refine Estimates.solve ((done_bounds F).cone _) ((gen_bounds F).cone _)
    (gen_cost F hn) (seed_cost F hm) (T := fun A => ⁅Z,A⁆)
    (by simp only [Ring.lie_def]; fun_prop)
    (by intro A B; simp only [Ring.lie_def,mul_add,add_mul]; abel)
    hb hb hx ?_
  rintro _ _ ⟨S,n,Y,a,hs,hy,hp,ha,rfl,rfl⟩ _
  exact h S n Y a hs hy hp ha

end Flow

namespace Flow
open Estimates

variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {Z X : Op d} {u μ ν a b : ℝ}

def Wide (F : Tests L d) (n : ℕ) := 50 * F.net.D * n < L

theorem Short.wide {n : ℕ} (h : Short F n) : Wide F n := by
  unfold Short at h; unfold Wide
  rw [mul_assoc] at *
  omega

theorem Short.plus {n m : ℕ} (h : Short F n) (k : Short F m) : Wide F (n+m) := by
  unfold Short at h k; unfold Wide
  rw [mul_assoc] at *
  rw [Nat.mul_add F.net.D]
  omega

def Scalar (F : Tests L d) := F.low = true → ∀ S n A, Size F.net.D S n → Wide F n →
  A ∈ F.net.reg S → ∃ c : ℂ, F.P * A * F.P = c • F.P

def Changing (F : Tests L d) : Kind L d :=
  fun _ _ X u => ∃ p, Homog F p X ∧ SmallNorm X u ∧ ¬ Idle F p

def Input (F : Tests L d) : Estimates.Scale d :=
  if F.low then Ham F else ListCost F.net (Changing F)

variable {p : Label L} {S : Finset (Cell L)} {n : ℕ} {Y : Family L d}

theorem Scalar.passive (h : Scalar F) (hl : F.low = true) (hs : Size F.net.D S n)
    (hn : Short F n) (hy : Supported F.net S Y) (hp : Homog F p Y) (hi : Idle F p) :
    ∀ i, Passive F (Y i) := by
  intro i
  obtain ⟨c,hc⟩ := h hl _ _ _ (hs.move i) hn.wide (hy i)
  have he := (hp i).comm_p hi
  rw [← he.eq,mul_assoc,F.p_proj.isIdempotentElem.eq] at hc
  exact ⟨c,fun e => (e hl).elim,hc,he.symm.eq.trans hc⟩

theorem price_base (hn : 0 < n) (hu : 0 ≤ u) : price 0 μ n u ≤ price 2 μ n u := by
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold price
  rw [pow_zero]
  gcongr
  exact one_le_pow₀ he

theorem Resolve.changing (h : Resolve F Z μ ν a) (hz : Z.IsHermitian)
    (hn : 0 ≤ ν) (hm : ν ≤ μ) (ha : 0 ≤ a) (hc : Access F)
    (hs : Size F.net.D S n) (hy : Supported F.net S Y) (hp : Changing F S n Y u)
    (hu : 0 ≤ u) :
    Cancel F Z ν (∑ i, Y i) ((2*a+3)*price 2 μ n u) := by
  obtain ⟨p,hp,hw,hi⟩ := hp
  obtain ⟨R,T,W,hr,hr',ht,ht',hw,hw',he⟩ := extract_both hc hp hy hw hi n
  rw [he]
  have h₁ := h _ _ (priced hs hr hr' hu)
  have h₂ := h _ _ (priced hs ht ht' hu)
  have h₃ : Done F μ (∑ i, W i) (price 2 μ n (3*u)) := priced hs hw hw' (by positivity)
  have H := cancel_cone F Z hn
  apply H.mono (H.add (H.add h₁ (h₂.adjoint hz)) (Done.cancel Z (lower hm h₃)))
  have he := mul_le_mul_of_nonneg_left (price_base (μ := μ) hs.pos hu) ha
  rw [show price 2 μ n (3*u) = 3*price 2 μ n u by unfold price; ring]
  linarith

end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {Z X : Op d} {u μ ν a b : ℝ}

theorem Input.ham (h : Input F μ X u) : Ham F μ X u := by
  rw [Input] at h
  split at h
  · exact h
  apply Budget.lift h
  rintro _ _ ⟨S,n,Y,t,hs,hy,⟨p,hp,hw,_⟩,ht,rfl,rfl⟩ _
  exact priced hs hy (P := Term F) ⟨p,hp,Or.inl hw⟩ ht

theorem Resolve.remove (h : Resolve F Z μ ν a) (hz : Z.IsHermitian)
    (hn : 0 ≤ ν) (hm : ν ≤ μ) (ha : 0 ≤ a) (hc : Access F) (hs : Scalar F)
    (hx : X.IsHermitian) (hu : Input F μ X u) :
    Removal (Gen F) (Done F) Z X ν ((2*a+3)*u) := by
  have H := cancel_cone F Z hn
  suffices Cancel F Z ν X ((2*a+3)*u) by
    obtain ⟨Y,hy,hd⟩ := this
    exact remove_skew hz hx hy hd
  have H' := H.map (T := id) continuous_id (fun _ _ => rfl)
    (by positivity : 0 ≤ 2*a+3)
  unfold Input at hu
  split at hu
  · rename_i hl
    apply H'.of_atoms hu
    rintro _ _ ⟨S,n,Y,t,hS,hy,⟨p,hp,hw⟩,ht,rfl,rfl⟩ h₀
    by_cases he : Kept F S n Y t
    · exact H.mono (Done.cancel Z (lower hm (priced hS hy he ht)))
        (le_mul_of_one_le_left h₀ (by linarith))
    rcases hw with hw|hw
    · apply h.changing hz hn hm ha hc hS hy _ ht
      exact ⟨p,hp,hw,fun hi => he ⟨p,hp,Or.inl ⟨hw,
        fun h' => hs.passive hl hS h' hy hp hi⟩⟩⟩
    exact (he ⟨p,hp,Or.inr hw⟩).elim
  apply H'.of_atoms hu
  rintro _ _ ⟨S,n,Y,t,hS,hy,hp,ht,rfl,rfl⟩ _
  exact h.changing hz hn hm ha hc hS hy hp ht

theorem Generation.remove (h : Generation F Z μ ν b) (hz : Z.IsHermitian)
    (hn : 0 ≤ ν) (hm : ν ≤ μ) (hb : 0 ≤ b) (hc : Access F) (hs : Scalar F)
    (hx : X.IsHermitian) (hu : Input F μ X u) :
    Removal (Gen F) (Done F) Z X ν ((4*b+3)*u) := by
  rw [show 4*b = 2*(2*b) by ring]
  exact (h.resolve (hn.trans hm) hn hb).remove hz hn hm (by positivity) hc hs hx hu

end Flow

end Extraction

end Kitaev
