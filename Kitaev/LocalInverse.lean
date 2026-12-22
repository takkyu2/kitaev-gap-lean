module

public import Kitaev.Interactions

/-!
# Inverting the commutator on vacuum transitions

This module constructs the local commutator inverse by iterating excitation transitions
and bounds the propagation of particle-number and flux labels, accounting for terms that
preserve the vacuum.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Parents

/-! ## Simultaneous bounds on the next generation and the retained part -/

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {A B : Op d} {μ ν a b c e : ℝ}

def Output (F : Tests L d) (μ ν : ℝ) (X : Op d) (a b : ℝ) :=
  ∃ Y, Seed F μ Y a ∧ Done F ν (X-Y) b

theorem Output.add (h : Output F μ ν A a b) (k : Output F μ ν B c e) :
    Output F μ ν (A+B) (a+c) (b+e) := by
  obtain ⟨Y,hy,h⟩ := h
  obtain ⟨Z,hz,k⟩ := k
  exact ⟨Y+Z,Budget.add hy hz,by rw [add_sub_add_comm]; exact Budget.add h k⟩

theorem Output.zero (F : Tests L d) (μ ν : ℝ) : Output F μ ν 0 0 0 :=
  ⟨0,.zero,by rw [sub_zero]; exact Budget.zero⟩

theorem Output.kept (h : Done F ν A b) (ha : 0 ≤ a) : Output F μ ν A a b :=
  ⟨0,Budget.zero_le ha,by rwa [sub_zero]⟩

theorem Output.child (h : Seed F μ A a) (hb : 0 ≤ b) : Output F μ ν A a b :=
  ⟨A,h,by rw [sub_self]; exact Budget.zero_le hb⟩

theorem Output.mono (h : Output F μ ν A a b) (ha : a ≤ c) (hb : b ≤ e) :
    Output F μ ν A c e := by
  obtain ⟨Y,h₁,h₂⟩ := h
  exact ⟨Y,Budget.mono h₁ ha,Budget.mono h₂ hb⟩

theorem Output.sum {ι : Type} {s : Finset ι} {X : ι → Op d} {f g : ι → ℝ}
    (h : ∀ i ∈ s, Output F μ ν (X i) (f i) (g i)) :
    Output F μ ν (∑ i ∈ s, X i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Output.zero F μ ν
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem output_cone (F : Tests L d) (ν : ℝ) (A : Op d) (hm : 0 ≤ μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Cone (fun X : Op d => fun t => Output F μ ν ⁅X,A⁆ (a*t) (b*t)) := by
  have h := liftCone (budgetCone (Atom F.net (Source F) 0 μ)) (seed_cost F hm)
    ((done_bounds F).cone ν) continuous_id (fun _ _ => rfl) ha hb
  have k := h.map (T := fun X : Op d => ⁅X,A⁆) (by simp only [Ring.lie_def]; fun_prop)
    (by intro Y Z; simp only [Ring.lie_def,mul_add,add_mul]; abel) zero_le_one
  simp only [one_mul] at k
  exact k

theorem Done.neg (h : Done F μ A a) : Done F μ (-A) a := by
  apply Budget.linear h Neg.neg continuous_neg (by intro X Y; abel)
  rintro _ _ ⟨S,n,X,u,hs,hx,⟨p,hp,hk⟩,hu,rfl,rfl⟩ _
  have h₁ : SmallNorm X u → SmallNorm (-X) u := fun k i => by simpa using k i
  have h₂ : SmallNorm X (F.M*u) → SmallNorm (-X) (F.M*u) := fun k i => by simpa using k i
  have he : Kept F S n (-X) u := by
    refine ⟨p,by simpa using hp.scale (-1),?_⟩
    rcases hk with h|h
    · exact Or.inl ⟨h₁ h.1,fun he i => by simpa using (h.2 he i).scale (-1)⟩
    right
    refine ⟨h₂ h.1,fun he i => ?_⟩
    simp [Kills,(h.2 he i).1,(h.2 he i).2]
  simpa [ListCost] using (priced (μ := μ) (p := 2) hs (X := -X)
    (by simpa using hx.scale (-1)) he hu)

theorem Seed.neg (h : Seed F μ A a) : Seed F μ (-A) a := by
  apply Budget.linear h Neg.neg continuous_neg (by intro X Y; abel)
  rintro _ _ ⟨S,n,X,u,hs,hx,⟨p,hp,hk,he⟩,hu,rfl,rfl⟩ _
  have hb : Source F S n (-X) u :=
    ⟨p,by simpa using hp.scale (-1),fun i => by simpa using hk i,fun i => by simp [he]⟩
  simpa [ListCost] using (priced (μ := μ) (p := 0) hs (X := -X)
    (by simpa using hx.scale (-1)) hb hu)

end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {X : Family L d}
  {S T : Finset (Cell L)} {n m : ℕ} {c g : ℝ}

/-- A parent has a sharp number at every patch it excites. The bounds c
and g are respectively its operator budget and its generator budget. -/
structure Parent (F : Tests L d) (p : Label L) (S : Finset (Cell L)) (n : ℕ)
    (X : Family L d) (c g : ℝ) : Prop where
  size : Size F.net.D S n
  supp : Supported F.net S X
  hom : Homog F p X
  feasible : Feasible p
  active : ¬ Idle F p
  left : ∀ i, F.P * X i = 0
  sharp : ∀ i ∈ particles p, ∀ r, F.num (r+i) * X r = (p.k i:ℝ) • X r
  pos : 0 ≤ c
  norm : SmallNorm X c
  le : c ≤ g
  high : p.k ≠ 0 → F.M*c ≤ g

theorem Parent.gen (h : Parent F p S n X c g) : Maker F S n X g :=
  ⟨p,h.hom,fun i => (h.norm i).trans h.le,fun hk i =>
    (mul_le_mul_of_nonneg_left (h.norm i) F.mpos.le).trans (h.high hk)⟩

theorem Parent.gpos (h : Parent F p S n X c g) : 0 ≤ g := h.pos.trans h.le

theorem Parent.charge (h : Parent F p S n X c g) : 1 ≤ load F p :=
  load_one h.feasible h.active

def zoneCount (D : ℕ) := ((6*D+1:ℕ):ℝ)^2

theorem zoneCount_pos (D : ℕ) : 0 < zoneCount D := by unfold zoneCount; positivity

def hits (D : ℕ) (E T : Finset (Cell L)) (m : ℕ) :=
  touches E (halo (2*D*m) T)

theorem hits_card {D : ℕ} (E : Finset (Cell L)) (h : Size D T m) :
    ((hits D E T m).card:ℝ) ≤ E.card * (zoneCount D*m^2) := by
  have he := (touches_card E (halo (2*D*m) T)).trans (Nat.mul_le_mul_left _ h.zone)
  unfold hits zoneCount
  exact_mod_cast he

theorem outside {D : ℕ} {E : Finset (Cell L)} {t : Cell L} (r : Cell L)
    (h : t ∉ hits D E T m) {i : Cell L} (hi : i ∈ halo (2*D*m) (moveBy (r+t) T)) :
    i-r ∉ E := by
  intro he
  apply h
  rw [hits,mem_touches]
  rw [halo_move,← move_move,mem_move] at hi
  exact ⟨i-r,he,hi⟩

def affected (F : Tests L d) (p : Label L) := particles p ∪ flips F p

theorem affected_size (F : Tests L d) (h : Feasible p) :
    ((affected F p).card : ℝ) ≤ load F p := by
  unfold affected load
  refine le_trans (by exact_mod_cast Finset.card_union_le (particles p) (flips F p) :
    (((particles p) ∪ flips F p).card : ℝ) ≤ ((particles p).card:ℝ) + (flips F p).card) ?_
  exact add_le_add ((card_particles h).trans (le_mul_of_one_le_left (mass_nonneg p) F.Mge)) le_rfl

/-- Local annihilation on a cluster enlarged by a radius proportional to
its length. This will also be used for relative form bounds. -/
structure LocalVacua (F : Tests L d) : Prop where
  high : ∀ {S n X Z}, Size F.net.D S n → Short F n → X ∈ F.net.reg S →
    X*F.Pi = 0 → (∀ i ∈ halo (2*F.net.D*n) S, F.num i * Z = 0) → X*Z = 0
  full : ∀ {S n X Z}, Size F.net.D S n → Short F n → X ∈ F.net.reg S →
    X*F.P = 0 → (∀ i ∈ halo (2*F.net.D*n) S, F.num i * Z = 0) →
    (F.low = true → ∀ i ∈ halo (2*F.net.D*n) S, F.face i * Z = Z) → X*Z = 0

end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {X Y : Family L d}
  {S T : Finset (Cell L)} {n m : ℕ} {c g : ℝ} {A B : Op d} {t : Cell L}

theorem Kills.passive (h : Kills F.Pi A) : Passive F A := by
  have he : F.P*F.Pi = F.P := by
    have hh := congrArg star F.incl
    rwa [star_mul,show star F.Pi = F.Pi from F.pi_proj.isSelfAdjoint,
      show star F.P = F.P from F.p_proj.isSelfAdjoint] at hh
  apply Passive.of_kills
  exact ⟨by rw [← F.incl,← mul_assoc,h.1,zero_mul],by rw [← he,mul_assoc,h.2,mul_zero]⟩

theorem Passive.left (h : Passive F A) (he : F.P * B = 0) : F.P * ⁅A,B⁆ = 0 := by
  obtain ⟨z,_,_,h⟩ := h
  rw [Ring.lie_def,mul_sub,← mul_assoc,← mul_assoc,h,he,smul_mul_assoc,he,smul_zero,zero_mul,
    sub_zero]

theorem Passive.right (h : Passive F A) (he : F.P * B = 0)
    (hl : ∀ z : ℂ, (A - z • 1) * F.P = 0 → (A - z • 1)*(B*F.P) = 0) :
    Passive F ⁅A,B⁆ := by
  refine Passive.of_kills ⟨?_,h.left he⟩
  obtain ⟨z,_,h,_⟩ := h
  have hh := hl z (by rw [sub_mul,h,smul_mul_assoc,one_mul,sub_self])
  rw [sub_mul,smul_mul_assoc,one_mul] at hh
  rw [Ring.lie_def,sub_mul,mul_assoc,mul_assoc,h,Matrix.mul_smul]
  exact hh

theorem Parent.no_hit (h : Parent F p S n X c g) (hv : LocalVacua F)
    (hy : Supported F.net T Y) (hs : Size F.net.D T m) (hn : Short F m)
    (hp : ∀ i, Passive F (Y i))
    (ht : t ∉ hits F.net.D (affected F p) T m) (r : Cell L) :
    Passive F ⁅Y (r+t), X r⁆ := by
  apply (hp _).right (h.left r)
  intro z hz
  apply hv.full (hs.move (r+t)) hn
    (sub_mem (hy _) ((F.net.reg _).smul_mem (one_mem _) _)) hz
  · intro i hi
    have he : i-r ∉ particles p := fun e => outside r ht hi (Finset.mem_union_left _ e)
    simpa using (h.hom r).no_number he
  intro hl i hi
  have he : i-r ∉ flips F p := fun e => outside r ht hi (Finset.mem_union_right _ e)
  simpa using (h.hom r).no_flux hl he

theorem Parent.no_high_hit (h : Parent F p S n X c g) (hv : LocalVacua F)
    (hy : Supported F.net T Y) (hs : Size F.net.D T m) (hn : Short F m)
    (hp : ∀ i, Kills F.Pi (Y i))
    (ht : t ∉ hits F.net.D (particles p) T m) (r : Cell L) :
    Passive F ⁅Y (r+t), X r⁆ := by
  have he := (hp (r+t)).passive
  refine Passive.of_kills ⟨?_,he.left (h.left r)⟩
  have hz : Y (r+t) * F.P = 0 := by
    rw [← F.incl,← mul_assoc,(hp _).1,zero_mul]
  rw [Ring.lie_def,sub_mul,mul_assoc,mul_assoc,hz,mul_zero,sub_zero]
  refine hv.high (hs.move (r+t)) hn (hy _) (hp _).1 ?_
  exact fun i hi => by simpa using (h.hom r).no_number (outside r ht hi)

end Flow

end Parents

section FluxAction

/-! ## A linear readout of the excitation energy -/

namespace Flow
section Readout
variable {d : Type} [Fintype d] [DecidableEq d] {A X P : Op d} {r : ℝ}

def reader (X : Op d) : Op d →L[ℝ] ℝ :=
  if h : X = 0 then 0 else
    ‖X‖⁻¹ • (exists_dual_vector ℝ X (norm_ne_zero_iff.mpr h)).choose

theorem reader_self (h : X ≠ 0) : reader X X = 1 := by
  rw [reader,dite_eq_right h,smul_apply,
    (exists_dual_vector ℝ X (norm_ne_zero_iff.mpr h)).choose_spec.2]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

def energy (X A : Op d) := reader X (A*X)

theorem energy_add (X A B : Op d) : energy X (A+B) = energy X A + energy X B := by
  rw [energy,add_mul,map_add]; rfl

theorem energy_apply (h : A * X = r • X) (hne : X ≠ 0) : energy X A = r := by
  rw [energy,h,map_smul,reader_self hne,smul_eq_mul,mul_one]

theorem energy_self {z : ℂ} (h : A * X = z • X) (ha : A.IsHermitian) :
    A * X = energy X A • X := by
  by_cases hx : X = 0
  · simp [hx]
  have hh : star X * A * X = z • (star X * X) := by rw [mul_assoc,h,Matrix.mul_smul]
  have he := congrArg star hh
  rw [star_mul,star_mul,star_star,show star A = _ from ha,← mul_assoc,hh,star_smul,
    star_mul,star_star] at he
  have hz : (z.re:ℂ) = z := Complex.conj_eq_iff_re.mp
    (smul_left_injective ℂ (mt star_mul_self_eq_zero.mp hx) he.symm)
  have hr : A * X = z.re • X := by rw [← Complex.coe_smul,hz,h]
  rw [energy_apply hr hx,hr]

theorem energy_bound (h : A * X = energy X A • X) : |energy X A| ≤ ‖A‖ := by
  by_cases hx : X = 0
  · simp [hx,energy]
  have hn := norm_mul_le A X
  rw [h,norm_smul,Real.norm_eq_abs] at hn
  exact le_of_mul_le_mul_right hn (norm_pos_iff.mpr hx)

theorem central_energy (hp : IsStarProjection P) (ha : A.IsHermitian)
    (h : Commute A (X*P*star X))
    (hx : ∃ z : ℂ, P * (star X * X) * P = z • P)
    (hy : ∃ z : ℂ, P * (star X * A * X) * P = z • P) :
    A * (X*P) = energy (X*P) A • (X*P) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hy⟩ := hy
  by_cases he : a = 0
  · have hz : X * P = 0 := by
      rw [he,zero_smul] at hx
      rw [← star_mul_self_eq_zero,star_mul,show star P = P from hp.isSelfAdjoint,
        ← mul_assoc,mul_assoc P,hx]
    rw [hz,mul_zero,smul_zero]
  apply energy_self (z := b/a) _ ha
  have hf : a • (A * (X*P)) = b • (X*P) := by
    calc
      _ = A * (X * (P * (star X * X) * P)) := by rw [hx,Matrix.mul_smul,Matrix.mul_smul]
      _ = (A * (X*P*star X)) * (X*P) := by simp only [mul_assoc]
      _ = X * (P * (star X * A * X) * P) := by rw [h.eq]; simp only [mul_assoc]
      _ = _ := by rw [hy,Matrix.mul_smul]
  rw [div_eq_inv_mul,← smul_smul,← hf,inv_smul_smul₀ he]

end Readout
end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {r : Cell L} {X A B : Op d}
  {S T : Finset (Cell L)} {n m : ℕ}

def Central (F : Tests L d) (A : Op d) :=
  ∀ X, (∀ j, Commute (F.loop j) X) → Commute A X

structure Potential (F : Tests L d) (A : Op d) : Prop where
  central : Central F A
  herm : A.IsHermitian
  vac : Kills F.P A
  active : F.low = true

def FluxList (F : Tests L d) : Kind L d :=
  fun _ n Y u => Short F n ∧ SmallNorm Y u ∧ ∀ r, Potential F (Y r)

abbrev DiagonalCost (F : Tests L d) := ListCost F.net (FluxList F)

theorem Tests.loop_P (F : Tests L d) (j : Site L) : Commute (F.loop j) F.P :=
  Tests.comm_p (fun _ => F.N_loop _ _) (fun _ _ => F.W_loop _ _)

theorem Central.neutral (h : Central F A) : Neutral F A :=
  ⟨fun i => (h _ fun j => (F.N_loop i j).symm).symm,
    fun i => (h _ fun j => (F.W_loop i j).symm).symm,
    fun i => (h _ fun j => F.cycles.commute j i).symm⟩

theorem Central.range (h : Central F A) (hp : Graded F p r X) :
    Commute A (X*F.P*star X) := by
  apply h
  intro j
  change Commute (F.loop j) (X*F.P*Xᴴ)
  have hx := hp.loop j
  simpa only [bit_pair,cross_zero] using
    (hx.mul_right_comm (F.loop_P j)).mul_right (hx.star_right (F.cycles.reflect j).herm)

theorem Potential.local (h : Potential F A) (hc : Scalar F) (hp : Graded F p r X)
    (hx : X ∈ F.net.reg S) (ha : A ∈ F.net.reg T)
    (hs : Size F.net.D S n) (ht : Size F.net.D T m)
    (hn : Short F n) (hm : Short F m) :
    A * (X*F.P) = energy (X*F.P) A • (X*F.P) := by
  by_cases he : Near F.net.D S T
  · have hx' := F.net.mono (Finset.subset_union_left (s₂ := T)) hx
    have ha' := F.net.mono (Finset.subset_union_right (s₁ := S)) ha
    exact central_energy F.p_proj h.herm (h.central.range hp)
      (hc h.active _ _ _ hs hn.wide (mul_mem (star_mem hx) hx))
      (hc h.active _ _ _ (hs.glue ht he) (hn.plus hm)
        (mul_mem (mul_mem (star_mem hx') ha') hx'))
  have hz : A * (X*F.P) = 0 := by
    rw [← mul_assoc,(F.net.apart hx ha he).symm.eq,mul_assoc,h.vac.1,mul_zero]
  simp [energy,hz]

theorem Graded.pickup (h : Graded F p r X) (hp : Potential F A) :
    Graded F p r (⁅A,X⁆ - energy (X*F.P) A • X) := by
  rw [Ring.lie_def]
  exact ((h.left hp.central.neutral).sub (h.right hp.central.neutral)).sub (h.scale _)

theorem Potential.passive (h : Potential F A) (hx : F.P * X = 0)
    (he : A * (X*F.P) = energy (X*F.P) A • (X*F.P)) :
    Passive F (⁅A,X⁆ - energy (X*F.P) A • X) := by
  apply Passive.of_kills
  constructor
  · rw [sub_mul,Ring.lie_def,sub_mul,mul_assoc,mul_assoc,he,h.vac.1,mul_zero,sub_zero,
      Matrix.smul_mul,sub_self]
  rw [mul_sub,Matrix.mul_smul,hx,smul_zero,sub_zero]
  exact (Passive.of_kills h.vac).left hx

theorem DiagonalCost.ham {μ c : ℝ} (h : DiagonalCost F μ A c) : Ham F μ A c := by
  apply Budget.lift h
  rintro _ _ ⟨S,n,Y,u,hs,hy,⟨_,hk,h⟩,hu,rfl,rfl⟩ _
  exact priced hs hy (P := Term F)
    ⟨0,fun i => (h i).central.neutral.graded i,Or.inl hk⟩ hu

end Flow

namespace Flow
open Filter Topology
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {r : Cell L} {X A B : Op d}
  {S : Finset (Cell L)} {n : ℕ} {μ u : ℝ}

theorem continuous_energy (X : Op d) : Continuous (energy X) :=
  (reader X).continuous.comp (continuous_id.mul_const _)

theorem energy_sum {ι : Type} (s : Finset ι) (X : Op d) (a : ι → Op d) :
    energy X (∑ i ∈ s, a i) = ∑ i ∈ s, energy X (a i) := by
  simp only [energy,Finset.sum_mul,map_sum]

theorem DiagonalCost.energy_eq (h : DiagonalCost F μ A u) (hc : Scalar F)
    (hp : Graded F p r X) (hx : X ∈ F.net.reg S) (hs : Size F.net.D S n) (hn : Short F n) :
    A * (X*F.P) = energy (X*F.P) A • (X*F.P) := by
  apply Budget.imply h (fun Y => Y * (X*F.P) = energy (X*F.P) Y • (X*F.P))
  · simp [energy]
  · intro Y Z h k; rw [add_mul,h,k,energy_add,add_smul]
  · intro f A h ht
    exact tendsto_nhds_unique ((ht.mul_const _).congr'
      (Eventually.of_forall h)) (((continuous_energy _).continuousAt.tendsto.comp ht).smul_const _)
  rintro _ _ ⟨T,m,Y,v,ht,hy,⟨hm,_,h⟩,_,rfl,_⟩
  rw [Finset.sum_mul,energy_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => (h i).local hc hp hx (hy i) hs (ht.move i) hn hm

theorem DiagonalCost.comm (h : DiagonalCost F μ A u)
    (hb : ∀ j, Commute (F.loop j) B) : Commute A B := by
  apply Budget.imply h (fun Y => Commute Y B) (Commute.zero_left _)
    (fun _ _ a b => a.add_left b)
  · intro f A he ht
    exact tendsto_nhds_unique ((ht.mul_const _).congr'
      (Eventually.of_forall fun n => (he n).eq)) (ht.const_mul _)
  rintro _ _ ⟨_,_,_,_,_,_,⟨_,_,h⟩,_,rfl,_⟩
  exact Commute.sum_left _ _ _ fun i _ => (h i).central _ hb

end Flow

namespace Flow
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {r : Cell L} {X A : Op d} {γ : ℝ}

def violations (F : Tests L d) : Op d :=
  if F.low then ∑ i, reject (F.face i) else 0

theorem Graded.count (h : Graded F p r X) :
    violations F * (X*F.P) = ((flips F p).card:ℝ) • (X*F.P) := by
  unfold violations
  split
  · rename_i hl
    rw [Finset.sum_mul,← Equiv.sum_comp (Equiv.addLeft r)
      (fun i => reject (F.face i) * (X*F.P))]
    have hz : ∀ i ∈ Finset.univ, i ∉ flips F p →
        reject (F.face (r+i)) * (X*F.P) = 0 :=
      fun i _ hi => reject_fixed (h.no_flux hl hi)
    change (∑ i, reject (F.face (r+i)) * (X*F.P)) = _
    rw [← Finset.sum_subset (Finset.subset_univ _) hz]
    calc
      _ = ∑ _i ∈ flips F p, X*F.P := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have he := h.flux i (F.face_P hl _)
        rw [sign₂,ite_eq_right (mem_flips.mp hi).2,neg_one_smul] at he
        exact accept_fixed (by rw [neg_mul,he,neg_neg])
      _ = _ := by rw [Finset.sum_const,Nat.cast_smul_eq_nsmul]
  rename_i hl
  simp [flips,hl]

def Dominates (F : Tests L d) (γ : ℝ) (A : Op d) :=
  (2*γ) • violations F ≤ A + γ • (1:Op d)

theorem Dominates.energy (hd : Dominates F γ A) (hg : 0 ≤ γ)
    (hp : Graded F p r X) (hne : X * F.P ≠ 0) (ha : ¬ Idle F p)
    (he : A * (X*F.P) = Flow.energy (X*F.P) A • (X*F.P)) :
    γ * load F p ≤ F.M*(2*γ)*mass p + Flow.energy (X*F.P) A := by
  have h₁ : 2*γ*(flips F p).card ≤ Flow.energy (X*F.P) A + γ := by
    refine eigen_order hne hd ?_ ?_
    · rw [Matrix.smul_mul,hp.count,smul_smul]
    rw [add_mul,Matrix.smul_mul,one_mul,he,add_smul]
  have h₂ := mul_le_mul_of_nonneg_left (load_one (hp.feasible hne) ha) hg
  unfold load at *
  linarith

end Flow

end FluxAction

section PropagationBounds

namespace Flow
theorem price_pairs_half {n m : ℕ} {ε μ u v a b c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (he : 0 < ε) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a*n*m) :
    c * price 2 (μ-ε) (n+m) (b*u*v) ≤
      (2*a*b/(ε/2)) * price 2 (μ-ε/2) n u * price 2 μ m v := by
  have hh := price_pairs (μ := μ-ε/2) hn hm (half_pos he) hu hv ha hb hc
  rw [show μ-ε/2-ε/2 = μ-ε by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (price_mono (by linarith) hv le_rfl)
    (mul_nonneg (by positivity) (price_nonneg hu)))

end Flow

/-! ## Summing all translations of one family -/

namespace Flow
open Real
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {X Y : Family L d}
  {S T : Finset (Cell L)} {n m : ℕ} {c g u μ ε b : ℝ}

def grow (F : Tests L d) (p : Label L) (μ : ℝ) (n : ℕ) (c : ℝ) :=
  2*zoneCount F.net.D * load F p * price 0 μ n c

def retain (F : Tests L d) (μ ε : ℝ) (n : ℕ) (g : ℝ) :=
  (bracketCost F.net.D/(ε/2)) * price 2 (μ-ε/2) n g

theorem price_join (μ : ℝ) (n m : ℕ) (c u : ℝ) :
    price 0 μ (n+m) (c*u) = price 0 μ n c * price 0 μ m u := by
  simp only [price,pow_zero,one_mul,Nat.cast_add,mul_add,exp_add]
  ring

theorem grow_nonneg (F : Tests L d) (p : Label L) (μ : ℝ) (n : ℕ) (hc : 0 ≤ c) :
    0 ≤ grow F p μ n c := by
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (zoneCount_pos _).le)
    (load_nonneg F p)) (price_nonneg hc)

theorem retain_nonneg (F : Tests L d) (μ : ℝ) (n : ℕ) (he : 0 < ε) (hg : 0 ≤ g) :
    0 ≤ retain F μ ε n g :=
  mul_nonneg (div_nonneg (bracketCost_pos _).le (half_pos he).le) (price_nonneg hg)

theorem weighted_hits {E : Finset (Cell L)} (h : Size F.net.D T m)
    (he : (E.card:ℝ)*b ≤ load F p) (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (I : Finset (Cell L)) :
    (∑ t ∈ I, if t ∈ hits F.net.D E T m then price 0 μ (n+m) (2*c*(b*u)) else 0) ≤
      grow F p μ n c * price 2 μ m u := by
  let a := price 0 μ (n+m) (2*c*(b*u))
  have ha : 0 ≤ a := price_nonneg (by positivity)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hcard : ((I.filter (· ∈ hits F.net.D E T m)).card:ℝ) ≤
      E.card * (zoneCount F.net.D*m^2) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card fun _ ht => (Finset.mem_filter.mp ht).2))
      (hits_card E h)
  apply (mul_le_mul_of_nonneg_right hcard ha).trans
  calc
    _ = ((E.card:ℝ)*b) * (2*zoneCount F.net.D*price 0 μ n c*price 2 μ m u) := by
      simp only [a,price,Nat.cast_add,mul_add,exp_add]; ring
    _ ≤ load F p * (2*zoneCount F.net.D*price 0 μ n c*price 2 μ m u) := by
      have := zoneCount_pos F.net.D
      exact mul_le_mul_of_nonneg_right he (mul_nonneg (mul_nonneg (by positivity)
        (price_nonneg hc)) (price_nonneg hu))
    _ = _ := by unfold grow; ring

theorem Parent.count (h : Parent F p S n X c g) (he : 0 < ε)
    (hs : Size F.net.D T m) (hy : Supported F.net T Y) (hu : 0 ≤ u)
    (f : Cell L → ℝ) (hf : (∑ t ∈ contacts F.net.D S T, f t) ≤
      grow F p μ n c * price 2 μ m u)
    (hk : ∀ t ∈ contacts F.net.D S T,
      Output F μ (μ-ε) (∑ i, ⁅Y (i+t),X i⁆) (f t) (price 2 (μ-ε) (n+m) (2*g*u))) :
    Output F μ (μ-ε) ⁅∑ i, Y i, ∑ i, X i⁆
      (grow F p μ n c * price 2 μ m u) (retain F μ ε n g * price 2 μ m u) := by
  rw [h.supp.expand hy]
  refine (Output.sum hk).mono hf ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact price_pairs_half h.size.pos hs.pos he h.gpos hu (crossCount_pos _).le
    (by norm_num) (contact_count h.size hs)

end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p q : Label L} {X Y : Family L d}
  {S T E : Finset (Cell L)} {n m : ℕ} {c g u μ ε b : ℝ}

omit [NeZero L] in
theorem family_bracket {a : ℝ} (h : SmallNorm X a) (k : SmallNorm Y u)
    (ha : 0 ≤ a) (r : Cell L) :
    SmallNorm (fun i => ⁅Y (i+r),X i⁆) (2*a*u) := by
  intro i
  exact (bracket_norm _ _).trans (by rw [mul_right_comm]; gcongr; exact h _; exact k _)

theorem Parent.ordinary (h : Parent F p S n X c g) (he : 0 < ε)
    (hs : Size F.net.D T m) (hy : Supported F.net T Y) (hq : Homog F q Y)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hk : SmallNorm Y (b*u)) (hc : b*c ≤ g)
    (hw : (E.card:ℝ)*b ≤ load F p)
    (hv : Short F m → ∀ i, Passive F (Y i))
    (hn : Short F m → ∀ t ∉ hits F.net.D E T m, ∀ i, Passive F ⁅Y (i+t),X i⁆) :
    Output F μ (μ-ε) ⁅∑ i, Y i, ∑ i, X i⁆
      (grow F p μ n c * price 2 μ m u) (retain F μ ε n g * price 2 μ m u) := by
  apply h.count he hs hy hu _ (weighted_hits hs hw h.pos hb hu _)
  intro t ht
  have h₁ := h.size.glue (hs.move t) (mem_contacts.mp ht)
  have h₂ := h.supp.bracket hy t
  have h₃ := h.hom.bracket hq t
  have h₄ := family_bracket h.norm hk h.pos t
  have h₅ : SmallNorm (fun i => ⁅Y (i+t),X i⁆) (2*g*u) := by
    intro i
    exact (h₄ i).trans (by
      rw [show 2*c*(b*u) = 2*(b*c)*u by ring]; gcongr)
  have hg := h.gpos
  have hp := h.pos
  by_cases hk' : Short F m ∧ t ∈ hits F.net.D E T m
  · rw [ite_eq_left hk'.2]
    exact Output.child (priced h₁ h₂ (P := Source F)
      ⟨_,h₃,h₄,fun i => (hv hk'.1 _).left (h.left i)⟩ (by positivity))
        (price_nonneg (by positivity))
  refine Output.kept (priced h₁ h₂ (P := Kept F)
    ⟨_,h₃,Or.inl ⟨h₅,fun h' => ?_⟩⟩ (by positivity)) ?_
  · have hh := h'.le (Nat.le_add_left m n)
    exact hn hh _ fun e => hk' ⟨hh,e⟩
  split
  · exact price_nonneg (by positivity)
  exact le_rfl

theorem Parent.kept (h : Parent F p S n X c g) (hv : LocalVacua F) (he : 0 < ε)
    (hs : Size F.net.D T m) (hy : Supported F.net T Y)
    (hk : Kept F T m Y u) (hu : 0 ≤ u) :
    Output F μ (μ-ε) ⁅∑ i, Y i, ∑ i, X i⁆
      (grow F p μ n c * price 2 μ m u) (retain F μ ε n g * price 2 μ m u) := by
  obtain ⟨q,hq,hk|hk⟩ := hk
  · exact h.ordinary he hs hy hq hu zero_le_one (by rw [one_mul]; exact hk.1)
      (by rw [one_mul]; exact h.le) (E := affected F p)
      (by rw [mul_one]; exact affected_size _ h.feasible) hk.2
      fun hn _ ht => h.no_hit hv hy hs hn (hk.2 hn) ht
  by_cases he' : p.k = 0
  · apply h.count he hs hy hu (fun _ => 0)
      (by simp only [Finset.sum_const_zero]
          exact mul_nonneg (grow_nonneg _ _ _ _ h.pos) (price_nonneg hu))
    intro t ht
    have hh := family_bracket h.norm hk.1 h.pos t
    have hg := h.gpos
    refine Output.kept (priced (h.size.glue (hs.move t) (mem_contacts.mp ht))
      (h.supp.bracket hy t) (P := Kept F) ⟨_,h.hom.bracket hq t,Or.inr ⟨?_,?_⟩⟩
      (by positivity)) le_rfl
    · intro i
      have := F.mpos
      exact (hh i).trans (by
        rw [show 2*c*(F.M*u) = F.M*(2*c*u) by ring]; gcongr; exact h.le)
    intro h' i
    have hz := (hk.2 (h'.le (Nat.le_add_left m n)) (i+t)).bracket ((h.hom i).comm_pi he')
    dsimp only
    rw [show ⁅Y (i+t),X i⁆ = -⁅X i,Y (i+t)⁆ by rw [Ring.lie_def,Ring.lie_def,neg_sub]]
    exact ⟨by rw [neg_mul,hz.1,neg_zero],by rw [mul_neg,hz.2,neg_zero]⟩
  refine h.ordinary he hs hy hq hu F.mpos.le hk.1 (h.high he') (E := particles p) ?_
    (fun hn i => (hk.2 hn i).passive)
    fun hn _ ht => h.no_high_hit hv hy hs hn (hk.2 hn) ht
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (card_particles h.feasible) F.mpos.le).trans
    (le_add_of_nonneg_right (by positivity))

theorem Parent.done (h : Parent F p S n X c g) (hv : LocalVacua F)
    (hm : 0 ≤ μ) (he : 0 < ε) {A : Op d} (ha : Done F μ A u) :
    Output F μ (μ-ε) ⁅A,∑ i, X i⁆ (grow F p μ n c*u) (retain F μ ε n g*u) := by
  apply (output_cone F _ _ hm (grow_nonneg _ _ _ _ h.pos) (retain_nonneg _ _ _ he h.gpos)).of_atoms ha
  rintro _ _ ⟨T,m,Y,b,hs,hy,hk,hb,rfl,rfl⟩ _
  exact h.kept hv he hs hy hk hb

end Flow

end PropagationBounds

section Hopping

/-! ## Transfers between two local particle sectors -/

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

def transfer (q : Cell L) : Label L :=
  ⟨fun i => (if i = q then 1 else 0) - (if i = 0 then 1 else 0),0,0⟩

/-- The smaller number s controls a one-particle block, whereas v controls
the whole operator. The sum over all channels uses s only once. -/
structure Hop (F : Tests L d) (q : Cell L) (Y : Family L d) (s v : ℝ) : Prop where
  small : 0 ≤ s
  big : 0 ≤ v
  hom : Homog F (transfer q) Y
  norm : SmallNorm Y (F.M*v)
  vac : ∀ r, Kills F.Pi (Y r)
  donor : ∀ r Z, F.num r * Z = 0 → Y r * Z = 0
  sector : ∀ r Z (a b : ℝ), 0 ≤ a → 0 ≤ b →
    F.num (r+q) * Z = a • Z → F.num r * Z = b • Z →
    ‖Y r * Z‖ ≤ F.M*s*(a+b+1)*‖Z‖

def occupants (p : Label L) (q t : Cell L) : ℝ :=
  (p.k (t+q):ℝ) + (p.k t:ℝ) + 1

def quota (F : Tests L d) (p : Label L) (q t : Cell L) (c s : ℝ) :=
  if t ∈ particles p then F.M*s*occupants p q t*c else 0

variable {F : Tests L d} {p : Label L} {q t : Cell L} {X Y : Family L d}
  {S T : Finset (Cell L)} {n m : ℕ} {s v c g μ ε : ℝ}

omit [NeZero L] in
theorem Feasible.cast (h : Feasible p) (i : Cell L) : 0 ≤ (p.k i:ℝ) := by exact_mod_cast h i

omit [NeZero L] in
theorem occupants_pos (h : Feasible p) (q t : Cell L) : 0 ≤ occupants p q t :=
  add_nonneg (add_nonneg (h.cast _) (h.cast _)) zero_le_one

theorem quota_pos (F : Tests L d) (h : Feasible p) (q t : Cell L) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    0 ≤ quota F p q t c s := by
  unfold quota
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg F.mpos.le hs) (occupants_pos h q t)) hc
  exact le_rfl

theorem occupants_sum (h : Feasible p) (q : Cell L) :
    (∑ t ∈ particles p, occupants p q t) ≤ 3*mass p := by
  have he : ∑ t, (p.k (t+q):ℝ) = mass p := by
    refine (Equiv.sum_comp (Equiv.addRight q) (fun i => (p.k i : ℝ))).trans ?_
    rw [mass_sum h]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp at hi; simp [hi]).symm
  have hs : (∑ t ∈ particles p, (p.k (t+q):ℝ)) ≤ mass p :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => h.cast _).trans he.le
  unfold occupants
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← mass_sum h,Finset.sum_const,nsmul_eq_mul,
    mul_one]
  linarith [card_particles h]

theorem quota_sum (F : Tests L d) (h : Feasible p) (q : Cell L) (I : Finset (Cell L))
    (hc : 0 ≤ c) (hs : 0 ≤ s) (μ : ℝ) (n m : ℕ) :
    (∑ t ∈ I, price 0 μ (n+m) (quota F p q t c s)) ≤
      (3 * load F p * price 0 μ n c)*price 0 μ m s := by
  have hm := F.mpos
  refine (Finset.sum_le_univ_sum_of_nonneg
    (fun t => price_nonneg (quota_pos F h q t hc hs))).trans ?_
  unfold price
  rw [← Finset.mul_sum]
  unfold quota
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_mul,
    ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (occupants_sum h q) (by positivity : 0 ≤ F.M*s)) hc)
      (by positivity)).trans
  simp only [pow_zero,one_mul,Nat.cast_add,mul_add,Real.exp_add]
  have he : F.M * mass p ≤ load F p := le_add_of_nonneg_right (by positivity)
  convert mul_le_mul_of_nonneg_right he
    (show 0 ≤ 3*Real.exp (μ*n)*Real.exp (μ*m)*c*s by positivity) using 1 <;> ring

theorem target_active (ht : t ∈ particles p) (hk : t+q ∉ particles p) :
    t+q ∈ particles ((transfer q).move t + p) := by
  have he : q ≠ 0 := by rintro rfl; simp_all
  simp at hk
  rw [mem_particles]
  change ((if t+q-t = q then 1 else 0) - (if t+q-t = 0 then 1 else 0) + p.k (t+q)) ≠ 0
  simp [he,hk]

end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {q t : Cell L} {X Y : Family L d}
  {S T : Finset (Cell L)} {n m : ℕ} {s v c g μ ε : ℝ}

theorem Kills.on_code (h : Kills F.Pi (Y t)) : Kills F.P (Y t) := by
  have he : F.P*F.Pi = F.P := by
    have hh := congrArg star F.incl
    rwa [star_mul,show star F.Pi = F.Pi from F.pi_proj.isSelfAdjoint,
      show star F.P = F.P from F.p_proj.isSelfAdjoint] at hh
  exact ⟨by rw [← F.incl,← mul_assoc,h.1,zero_mul],by rw [← he,mul_assoc,h.2,mul_zero]⟩

/-- On an empty target the child lock enforces emptiness of the input.
On an occupied target this is already controlled by the parent's sector. -/
theorem Parent.sector (h : Parent F p S n X c g) (hy : Hop F q Y s v)
    (ht : t ∈ particles p) (i : Cell L) {E : Op d}
    (he : Lock F ((transfer q).move t + p) i E) :
    ‖Y (i+t) * X i * E‖ ≤ quota F p q t c s := by
  have hs : F.num (i+t) * (X i * E) = (p.k t:ℝ) • (X i * E) := by
    rw [← mul_assoc,h.sharp t ht i,Matrix.smul_mul]
  have hd : F.num (i+t+q) * (X i * E) = (p.k (t+q):ℝ) • (X i * E) := by
    rw [add_assoc]
    by_cases hk : t+q ∈ particles p
    · rw [← mul_assoc,h.sharp _ hk i,Matrix.smul_mul]
    exact (h.hom i).number (t+q) (lock_num he (target_active ht hk))
  rw [quota,ite_eq_left ht,mul_assoc]
  exact (hy.sector (i+t) _ _ _ (h.feasible.cast _) (h.feasible.cast _) hd hs).trans
    (mul_le_mul_of_nonneg_left ((proj_mul_right he.proj _).trans (h.norm i))
      (mul_nonneg (mul_nonneg F.mpos.le hy.small) (occupants_pos h.feasible q t)))

theorem Parent.successor (h : Parent F p S n X c g) (ha : Access F)
    (hy : Hop F q Y s v) (hs : Supported F.net T Y) (t : Cell L) :
    ∃ U, Supported F.net (S ∪ moveBy t T) U ∧ Homog F ((transfer q).move t + p) U ∧
      SmallNorm U (quota F p q t c s) ∧ SmallNorm U (F.M*v*c) ∧
      (∀ i, F.P * U i = 0) ∧ ∀ i, U i * F.P = Y (i+t) * X i * F.P := by
  by_cases ht : t ∈ particles p
  · let Z := fun i => Y (i+t)*X i
    have hz : Supported F.net (S ∪ moveBy t T) Z :=
      fun i => mul_mem ((hs.shift t).mono Finset.subset_union_right i)
        (h.supp.mono Finset.subset_union_left i)
    have hk : Homog F ((transfer q).move t + p) Z :=
      fun i => (hy.hom.shift t i).times (h.hom i)
    choose E he using lock_exists F ((transfer q).move t + p)
    refine ⟨fun i => Z i * E i,fun i => ha.product (hk i) (hz i) (he i),
      fun i => (hk i).right (lock_neutral (he i)),
      fun i => h.sector hy ht i (he i),?_,?_,?_⟩
    · intro i
      exact (proj_mul_right (he i).proj _).trans
        ((norm_mul_le _ _).trans (mul_le_mul (hy.norm _) (h.norm _) (norm_nonneg _)
          (mul_nonneg F.mpos.le hy.big)))
    · intro i
      dsimp only [Z]
      rw [← mul_assoc,← mul_assoc,(hy.vac _).on_code.2,zero_mul,zero_mul]
    intro i
    dsimp only [Z]
    rw [mul_assoc _ (E i),lock_vac (he _)]
  have hv := hy.big
  have hc := h.pos
  have hm := F.mpos
  refine ⟨0,fun i => zero_mem _,fun i => Graded.zero _ _ _,fun i => ?_,
    fun i => ?_,fun i => by simp,fun i => ?_⟩
  · simpa using quota_pos F h.feasible q t h.pos hy.small
  · simp only [Pi.zero_apply,norm_zero]
    positivity
  rw [Pi.zero_apply,zero_mul,mul_assoc,hy.donor _ _ ((h.hom i).no_number ht)]

end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {q t : Cell L} {X Y : Family L d}
  {S T : Finset (Cell L)} {n m : ℕ} {s v c g μ ε : ℝ}

theorem Parent.hop_at (h : Parent F p S n X c g) (ha : Access F)
    (hy : Hop F q Y s v) (hs : Supported F.net T Y) (ht : Size F.net.D T m)
    (hr : t ∈ contacts F.net.D S T) (μ ν : ℝ) :
    Output F μ ν (∑ i, ⁅Y (i+t),X i⁆)
      (price 0 μ (n+m) (quota F p q t c s)) (price 2 ν (n+m) (3*g*v)) := by
  have h₁ := h.size.glue (ht.move t) (mem_contacts.mp hr)
  have h₂ := h.supp.bracket hs t
  have h₃ := h.hom.bracket hy.hom t
  have h₄ := family_bracket h.norm hy.norm h.pos t
  have hp := quota_pos F h.feasible q t h.pos hy.small
  have hv := hy.big
  have hg := h.gpos
  have hc := h.pos
  have hm := F.mpos
  by_cases he : p.k = 0
  · refine Output.kept (priced h₁ h₂ (P := Kept F)
      ⟨_,h₃,Or.inr ⟨?_,?_⟩⟩ (by positivity)) (price_nonneg hp)
    · intro i
      exact (h₄ i).trans (by
        rw [show 2*c*(F.M*v) = F.M*(2*c*v) by ring]
        gcongr <;> first | exact h.le | norm_num)
    intro _ i
    have hz := (hy.vac (i+t)).bracket ((h.hom i).comm_pi he)
    dsimp only
    rw [show ⁅Y (i+t),X i⁆ = -⁅X i,Y (i+t)⁆ by rw [Ring.lie_def,Ring.lie_def,neg_sub]]
    exact ⟨by rw [neg_mul,hz.1,neg_zero],by rw [mul_neg,hz.2,neg_zero]⟩
  obtain ⟨U,hu,hu',h₅,h₆,h₇,h₈⟩ := h.successor ha hy hs t
  refine ⟨_,priced h₁ hu (P := Source F) ⟨_,hu',h₅,h₇⟩ hp,?_⟩
  rw [← Finset.sum_sub_distrib]
  refine priced h₁ (fun i => sub_mem (h₂ i) (hu i)) (P := Kept F)
    ⟨_,fun i => (h₃ i).sub (hu' i),Or.inl ⟨?_,?_⟩⟩ (by positivity)
  · intro i
    apply (norm_sub_le _ _).trans
    apply (add_le_add (h₄ i) (h₆ i)).trans
    rw [show 2*c*(F.M*v)+F.M*v*c = 3*(F.M*c)*v by ring]
    gcongr; exact h.high he
  intro _ i
  apply Passive.of_kills
  have hz := (hy.vac (i+t)).on_code
  constructor
  · dsimp only
    rw [sub_mul,Ring.lie_def,sub_mul,mul_assoc (X i),hz.1,mul_zero,sub_zero,h₈,sub_self]
  dsimp only
  rw [mul_sub,(hy.vac (i+t)).passive.left (h.left i),h₇,sub_zero]

theorem Parent.hop (h : Parent F p S n X c g) (ha : Access F)
    (hy : Hop F q Y s v) (hs : Supported F.net T Y) (ht : Size F.net.D T m)
    (he : 0 < ε) :
    Output F μ (μ-ε) ⁅∑ i, Y i, ∑ i, X i⁆
      ((3*load F p*price 0 μ n c)*price 0 μ m s)
      ((2*retain F μ ε n g)*price 2 μ m v) := by
  rw [h.supp.expand hs]
  refine (Output.sum (fun t ht' => h.hop_at ha hy hs ht ht' _ _)).mono
    (quota_sum F h.feasible _ _ h.pos hy.small _ _ _) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hh := price_pairs_half (μ := μ) h.size.pos ht.pos he h.gpos hy.big (crossCount_pos _).le
    (by norm_num : (0:ℝ) ≤ 3) (contact_count h.size ht)
  apply hh.trans
  have hp := price_nonneg (p := 2) (μ := μ-ε/2) (n := n) h.gpos
  have hq := price_nonneg (p := 2) (μ := μ) (n := m) hy.big
  unfold retain bracketCost
  rw [← mul_assoc 2]
  apply mul_le_mul_of_nonneg_right _ hq
  apply mul_le_mul_of_nonneg_right _ hp
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (half_pos he).le
  linarith [crossCount_pos F.net.D]

end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {X : Family L d} {S : Finset (Cell L)}
  {n : ℕ} {μ ν δ ε C c g : ℝ} {A : Op d}

def Jump (F : Tests L d) (μ δ C : ℝ) (A : Op d) (u : ℝ) :=
  ∃ S m Y q s v, Size F.net.D S m ∧ Supported F.net S Y ∧ Hop F q Y s v ∧
    price 0 μ m s ≤ δ*u ∧ price 2 μ m v ≤ C*u ∧ A = ∑ i, Y i

def Hopping (F : Tests L d) (μ δ C : ℝ) (A : Op d) := Budget (Jump F μ δ C) A 1

theorem Hopping.lower (h : Hopping F μ δ C A) (hν : ν ≤ μ) : Hopping F ν δ C A := by
  apply Budget.lift h
  rintro _ u ⟨S,m,Y,q,s,v,hs,hy,hk,hd,hc,rfl⟩ hu
  exact Budget.atom ⟨S,m,Y,q,s,v,hs,hy,hk,
    (price_mono hν hk.small le_rfl).trans hd,(price_mono hν hk.big le_rfl).trans hc,rfl⟩ hu

theorem Hopping.ham (h : Hopping F μ δ C A) (hc : 0 ≤ C) : Ham F μ A C := by
  rw [← mul_one C]
  apply Budget.map h id continuous_id (fun _ _ => rfl) hc
  rintro _ u ⟨S,m,Y,q,s,v,hs,hy,hk,_,he,rfl⟩ _
  exact Budget.mono (priced hs hy (P := Term F)
    ⟨_,hk.hom,Or.inr ⟨hk.norm,fun _ => hk.vac⟩⟩ hk.big) he

theorem Parent.hopping (h : Parent F p S n X c g) (ha : Access F)
    (hm : 0 ≤ μ) (he : 0 < ε) (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (hk : Hopping F μ δ C A) :
    Output F μ (μ-ε) ⁅A,∑ i, X i⁆
      ((3*load F p*price 0 μ n c)*δ)
      ((2*retain F μ ε n g)*C) := by
  have h₁ : 0 ≤ 3*load F p*price 0 μ n c :=
    mul_nonneg (mul_nonneg (by norm_num) (load_nonneg _ _)) (price_nonneg h.pos)
  have h₂ : 0 ≤ 2*retain F μ ε n g := mul_nonneg zero_le_two (retain_nonneg _ _ _ he h.gpos)
  have H := output_cone F (μ-ε) (∑ i, X i) hm (mul_nonneg h₁ hd) (mul_nonneg h₂ hc)
  rw [← mul_one (3*load F p*price 0 μ n c*δ), ← mul_one (2*retain F μ ε n g*C)]
  apply H.of_atoms hk
  rintro _ u ⟨T,m,Y,q,s,v,ht,hy,hop,hb,hv,rfl⟩ _
  rw [mul_assoc _ δ,mul_assoc _ C]
  exact (h.hop ha hop hy ht he).mono (mul_le_mul_of_nonneg_left hb h₁)
    (mul_le_mul_of_nonneg_left hv h₂)

end Flow

end Hopping

section FluxRemainder

/-! ## The diagonal commutator has only one active scalar per translate -/

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {X Y : Family L d}
  {A B : Op d} {S T : Finset (Cell L)} {n m : ℕ} {μ ε g c u : ℝ}

def actionEnergy (F : Tests L d) (X : Family L d) (A : Op d) :=
  ∑ i, energy (X i*F.P) A • X i

def adjustment (F : Tests L d) (X A : Op d) := ⁅A,X⁆ - energy (X*F.P) A • X

theorem adjustment_sum (F : Tests L d) (X : Family L d) (A : Op d) :
    ⁅A,∑ i, X i⁆ - actionEnergy F X A = ∑ i, adjustment F (X i) A := by
  simp only [actionEnergy,adjustment,Ring.lie_def,Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul]

theorem adjustment_expand (F : Tests L d) (X Y : Family L d)
    (h : Supported F.net S X) (k : Supported F.net T Y) (hy : ∀ r, Potential F (Y r)) :
    ⁅∑ j, Y j, ∑ i, X i⁆ - actionEnergy F X (∑ j, Y j) =
      ∑ t ∈ contacts F.net.D S T, ∑ i, adjustment F (X i) (Y (i+t)) := by
  rw [adjustment_sum]
  have he (i) : adjustment F (X i) (∑ j, Y j) =
      ∑ t, adjustment F (X i) (Y (i+t)) := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft i)
      (fun j => adjustment F (X i) (Y j))).symm
    simp only [adjustment,Ring.lie_def,Finset.sum_sub_distrib,Finset.sum_mul,
      Finset.mul_sum,energy_sum,Finset.sum_smul]
  simp only [he]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht =>
    Finset.sum_eq_zero fun i _ => ?_
  have hc := (h.disjoint k ht i).symm
  have hz : Y (i+t) * (X i*F.P) = 0 := by
    rw [← mul_assoc,hc.eq,mul_assoc,(hy _).vac.1,mul_zero]
  simp [adjustment,Ring.lie_def,hc.eq,energy,hz]

theorem Potential.norm (_h : Potential F A)
    (he : A * (B*F.P) = energy (B*F.P) A • (B*F.P)) :
    ‖adjustment F B A‖ ≤ 3*‖B‖*‖A‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add (bracket_norm _ _) (mul_le_mul_of_nonneg_right
    (energy_bound he) (norm_nonneg B))).trans
  exact le_of_eq (by ring)

theorem Parent.adjustment (h : Parent F p S n X c g) (hc : Scalar F) (hn : Short F n)
    (hy : Supported F.net T Y) (hs : Size F.net.D T m)
    (hq : FluxList F T m Y u) {t : Cell L} (_ht : t ∈ contacts F.net.D S T) :
    Kept F (S ∪ moveBy t T) (n+m)
      (fun i => Flow.adjustment F (X i) (Y (i+t))) (3*g*u) := by
  have he (i) := (hq.2.2 (i+t)).local hc (h.hom i) (h.supp i) (hy (i+t))
    (h.size.move i) (hs.move (i+t)) hn hq.1
  refine ⟨p,fun i => (h.hom i).pickup (hq.2.2 _),Or.inl ⟨?_,?_⟩⟩
  · intro i
    apply ((hq.2.2 (i+t)).norm (he i)).trans
    have hg := h.gpos
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h.gen.norm _) (by norm_num))
      (hq.2.1 _) (norm_nonneg _) (by positivity)
  exact fun _ i => (hq.2.2 _).passive (h.left i) (he i)

theorem Parent.potential (h : Parent F p S n X c g) (hc : Scalar F) (hn : Short F n)
    (he : 0 < ε) (ha : DiagonalCost F μ A u) :
    Done F (μ-ε) (⁅A,∑ i, X i⁆ - actionEnergy F X A) (2*retain F μ ε n g*u) := by
  apply Budget.map ha (fun B => ⁅B,∑ i, X i⁆ - actionEnergy F X B) _ _
    (mul_nonneg zero_le_two (retain_nonneg _ _ _ he h.gpos))
  · rintro _ _ ⟨T,m,Y,v,hs,hy,hq,hv,rfl,rfl⟩ _
    rw [adjustment_expand F X Y h.supp hy hq.2.2]
    have hg := h.gpos
    refine Budget.mono (Budget.finite_sum (a := price 2 (μ-ε) (n+m) (3*g*v)) ?_) ?_
    · intro t ht
      exact priced (h.size.glue (hs.move t) (mem_contacts.mp ht))
        (fun i => sub_mem (h.supp.bracket hy t i)
          (mem_real _ ((h.supp.mono Finset.subset_union_left) i) _))
        (h.adjustment hc hn hy hs hq ht) (by positivity)
    have hh := price_pairs_half (μ := μ) h.size.pos hs.pos he hg hv (crossCount_pos _).le
      (by norm_num : (0:ℝ) ≤ 3) (contact_count h.size hs)
    apply hh.trans
    have hp := price_nonneg (p := 2) (μ := μ-ε/2) (n := n) hg
    have hq := price_nonneg (p := 2) (μ := μ) (n := m) hv
    unfold retain bracketCost
    rw [← mul_assoc 2]
    apply mul_le_mul_of_nonneg_right _ hq
    apply mul_le_mul_of_nonneg_right _ hp
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (half_pos he).le
    linarith [crossCount_pos F.net.D]
  · simp only [actionEnergy,energy,Ring.lie_def]
    fun_prop
  intro U V
  simp only [actionEnergy,Ring.lie_def,energy_add,add_smul,Finset.sum_add_distrib,mul_add,add_mul]
  abel

end Flow

end FluxRemainder

section LocalInverse

/-! ## Patch energies and a bounded local inverse -/

namespace Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

structure Patches (F : Tests L d) (H : Family L d) (γ B : ℝ) : Prop where
  sup : Supported F.net {0} H
  bound : SmallNorm H (F.M * B)
  active : ∀ {i A S}, A ∈ F.net.reg S → ¬ Commute (F.num i) A → H i ∈ F.net.reg S
  neutral : ∀ i, Neutral F (H i)
  herm : ∀ i, (H i).IsHermitian
  lower : ∀ i, (F.M*(2*γ)) • F.num i ≤ H i
  kill : ∀ i A, F.num i * A = 0 → H i * A = 0

def restricted (H : Family L d) (p : Label L) (r : Cell L) :=
  ∑ i ∈ particles p, H (r+i)

/-- Subtracting a known lower bound on each active patch and adding it back as a scalar on
the target sector yields a lower bound on the entire Hilbert space, avoiding subspace-only
inverses and any choice of spectral basis. -/
def adjusted (F : Tests L d) (H : Family L d) (p : Label L) (r : Cell L) (γ ψ : ℝ) :=
  (∑ i ∈ particles p, (H (r+i) - (F.M*(2*γ)) • F.num (r+i))) +
    (F.M*(2*γ)*mass p + ψ) • (1:Op d)

variable {F : Tests L d} {H : Family L d} {p : Label L} {r : Cell L}
  {A X : Op d} {S : Finset (Cell L)} {γ B ψ μ u : ℝ}

theorem Tests.num_neutral (F : Tests L d) (i : Cell L) : Neutral F (F.num i) :=
  ⟨fun j => F.N_N j i,fun j => (F.N_W i j).symm,fun j => (F.N_loop i j).symm⟩

theorem Patches.vac (h : Patches F H γ B) (i : Cell L) : Kills F.Pi (H i) := by
  have hz := h.kill i _ (F.num_Pi i)
  have he := congrArg star hz
  rw [star_mul,star_zero,show star (H i) = H i from h.herm i,
    show star F.Pi = F.Pi from F.pi_proj.isSelfAdjoint] at he
  exact ⟨hz,he⟩

theorem Patches.action (h : Patches F H γ B) : Homog F 0 H :=
  fun i => (h.neutral i).graded i

theorem Patches.ham (h : Patches F H γ B) (hb : 0 ≤ B) (μ : ℝ) :
    Ham F μ (∑ i, H i) (price 2 μ 1 B) :=
  priced (Size.one _ _) h.sup (P := Term F)
    ⟨0,h.action,Or.inr ⟨h.bound,fun _ => h.vac⟩⟩ hb

theorem Patches.adjusted_mem (h : Patches F H γ B) (hc : Access F)
    (hx : X ∈ F.net.reg S) (hp : Graded F p r X) (hn : X ≠ 0) (ψ : ℝ) :
    adjusted F H p r γ ψ ∈ F.net.reg S := by
  apply add_mem _ (mem_real _ (one_mem _) _)
  exact sum_mem fun _ hi => sub_mem (h.active hx (hp.active hn hi))
    (mem_real _ (hc.num hx (hp.active hn hi)) _)

theorem adjusted_comm (h : ∀ i, Commute X (F.num i)) (k : ∀ i, Commute X (H i))
    (p : Label L) (r : Cell L) (γ ψ : ℝ) : Commute X (adjusted F H p r γ ψ) :=
  (Commute.sum_right _ _ _ fun _ _ =>
    (k _).sub_right ((h _).smul_right _)).add_right ((Commute.one_right _).smul_right _)

theorem Patches.adjusted_lower (h : Patches F H γ B)
    (he : γ * load F p ≤ F.M*(2*γ)*mass p + ψ) (r : Cell L) :
    (γ * load F p) • (1:Op d) ≤ adjusted F H p r γ ψ := by
  apply (smul_le_smul_of_nonneg_right he zero_le_one).trans
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h.lower _))

theorem Patches.inverse_neutral (h : Patches F H γ B) (p : Label L) (r : Cell L)
    (hu : IsUnit (adjusted F H p r γ ψ)) :
    Neutral F (adjusted F H p r γ ψ)⁻¹ :=
  ⟨fun i => commute_inv (adjusted_comm (F.N_N i) (fun j => (h.neutral j).particle i)
    _ _ _ _) hu,
    fun i => commute_inv (adjusted_comm (fun j => (F.N_W j i).symm)
      (fun j => (h.neutral j).face i) _ _ _ _) hu,
    fun i => commute_inv (adjusted_comm (fun j => (F.N_loop j i).symm)
      (fun j => (h.neutral j).loop i) _ _ _ _) hu⟩

theorem adjusted_action (F : Tests L d) (H : Family L d) (p : Label L) (r : Cell L)
    (γ ψ : ℝ) (hp : Feasible p)
    (h : ∀ i ∈ particles p, F.num (r+i) * A = (p.k i:ℝ) • A) :
    adjusted F H p r γ ψ * A = restricted H p r * A + ψ • A := by
  have hh : (∑ i ∈ particles p, F.num (r+i)) * A = mass p • A := by
    rw [Finset.sum_mul, mass_sum hp,Finset.sum_smul]
    exact Finset.sum_congr rfl h
  rw [adjusted,Finset.sum_sub_distrib,← Finset.smul_sum,add_mul,sub_mul,
    Matrix.smul_mul,hh,Matrix.smul_mul,one_mul,add_smul,smul_smul,restricted]
  abel

end Flow

namespace Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

/-- Response to one translated source. R is the part that has been
cancelled on the right. Keeping R separate gives a bound independent of
the upper end of the spectrum. -/
structure Response (F : Tests L d) (H : Family L d) (Φ : Op d) (p : Label L) (r : Cell L)
    (S : Finset (Cell L)) (X Y R : Op d) (u c : ℝ) : Prop where
  loc : Y ∈ F.net.reg S
  hom : Graded F p r Y
  norm : ‖Y‖ ≤ c
  left : F.P * Y = 0
  sharp : ∀ i ∈ particles p, F.num (r+i) * Y = (p.k i:ℝ) • Y
  right : ∀ i ∈ particles p, Y * H (r+i) = 0
  residue : R ∈ F.net.reg S
  grade : Graded F p r R
  size : ‖R‖ ≤ u
  output : F.P * R = 0
  input : R * F.P = X * F.P
  equation : restricted H p r * Y + energy (Y*F.P) Φ • Y = R

variable {F : Tests L d} {H : Family L d} {p : Label L} {r : Cell L}
  {X Y Φ : Op d} {S : Finset (Cell L)} {γ B μ u v : ℝ} {n : ℕ}

theorem response_zero (F : Tests L d) (H : Family L d) (Φ : Op d) (p : Label L)
    (r : Cell L) (S : Finset (Cell L)) (h : X * F.P = 0) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Response F H Φ p r S X 0 0 u v := by
  refine ⟨zero_mem _,Graded.zero _ _ _,by simpa,by simp,?_,?_,zero_mem _,
    Graded.zero _ _ _,by simpa,by simp,by rw [h,zero_mul],by simp⟩ <;> simp

theorem Patches.response (h : Patches F H γ B) (hg : 0 < γ)
    (hc : Access F) (hs : Scalar F) (hd : Dominates F γ Φ)
    (hq : DiagonalCost F μ Φ v)
    (hw : Size F.net.D S n) (hn : Short F n) (hp : Graded F p r X)
    (ha : ¬ Idle F p) (hx : X ∈ F.net.reg S) (hu : ‖X‖ ≤ u) (he : X * F.P ≠ 0) :
    ∃ Y R, Response F H Φ p r S X Y R u ((γ*load F p)⁻¹*u) := by
  obtain ⟨E,hl⟩ := lock_exists F p r
  have hf := hp.feasible he
  have ht : X ≠ 0 := by rintro rfl; simp at he
  let R := X * E
  have hR : R ∈ F.net.reg S := hc.product hp hx hl
  have hr : F.P * R = 0 := hp.left_zero ha hl
  have h₀ : R * F.P = X * F.P := by rw [show R = X*E from rfl,mul_assoc,lock_vac hl]
  have h₁ := (proj_mul_right hl.proj X).trans hu
  have h₂ : Graded F p r R := hp.right (lock_neutral hl)
  have h₃ : Φ * (X*F.P) = energy (X*F.P) Φ • (X*F.P) :=
    hq.energy_eq hs hp hx hw hn
  let ψ := energy (X*F.P) Φ
  let D := adjusted F H p r γ ψ
  have hpos : 0 < γ*load F p := mul_pos hg (zero_lt_one.trans_le (load_one hf ha))
  have hD : (γ*load F p) • (1:Op d) ≤ D :=
    h.adjusted_lower (hd.energy hg.le hp he ha h₃) _
  have hunit := (pos_given hpos hD).isUnit
  have hneu : Neutral F D⁻¹ := h.inverse_neutral p r hunit
  let Y := D⁻¹ * R
  have hy : D * Y = R := by
    rw [show Y = _ from (rfl : Y = D⁻¹ * R),← mul_assoc,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit),one_mul]
  have hYP : Y * F.P = D⁻¹ * (X*F.P) := by rw [show Y = D⁻¹ * R from rfl,mul_assoc,h₀]
  have hk : Y * F.P ≠ 0 := by
    intro he'
    apply he
    rw [← h₀,← hy,mul_assoc,he',mul_zero]
  have hf' : energy (Y*F.P) Φ = ψ := by
    apply energy_apply _ hk
    rw [hYP,← mul_assoc,(hq.comm hneu.loop).eq,mul_assoc,h₃,Matrix.mul_smul]
  have hsharp (i) (hi : i ∈ particles p) : F.num (r+i)*Y = (p.k i:ℝ) • Y := by
    unfold Y
    rw [← mul_assoc,(hneu.particle _).eq,mul_assoc,
      show F.num (r+i)*R = _ from hp.number i (lock_num hl hi),Matrix.mul_smul]
  refine ⟨Y,R, mul_mem (inv_mem _ (h.adjusted_mem hc hx hp ht _) hunit) hR,
    h₂.left hneu,(norm_mul_le _ _).trans (mul_le_mul (inverse_norm hpos hD) h₁
      (norm_nonneg _) (by positivity)),?_,hsharp,?_,hR,h₂,h₁,hr,h₀,?_⟩
  · have comm := Tests.comm_p hneu.particle (fun _ => hneu.face)
    rw [show Y = D⁻¹*R from rfl,← mul_assoc,comm.symm.eq,mul_assoc,hr,mul_zero]
  · intro i hi
    have hj := congrArg star (h.kill (r+i) E (lock_num hl hi))
    rw [star_mul,show star E = _ from hl.proj.isSelfAdjoint,
      show star (H (r+i)) = _ from h.herm _,star_zero] at hj
    rw [show Y = D⁻¹*(X*E) from rfl,mul_assoc,mul_assoc,hj,mul_zero,mul_zero]
  rw [hf',← adjusted_action F H p r γ ψ hf hsharp]
  exact hy

end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H X : Family L d} {p : Label L} {Φ : Op d}
  {S : Finset (Cell L)} {γ B μ u v ν : ℝ} {n : ℕ}

/-- All translates share the same denominator bound. A translate killed
on the vacuum is assigned zero response, even if another one is active. -/
theorem Patches.assemble (h : Patches F H γ B) (hg : 0 < γ)
    (hc : Access F) (hs : Scalar F) (hd : Dominates F γ Φ) (hq : DiagonalCost F μ Φ v)
    (hw : Size F.net.D S n) (hn : Short F n) (hp : Homog F p X) (ha : ¬ Idle F p)
    (hf : Feasible p) (hx : Supported F.net S X) (hnorm : SmallNorm X u)
    (hu : 0 ≤ u) (hl : ∀ i, F.P * X i = 0) :
    ∃ Y R : Family L d, Parent F p S n Y ((γ*load F p)⁻¹*u) (γ⁻¹*u) ∧
      (∀ i, Response F H Φ p i (moveBy i S) (X i) (Y i) (R i) u ((γ*load F p)⁻¹*u)) ∧
      Done F ν ((∑ i, X i) - ∑ i, R i) (2*price 2 ν n u) := by
  have h₁ := load_one hf ha
  have h₂ : 0 < load F p := zero_lt_one.trans_le h₁
  have H₀ (i) : ∃ A R, Response F H Φ p i (moveBy i S) (X i) A R u ((γ*load F p)⁻¹*u) := by
    by_cases he : X i * F.P = 0
    · exact ⟨0,0,response_zero _ _ _ _ _ _ he hu (by positivity)⟩
    exact h.response hg hc hs hd hq (hw.move i) hn (hp i) ha (hx i) (hnorm i) he
  choose Y R hr using H₀
  refine ⟨Y,R,⟨hw,fun i => (hr i).loc,fun i => (hr i).hom,hf,ha,
    fun i => (hr i).left, fun j hj i => (hr i).sharp j hj,by positivity,fun i => (hr i).norm,
    ?_,?_⟩,hr,?_⟩
  · gcongr
    exact le_mul_of_one_le_right hg.le h₁
  · intro hk
    have := F.mpos
    have he : F.M*(γ*load F p)⁻¹ ≤ γ⁻¹ := by
      field_simp
      exact load_high F hf hk
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hu
  rw [← Finset.sum_sub_distrib,show 2*price 2 ν n u = price 2 ν n (2*u) by unfold price; ring]
  refine priced hw (fun i => sub_mem (hx i) (hr i).residue) (P := Kept F)
    ⟨p,fun i => (hp i).sub (hr i).grade,Or.inl ⟨?_,?_⟩⟩ (by positivity)
  · intro i
    exact (norm_sub_le _ _).trans ((add_le_add (hnorm i) (hr i).size).trans (two_mul _).symm.le)
  intro _ i
  apply Passive.of_kills
  constructor
  · dsimp only; rw [sub_mul,(hr i).input,sub_self]
  dsimp only; rw [mul_sub,hl,(hr i).output,sub_zero]

end Flow

end LocalInverse

section GenerationBounds

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H X Y R : Family L d} {p : Label L} {Φ : Op d}
  {S : Finset (Cell L)} {γ B μ ε u c g : ℝ} {n : ℕ} {t : Cell L}

theorem Parent.passive_patch (h : Parent F p S n Y c g)
    (hk : Patches F H γ B) (hb : 0 ≤ B) (ht : t ∉ particles p) :
    Kept F (S ∪ moveBy t {0}) (n+1) (fun i => ⁅H (i+t),Y i⁆) (2*g*B) := by
  refine ⟨_,h.hom.bracket hk.action t,?_⟩
  have hh := family_bracket h.norm hk.bound h.pos t
  have hc := h.pos
  have hm := F.mpos
  by_cases he : p.k = 0
  · right
    refine ⟨?_,?_⟩
    · intro i
      exact (hh i).trans (by rw [show 2*c*(F.M*B) = F.M*(2*c*B) by ring]; gcongr; exact h.le)
    intro _ i
    have hz := (hk.vac (i+t)).bracket ((h.hom i).comm_pi he)
    dsimp only
    rw [show ⁅H (i+t),Y i⁆ = -⁅Y i,H (i+t)⁆ by rw [Ring.lie_def,Ring.lie_def,neg_sub]]
    exact ⟨by rw [neg_mul,hz.1,neg_zero],by rw [mul_neg,hz.2,neg_zero]⟩
  left
  constructor
  · intro i
    exact (hh i).trans (by
      rw [show 2*c*(F.M*B) = 2*(F.M*c)*B by ring]
      gcongr; exact h.high he)
  intro _ i
  apply Passive.of_kills
  have hz := (hk.vac (i+t)).on_code
  constructor
  · dsimp only
    rw [Ring.lie_def,sub_mul,mul_assoc,mul_assoc,hz.1,mul_zero,sub_zero]
    exact hk.kill _ _ ((h.hom i).no_number ht)
  exact (hk.vac _).passive.left (h.left i)

theorem Parent.remote_patches (h : Parent F p S n Y c g)
    (hk : Patches F H γ B) (hb : 0 ≤ B) (he : 0 < ε) :
    Done F (μ-ε) (∑ t ∈ Finset.univ \ particles p, ∑ i, ⁅H (i+t),Y i⁆)
      (retain F μ ε n g * price 2 μ 1 B) := by
  let I := (Finset.univ \ particles p) ∩ contacts F.net.D S {0}
  have hsub : I ⊆ Finset.univ \ particles p := Finset.inter_subset_left
  have hfar (t : Cell L) (ht : t ∈ Finset.univ \ particles p) (hi : t ∉ I) :
      (∑ i, ⁅H (i+t),Y i⁆) = 0 := by
    have he : t ∉ contacts F.net.D S {0} := fun e => hi (Finset.mem_inter.mpr ⟨ht,e⟩)
    exact Finset.sum_eq_zero fun _ _ => sub_eq_zero.mpr (h.supp.disjoint hk.sup he _).symm.eq
  rw [← Finset.sum_subset hsub hfar]
  have hg := h.gpos
  refine Budget.mono (Budget.finite_sum (a := price 2 (μ-ε) (n+1) (2*g*B)) ?_) ?_
  · intro t ht
    obtain ⟨ht',hc⟩ := Finset.mem_inter.mp ht
    exact priced (h.size.glue ((Size.one _ _).move t) (mem_contacts.mp hc))
      (h.supp.bracket hk.sup t) (h.passive_patch hk hb (Finset.mem_sdiff.mp ht').2)
      (by positivity)
  exact price_pairs_half h.size.pos Nat.one_pos he hg hb (crossCount_pos _).le (by norm_num)
    ((Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_right (s₁ :=
      Finset.univ \ particles p)))).trans (contact_count h.size (Size.one _ _)))

end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H X Y R : Family L d} {p : Label L} {Φ : Op d}
  {S : Finset (Cell L)} {γ B μ ε u c g : ℝ} {n : ℕ}

omit [DecidableEq d] in
theorem expand_all (H Y : Family L d) :
    ⁅∑ j, H j, ∑ i, Y i⁆ = ∑ t, ∑ i, ⁅H (i+t),Y i⁆ := by
  rw [Finset.sum_comm]
  have h (i : Cell L) : ⁅∑ j, H j,Y i⁆ = ∑ t, ⁅H (i+t),Y i⁆ := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft i) fun j => ⁅H j,Y i⁆).symm
    simp only [Ring.lie_def,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  simp_rw [← h]
  simp only [Ring.lie_def,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]

theorem active_identity
    (hr : ∀ i, Response F H Φ p i (moveBy i S) (X i) (Y i) (R i) u c) :
    ⁅∑ j, H j, ∑ i, Y i⁆ + actionEnergy F Y Φ =
      (∑ t ∈ Finset.univ \ particles p, ∑ i, ⁅H (i+t),Y i⁆) + ∑ i, R i := by
  rw [expand_all,← Finset.sum_sdiff (Finset.subset_univ (particles p)),add_assoc]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm,actionEnergy,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (hr i).equation,restricted,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun t ht => by rw [Ring.lie_def,(hr i).right t ht,sub_zero]

theorem Parent.background (h : Parent F p S n Y c g) (hs : Scalar F) (hn : Short F n)
    (hk : Patches F H γ B) (hb : 0 ≤ B) (he : 0 < ε) (hf : DiagonalCost F μ Φ B)
    (hr : ∀ i, Response F H Φ p i (moveBy i S) (X i) (Y i) (R i) u c) :
    Done F (μ-ε) (⁅(∑ i, H i) + Φ,∑ i, Y i⁆ - ∑ i, R i)
      (retain F μ ε n g * price 2 μ 1 B + 2*retain F μ ε n g*B) := by
  have he' := active_identity hr
  convert ((done_bounds F).cone _).add (h.remote_patches (μ := μ) hk hb he) (h.potential hs hn he hf) using 1
  rw [show ⁅(∑ i, H i) + Φ,∑ i, Y i⁆ =
    ⁅∑ i, H i,∑ i, Y i⁆ + ⁅Φ,∑ i, Y i⁆ by
      simp only [Ring.lie_def,add_mul,mul_add]; abel]
  rw [show ⁅∑ i, H i,∑ i, Y i⁆ = _ from eq_sub_of_add_eq he']
  abel

end Flow

/-! ## Explicit losses in one generation -/

namespace Flow
section Numeric
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {B γ η δ μ ε u : ℝ} {n : ℕ} {p : Label L}

def gain (D : ℕ) (B γ : ℝ) :=
  4 + 2*γ⁻¹ + 16*bracketCost D*γ⁻¹*(price 2 1 1 B + 4*B + 1)

theorem gain_le (D : ℕ) (hB : 0 ≤ B) (hg : 0 < γ) :
    4 + 2*γ⁻¹ ≤ gain D B γ :=
  le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (bracketCost_pos _).le) (by positivity))
    (add_nonneg (add_nonneg (price_nonneg hB) (by positivity)) zero_le_one))

theorem gain_pos (D : ℕ) (hB : 0 ≤ B) (hg : 0 < γ) :
    0 < gain D B γ := lt_of_lt_of_le (by positivity) (gain_le _ hB hg)

theorem poly_loss (h : 0 < ε) (he : ε ≤ 1) (hu : 0 ≤ u) :
    price 2 (μ-ε) n u ≤ 2/ε^3 * price 0 μ n u := by
  refine (price_loss h hu).trans (mul_le_mul_of_nonneg_right ?_ (price_nonneg hu))
  exact div_le_div_of_nonneg_left zero_le_two (by positivity)
    (pow_le_pow_of_le_one h.le he (by decide))

theorem gain_generator (D : ℕ) (hB : 0 ≤ B) (hg : 0 < γ) (hu : 0 ≤ u)
    (h : 0 < ε) (he : ε ≤ 1) :
    price 2 (μ-ε) n (γ⁻¹*u) ≤ gain D B γ/ε^3 * price 0 μ n u := by
  apply (poly_loss h he (by positivity : 0 ≤ γ⁻¹*u)).trans
  rw [show 2/ε^3 * price 0 μ n (γ⁻¹*u) = (2*γ⁻¹)/ε^3 * price 0 μ n u by
    unfold price; ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_trans (by linarith) (gain_le D hB hg)) (by positivity)) (price_nonneg hu)

theorem gain_growth (hg : 0 < γ) (hu : 0 ≤ u) (hl : 1 ≤ load F p)
    (hs : 3*δ + 2*zoneCount F.net.D*η ≤ γ/2) (μ : ℝ) (n : ℕ) :
    3*load F p*price 0 μ n ((γ*load F p)⁻¹*u)*δ +
      grow F p μ n ((γ*load F p)⁻¹*u)*η ≤ price 0 μ n u/2 := by
  have hl' : 0 < load F p := by linarith
  calc
    _ = (3*δ + 2*zoneCount F.net.D*η)/γ * price 0 μ n u := by
      unfold grow price; field_simp
    _ ≤ (1/2)*price 0 μ n u := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hg).mpr (by linarith)) (price_nonneg hu)
    _ = _ := by ring

end Numeric
end Flow

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {B γ η μ ε u : ℝ} {n : ℕ}

theorem gain_keep (D : ℕ) (hB : 0 ≤ B) (hg : 0 < γ) (hu : 0 ≤ u)
    (h : 0 < ε) (he : ε ≤ 1) :
    price 2 (μ-ε) n u ≤ gain D B γ/ε^3 * price 0 μ n u := by
  apply (poly_loss h he hu).trans
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_trans (by have := inv_pos.mpr hg; linarith) (gain_le D hB hg))
      (by positivity)) (price_nonneg hu)

theorem retain_bound (F : Tests L d) (h : 0 < ε) (hg : 0 < γ) (hu : 0 ≤ u) :
    retain F μ ε n (γ⁻¹*u) ≤ 16*bracketCost F.net.D*γ⁻¹/ε^3*price 0 μ n u := by
  have hc := bracketCost_pos F.net.D
  apply (mul_le_mul_of_nonneg_left (price_loss (μ := μ) (n := n) (half_pos h)
    (by positivity : 0 ≤ γ⁻¹*u)) (by positivity : 0 ≤ bracketCost F.net.D/(ε/2))).trans
  exact le_of_eq (by unfold price; ring)

theorem gain_total (F : Tests L d) (hB : 0 ≤ B) (hg : 0 < γ) (hu : 0 ≤ u)
    (h : 0 < ε) (he : ε ≤ 1) (hm : μ ≤ 1) (hη : η ≤ 1) :
    let R := retain F μ ε n (γ⁻¹*u)
    2*price 2 (μ-ε) n u + (R*price 2 μ 1 B+2*R*B) + (2*R*B+R*η) ≤
      gain F.net.D B γ/ε^3 * price 0 μ n u := by
  let R := retain F μ ε n (γ⁻¹*u)
  have h₀ := price_nonneg (n := n) (μ := μ) (p := 0) hu
  have hr : 0 ≤ R := retain_nonneg _ _ _ h (by positivity)
  have hpr := price_mono (n := 1) (p := 2) hm hB le_rfl
  have hb := price_nonneg (n := 1) (p := 2) (μ := 1) hB
  have h₁ : 2*price 2 (μ-ε) n u ≤ (4+2*γ⁻¹)/ε^3*price 0 μ n u := by
    apply (mul_le_mul_of_nonneg_left (poly_loss h he hu) zero_le_two).trans
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by have := inv_pos.mpr hg; linarith) (by positivity)) h₀
  calc
    _ ≤ 2*price 2 (μ-ε) n u + R*(price 2 1 1 B+4*B+1) := by
      change 2*_ + (R*_+2*R*B) + (2*R*B+R*η) ≤ _
      linarith [mul_le_mul_of_nonneg_left hpr hr,mul_le_mul_of_nonneg_left hη hr]
    _ ≤ _ := by
      apply (add_le_add h₁ (mul_le_mul_of_nonneg_right
        (retain_bound F h hg hu) (show 0 ≤ price 2 1 1 B + 4*B+1 by positivity))).trans
      exact le_of_eq (by unfold gain; ring)

end Flow

end GenerationBounds

end Kitaev
