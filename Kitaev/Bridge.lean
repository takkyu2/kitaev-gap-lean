module

public import Kitaev.Elimination
public import Kitaev.Sector

/-!
# Error and gap margins for the physical perturbation

This module combines the conjugated normal form with the reducing spin summand and sets
the perturbation threshold separating the linear exchange and longitudinal-field costs
from the quadratic transverse-field cost.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Margin

/-! ## The energy margin left after the elimination -/

namespace Flow
open Estimates
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H : Family L d} {T Φ R W Z V : Op d}
  {μ η δ γ B g r u v a t : ℝ}

structure Anchor (F : Tests L d) (R : Op d) (v γ g : ℝ) : Prop where
  herm : R.IsHermitian
  rank : F.P.rank = 4
  kill : R * F.P = 0
  pos : 0 < g
  cost : (γ*v) • total F ≤ R
  gap : g • (1-F.P) ≤ R

theorem Anchor.retain (h : Anchor F R v γ g) (hv : 0 ≤ v)
    (hs : 2*zoneCount F.net.D*η ≤ γ/100) (hh : V.IsHermitian)
    (hk : Kills F.P V) (hn : -V ≤ (2*zoneCount F.net.D*η) • total F) (e : ℝ) :
    Isolated (e • 1 + (R + v • V)) F.P e (99/100*g) := by
  have he : -(v • V) ≤ (1/100:ℝ) • R := by
    rw [← smul_neg]
    apply (smul_le_smul_of_nonneg_left hn hv).trans
    apply le_trans _ (smul_le_smul_of_nonneg_left h.cost (by norm_num : (0:ℝ) ≤ 1/100))
    rw [smul_smul,smul_smul]
    exact smul_le_smul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hs hv])
      (total_pos F)
  refine ⟨(isHermitian_one.smul (star_trivial e)).add (h.herm.add
    (hh.smul (star_trivial v))),F.p_proj,h.rank,by have := h.pos; positivity,?_,?_⟩
  · rw [add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,h.kill,hk.1,smul_zero,
      zero_add,add_zero,one_mul]
  apply add_le_add le_rfl
  rw [mul_smul]
  apply (smul_le_smul_of_nonneg_left h.gap (by norm_num : (0:ℝ) ≤ 99/100)).trans
  rw [show (99/100:ℝ) = 1-1/100 by norm_num,sub_smul,one_smul,sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le.mp he)

theorem Anchor.initial (h : Anchor F R v γ g) : Isolated R F.P 0 (99/100*g) := by
  refine ⟨h.herm,F.p_proj,h.rank,by have := h.pos; positivity,by rw [h.kill,zero_smul],?_⟩
  rw [zero_smul,zero_add]
  exact (smul_le_smul_of_nonneg_right (by linarith [h.pos] : (99/100:ℝ)*g ≤ g)
    F.p_proj.one_sub.nonneg).trans h.gap

structure Fit (D : ℕ) (γ B δ μ η t a : ℝ) : Prop where
  upper : μ ≤ 1
  window : Window D γ B δ (μ/2) η t
  room : Room (fastRate D B γ μ) (fastCost D B γ μ) (fixedCost B) B η t a
  margin : 2*zoneCount D*η ≤ γ/100

theorem fit_exists (D : ℕ) (hg : 0 < γ) (hb : 0 ≤ B) (hs : 3*δ ≤ γ/4)
    (hm : 0 < μ) (hm' : μ ≤ 1) :
    ∃ η t a, Fit D γ B δ μ η t a := by
  have hz := zoneCount_pos D
  let η := min 1 (γ/100 / (2*zoneCount D))
  have he : 0 < η := by unfold η; positivity
  have hη : η ≤ 1 := min_le_left ..
  have he' : 2*zoneCount D*η ≤ γ/100 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right ..
  obtain ⟨t,hw⟩ := window_exists D B (δ := δ) (γ := γ) (half_pos hm) (by linarith)
    he hη (by linarith)
  obtain ⟨a,ha⟩ := room_exists (fastRate_pos D hb hg hm) (fastCost_pos D hb hg hm)
    (fixed_nonneg hb) hb he hw.start.pos
  exact ⟨η,t,a,hm',hw,ha,he'⟩

end Flow
namespace Flow
open Estimates
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H : Family L d} {T Φ R W Z V : Op d}
  {μ η δ γ B g r u v a t : ℝ}

def volumeTail (a : ℝ) (L : ℕ) := (L:ℝ)^2 * Real.exp (-a*L)

theorem volumeTail_pos (a : ℝ) (L : ℕ) : 0 ≤ volumeTail a L := by
  unfold volumeTail; positivity

theorem volumeTail_le (L : ℕ) (ha : a ≤ μ) : volumeTail μ L ≤ volumeTail a L := by
  unfold volumeTail; gcongr

theorem short_error {Y A : Op d} (e : ℝ) (hv : 0 < v) (he : v*F.M = 1)
    (hη : η ≤ 1) (hr : ‖v • A - R‖ ≤ r)
    (h : ‖F.M • Y - A - e • 1 - V‖ ≤ remainderSize F μ*η) :
    ‖Y - ((v*e) • 1 + (R + v • V))‖ ≤ r + volumeTail (finalRate F.net.D μ) L := by
  have hh := mul_le_mul_of_nonneg_left h hv.le
  rw [← Real.norm_of_nonneg hv.le,← norm_smul,Real.norm_of_nonneg hv.le,
    smul_sub,smul_sub,smul_sub,smul_smul,he,one_smul,smul_smul] at hh
  have ht : v*(remainderSize F μ*η) ≤ volumeTail (finalRate F.net.D μ) L := by
    rw [show v*(remainderSize F μ*η) = v*F.M*volumeTail (finalRate F.net.D μ) L*η by
      unfold remainderSize volumeTail; ring,he,one_mul]
    exact mul_le_of_le_one_right (volumeTail_pos ..) hη
  rw [show Y - ((v*e) • 1 + (R + v • V)) =
    (v • A - R) + (Y - v • A - (v*e) • 1 - v • V) by abel]
  exact (norm_add_le _ _).trans (add_le_add hr (hh.trans ht))

theorem Background.solve (h : Background F H Φ T γ B δ μ)
    (hl : F.low = true) (hq : Units F) (hw : Fit F.net.D γ B δ μ η t a)
    (hv : 0 < v) (he : v*F.M = 1) (hg : Anchor F R v γ g)
    (hr : ‖v • base H Φ T - R‖ ≤ r)
    (h₁ : u ≤ a) (h₂ : u^2 ≤ a*v)
    (hb : (base H Φ T).IsHermitian) (hp : Φ.IsHermitian)
    (hW : W.IsHermitian) (hZ : Z.IsHermitian)
    (hi : Input F.high μ W u) (hz : Ham F.high μ Z (a*v)) :
    ∃ U Y e, U ∈ unitary (Op d) ∧ LocalMove F.net U μ ∧ Isolated Y F.P e (99/100*g) ∧
      ‖dress U (v • base H Φ T + W + Z) - Y‖ ≤ r + volumeTail (finalRate F.net.D (μ/4)) L := by
  obtain ⟨U,hu,hm,hd⟩ := h.reduce hl hw.upper hw.window hw.room hv he h₁ h₂ hb hp hW hZ hi hz
  have hh := ((dress_herm U (((hb.smul (star_trivial v)).add hW).add hZ)).smul
    (star_trivial F.M)).sub hb
  obtain ⟨e,V,hV,hk,hn,herr⟩ := Done.release hd hh (by linarith [hw.window.pos]) h.localVac hq
  exact ⟨U,_,_,hu,hm,hg.retain hv.le hw.margin hV hk hn (v*e),
    short_error e hv he hw.window.bound hr herr⟩

end Flow

end Margin

section Bridge

/-! ## Relating a local reference operator to the physical spin Hamiltonian -/

namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

def zeroPoint (L : ℕ) [NeZero L] (K : Triple) : ℝ := K 2 * (-baseline L (x K) (y K))

def original (L : ℕ) [NeZero L] (ρ : ℝ) (K : Triple) :=
  dress (spinRot L ρ (x K) (y K)) (matterTerm L (x K) (y K) + fluxTerm L (x K) (y K))

def windingPart (L : ℕ) [NeZero L] (ρ : ℝ) (K : Triple) :=
  H K 0 0 L - (zeroPoint L K • 1 + K 2 • original L ρ K)

def edgeCost (L : ℕ) (ρ : ℝ) (K : Triple) :=
  4*K 2 * volumeTail (exponent ρ) L

theorem ideal_original (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) (hl : Even L) :
    Isolated (zeroPoint L K • 1 + K 2 • original L ρ K)
      (dress (spinRot L ρ (x K) (y K)) (code L)) (zeroPoint L K) (K 2 * gap ρ (x K) (y K)) := by
  have hu := spinRot_unit L hk.2.2 hr
  have h := ((bulk_isolated hL hl hk.2.2 hr hk.2.1).scaled hk.1).dress_unitary hu
  rw [bulk,dress_smul,dress_sub,dress_smul,dress_one hu,smul_sub,smul_smul] at h
  rw [zeroPoint,mul_neg,neg_smul,add_comm,← sub_eq_add_neg]
  simpa [original,mul_neg] using h

theorem original_error (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) :
    ‖windingPart L ρ K‖ ≤ edgeCost L ρ K := by
  have hu := spinRot_unit L hk.2.2 hr
  have he := periodic_bulk hk hr hL
  rw [← norm_dress hu,dress_sub,dress_cancel hu,bulk,dress_smul,dress_sub,
    dress_smul,dress_one hu,smul_sub,smul_smul] at he
  rw [windingPart,zeroPoint,mul_neg,neg_smul,add_comm,← sub_eq_add_neg,edgeCost,
    volumeTail,← mul_assoc]
  exact he

theorem original_upper (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) (hl : Even L) :
    E (H K 0 0 L) 4 ≤ zeroPoint L K + edgeCost L ρ K :=
  ((ideal_original hk hr (by omega) hl).perturbed (five_le_dim _ (by omega))
    (H_hermitian L K 0 0) (original_error hk hr hL)).2.1

def action (S : Sector (Space L) D) (K h : Triple) (ρ J : ℝ) (R : Op D) (s : ℝ) :=
  zeroPoint L K • 1 + K 2 • R + S.act (windingPart L ρ K) +
    S.act (Sector.path K J h L s - H K 0 0 L)

theorem action_cont (S : Sector (Space L) D) (K h : Triple) (ρ J : ℝ) (R : Op D) :
    Continuous (action S K h ρ J R) := by
  have hc : Continuous S.act :=
    (NonUnitalStarAlgHom.isometry S.act (fun A B e => sub_eq_zero.mp (norm_eq_zero.mp (by
      rw [← S.norm_act,map_sub,e,sub_self,norm_zero])))).continuous
  exact continuous_const.add (hc.comp ((Sector.path_cont _ _ _ _).sub continuous_const))

theorem action_herm (S : Sector (Space L) D) (J : ℝ) (h : Triple)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) (hl : Even L)
    (he : R.IsHermitian) (s : ℝ) : (action S K h ρ J R s).IsHermitian := by
  have hm {X : Obs L} (hx : X.IsHermitian) : (S.act X).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr ((isHermitian_iff_isSelfAdjoint.mp hx).map S.act)
  exact (((isHermitian_one.smul (star_trivial _)).add (he.smul (star_trivial _))).add
    (hm ((H_hermitian _ _ _ _).sub (ideal_original hk hr hL hl).herm))).add
      (hm ((H_hermitian _ _ _ _).sub (H_hermitian _ _ _ _)))

theorem action_reduces (hd : S.Reduces (original L ρ K) R) (s : ℝ) :
    S.Reduces (Sector.path K J h L s) (action S K h ρ J R s) := by
  intro X
  simp only [action,windingPart,add_mul,S.left,Matrix.smul_mul,one_mul,hd _,
    sub_mul,← S.inc_real,← map_add]
  congr 1
  abel

end Bridge
section Shift
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A P : Op d} {e g : ℝ}

theorem Isolated.shifted (h : Isolated A P e g) (z : ℝ) :
    Isolated (z • 1 + A) P (z+e) g where
  herm := (isHermitian_one.smul (star_trivial z)).add h.herm
  proj := h.proj
  rank := h.rank
  positive := h.positive
  ground := by rw [add_mul,Matrix.smul_mul,one_mul,h.ground,add_smul]
  bound := by rw [add_smul,add_assoc]; exact add_le_add le_rfl h.bound

end Shift

namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

theorem correction (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L)
    {s : ℝ} {W Z U A Y : Op D}
    (hp : S.act (Sector.path K J h L s - H K 0 0 L) = K 2 • (W+Z))
    (hu : U ∈ unitary (Op D)) (hb : ‖A - R‖ ≤ r)
    (he : ‖dress U (A+W+Z)-Y‖ ≤ r+t) :
    ‖dress U (action S K h ρ J R s) - (zeroPoint L K • 1 + K 2 • Y)‖ ≤
      edgeCost L ρ K + K 2 * (2*r+t) := by
  have h₁ : ‖dress U (S.act (windingPart L ρ K))‖ ≤ edgeCost L ρ K := by
    rw [norm_dress hu,S.norm_act]
    exact original_error hk hr hL
  have h₂ : ‖dress U (R-A) + (dress U (A+W+Z)-Y)‖ ≤ 2*r+t := by
    apply (norm_add_le _ _).trans
    rw [norm_dress hu,norm_sub_rev]
    linarith
  apply le_trans _ (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hk.1.le))
  rw [← Real.norm_of_nonneg hk.1.le,← norm_smul,Real.norm_of_nonneg hk.1.le]
  apply le_trans _ (norm_add_le _ _)
  refine le_of_eq (congrArg norm ?_)
  rw [action,hp]
  simp only [dress_add,dress_smul,dress_one hu,dress_sub,smul_add,smul_sub]
  abel

def error (L D : ℕ) (ρ μ r : ℝ) (K : Triple) :=
  edgeCost L ρ K + K 2 * (2*r+volumeTail (finalRate D (μ/4)) L)

theorem initial (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) (hl : Even L)
    (hg : Anchor F R (v K) γ (gap ρ (x K) (y K))) (h₀ : 0 ≤ r) :
    ∃ Y e, Isolated Y F.P e (K 2*(99/100*gap ρ (x K) (y K))) ∧
      ‖action S K h ρ J R 0 - Y‖ ≤ error L F.net.D ρ μ r K ∧
        E (H K 0 0 L) 4 ≤ e + error L F.net.D ρ μ r K := by
  have hi := (hg.initial.scaled hk.1).shifted (zeroPoint L K)
  rw [mul_zero,add_zero] at hi
  have he : edgeCost L ρ K ≤ error L F.net.D ρ μ r K :=
    le_add_of_nonneg_right (mul_nonneg hk.1.le
      (add_nonneg (by positivity) (volumeTail_pos ..)))
  refine ⟨_,_,hi,?_,(original_upper hk hr hL hl).trans (add_le_add le_rfl he)⟩
  rw [action,Sector.path_zero,sub_self,map_zero,add_zero,add_sub_cancel_left,S.norm_act]
  exact (original_error hk hr hL).trans he

end Bridge
namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

structure Data (S : Sector (Space L) D) (F : Tests L D)
    (H₀ : Family L D) (Φ T R : Op D) (ball : Site L → ℕ → Op D → Prop)
    (K : Triple) (ρ γ B δ μ α r : ℝ) (G : ℕ → ℝ) : Prop where
  bg : Background F H₀ Φ T γ B δ μ
  low : F.low = true
  units : Flow.Units F
  scale : v K * F.M = 1
  ideal : Anchor F R (v K) γ (gap ρ (x K) (y K))
  bound : ‖v K • base H₀ Φ T - R‖ ≤ r
  herm : (base H₀ Φ T).IsHermitian
  flux : Φ.IsHermitian
  lift : S.Reduces (original L ρ K) R
  balls : Sector.Balls F.P ball
  localize : ∀ U ∈ unitary (Op D), LocalMove F.net U μ →
    Sector.LocalAction S (star U) α G ball

def Admissible (S : Sector (Space L) D) (F : Tests L D)
    (K : Triple) (J : ℝ) (h : Triple) (μ a : ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ (u : ℝ) (W Z : Op D), u ≤ a ∧ u^2 ≤ a*v K ∧
    W.IsHermitian ∧ Z.IsHermitian ∧ Input F.high μ W u ∧ Ham F.high μ Z (a*v K) ∧
    S.act (Sector.path K J h L s - H K 0 0 L) = K 2 • (W+Z)

theorem Data.transfer (w : Data S F H₀ Φ T R ball K ρ γ B δ μ α r G)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) (hl : Even L)
    (hf : Fit F.net.D γ B δ μ η t a) (hp : Admissible S F K J h μ a) :
    Sector.Extension S K J h (action S K h ρ J R) F.P ball α (K 2*(99/100*gap ρ (x K) (y K)))
      (error L F.net.D ρ μ r K) G := by
  refine ⟨action_cont ..,action_herm _ _ _ hk hr (by omega) hl w.ideal.herm,
    action_reduces w.lift,initial hk hr hL hl w.ideal ((norm_nonneg _).trans w.bound),w.balls,?_⟩
  intro s hs
  obtain ⟨u,W,Z,hu,hu',hW,hZ,hi,hz,he⟩ := hp s hs
  obtain ⟨U,Y,e,hU,hm,hY,herr⟩ := w.bg.solve w.low w.units hf hk.v_pos w.scale w.ideal
    w.bound hu hu' w.herm w.flux hW hZ hi hz
  refine ⟨star U,_,_,star_unit hU,w.localize _ hU hm,
    (hY.scaled hk.1).shifted (zeroPoint L K),?_⟩
  rw [star_star]
  exact correction hk hr hL he hU w.bound herr

end Bridge

end Bridge

section PhysicalRates

namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

theorem extend_error (hk : Region ρ K) {C : ℝ}
    (h₁ : α ≤ exponent ρ) (h₂ : α ≤ finalRate F.net.D (μ/4))
    (hc : r ≤ C * volumeTail α L) :
    error L F.net.D ρ μ r K ≤ (K 2 * (5+2*C)) * (L:ℝ)^2 * Real.exp (-α*L) := by
  apply (add_le_add (mul_le_mul_of_nonneg_left (volumeTail_le L h₁)
    (show 0 ≤ 4*K 2 by have := hk.1; positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc
      (by norm_num : (0:ℝ) ≤ 2)) (volumeTail_le L h₂)) hk.1.le)).trans_eq
  unfold volumeTail; ring

theorem _root_.Kitaev.Sector.Extension.increase
    {X : ℝ → Op D} {P : Op D} {g : ℝ} (w : Sector.Extension S K J h X P ball α g r G)
    (hr : r ≤ t) : Sector.Extension S K J h X P ball α g t G := by
  obtain ⟨Y,e,hy,he,hw⟩ := w.start
  refine ⟨w.cont,w.herm,w.reduce,⟨_,_,hy,he.trans hr,hw.trans (add_le_add le_rfl hr)⟩,
    w.balls,?_⟩
  intro s hs
  obtain ⟨U,Y,e,hu,hl,hy,hr'⟩ := w.normal s hs
  exact ⟨_,_,_,hu,hl,hy,hr'.trans hr⟩

def Realized (ρ α : ℝ) (K : Triple) (J : ℝ) (h : Triple) (C : ℝ) (G : ℕ → ℝ)
    (L : ℕ) [NeZero L] : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
    (S : Sector (Space L) D) (F : Tests L D) (H₀ : Family L D) (Φ T R : Op D)
    (ball : Site L → ℕ → Op D → Prop) (γ B δ μ η t a r : ℝ),
      Data S F H₀ Φ T R ball K ρ γ B δ μ α r G ∧ Fit F.net.D γ B δ μ η t a ∧
      Admissible S F K J h μ a ∧ α ≤ finalRate F.net.D (μ/4) ∧ r ≤ C * volumeTail α L

/-- The energy margin, apart from winding errors, in physical units. -/
def margin (ρ : ℝ) (K : Triple) := K 2 * (99/100 * gap ρ (x K) (y K))

theorem conclusion {C g : ℝ} {N : ℕ} (hk : Region ρ K) (hr : ρ < 1)
    (ha : 0 < α) (he : α ≤ exponent ρ) (hG : ∀ i, 0 < G i)
    (hL : ∀ (L : ℕ) [NeZero L], 6 ≤ L → N ≤ L → Even L → Realized ρ α K J h C G L)
    (hg : 0 < g) (hm : g < margin ρ K) :
    Stable K J h (α/8) 1 g := by
  apply Sector.Uniform.stable _ hk.1 ha hg
  refine ⟨margin ρ K - g,K 2*(5+2*C),G,max 6 N,sub_pos.mpr hm,hG,?_⟩
  intro L _ _ hlen hl
  obtain ⟨D,i₁,i₂,i₃,S,F,H₀,Φ,T,R,ball,γ,B,δ,μ,η,t,a,r,w,hf,hp,hα,hc⟩ :=
    hL L (by omega) (by omega) hl
  rw [add_sub_cancel]
  exact ⟨D,i₁,i₂,i₃,S,_,F.P,ball,(w.transfer hk hr (by omega) hl hf hp).increase
    (extend_error hk he hα hc)⟩

theorem v_small (hk : Region ρ K) (hr : ρ < 1) : v K ≤ 1/8 := by
  have hx := abs_nonneg (x K)
  have hy := abs_nonneg (y K)
  have hh : |x K| ≤ 1 := by linarith [hk.2.2]
  have he : |y K| ≤ 1 := by linarith [hk.2.2]
  rw [v,← sq_abs (x K),← sq_abs (y K)]
  gcongr
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hx hh)).trans (pow_le_one₀ hy he)

theorem strong (hk : Region (2/3) K) : K 2 * v K / 3 < margin (2/3) K := by
  rw [margin,gap,tension,ite_eq_left hk.2.2, mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ hk.1
  have he := hk.v_pos
  have hs := v_small hk (by norm_num)
  change v K/3 < 99/100*min (2*(1-(2:ℝ)/3)) (2*(7*v K/40))
  rw [min_eq_right (by linarith)]
  linarith

theorem general (hk : Region ρ K) (hr : ρ < 1) :
    K 2 * min ((1-ρ)/2) (v K / 1200000) < margin ρ K := by
  apply mul_lt_mul_of_pos_left _ hk.1
  have he := hk.v_pos
  rw [gap,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 99/100)]
  apply lt_min
  · exact (min_le_left _ _).trans_lt (by linarith)
  apply (min_le_right _ _).trans_lt
  change v K/1200000 < 99/100 * (2 * tension (x K) (y K))
  unfold tension
  split <;> unfold v at * <;> linarith

end Bridge
namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

def Raw (S : Sector (Space L) D) (F : Tests L D)
    (K : Triple) (J : ℝ) (h : Triple) (μ C : ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ W Z : Op D, W.IsHermitian ∧ Z.IsHermitian ∧
    Input F.high μ W (C*u K h) ∧ Ham F.high μ Z (C*(|j K J|+|b K h|)) ∧
    S.act (Sector.path K J h L s - H K 0 0 L) = K 2 • (W+Z)

theorem choose_field {C : ℝ} (ha : 0 < a) (hc : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Triple) (J : ℝ) (h : Triple), v K ≤ 1/8 →
      cost K J h ≤ ε*v K →
      C*u K h ≤ a ∧ (C*u K h)^2 ≤ a*v K ∧ C*(|j K J|+|b K h|) ≤ a*v K := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  let ε := min (a/C) (min (a/C^2) (a^2/C^2))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  intro K J h hv hx
  have hn : 0 ≤ v K := by unfold v; positivity
  have h₁ : (u K h)^2 ≤ ε*v K := by
    exact (le_add_of_nonneg_left (by positivity)).trans hx
  have h₂ : (C*u K h)^2 ≤ (C^2*ε)*v K := by
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  have h₃ : C^2*ε ≤ a^2 :=
    (le_div_iff₀' (by positivity)).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  have h₄ : C^2*ε ≤ a :=
    (le_div_iff₀' (by positivity)).mp (le_trans (min_le_right _ _) (min_le_left _ _))
  have h₅ : C*ε ≤ a := (le_div_iff₀' hp).mp (min_le_left ..)
  refine ⟨?_,h₂.trans (mul_le_mul_of_nonneg_right h₄ hn),?_⟩
  · have hh := h₂.trans ((mul_le_mul_of_nonneg_right h₃ hn).trans
      (mul_le_of_le_one_right (sq_nonneg _) (by linarith)))
    nlinarith
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sq_nonneg _)).trans hx) hp.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₅ hn)

theorem Raw.small_field {C : ℝ} (hraw : Raw S F K J h μ C)
    (hs : C*u K h ≤ a ∧ (C*u K h)^2 ≤ a*v K ∧ C*(|j K J|+|b K h|) ≤ a*v K) :
    Admissible S F K J h μ a := by
  intro s he
  obtain ⟨W,Z,hw,hz,hi,hp,hS⟩ := hraw s he
  exact ⟨_,_,_,hs.1,hs.2.1,hw,hz,hi,Budget.mono hp hs.2.2,hS⟩

end Bridge

end PhysicalRates

end Kitaev
