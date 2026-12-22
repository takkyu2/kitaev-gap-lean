module

public import Kitaev.LocalInverse

/-!
# Two energy scales and the relative form bound

This module eliminates transitions out of the particle vacuum at the dimer scale before
eliminating transitions out of the flux vacuum at the plaquette scale, and bounds the
surviving local interactions as quadratic forms relative to the positive defect energies.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Elimination

/-! ## Assembly of the linear elimination, with no volume factor -/

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

/-- Bounds for the fixed reference Hamiltonian. -/
structure Background (F : Tests L d) (H : Family L d) (Φ T : Op d) (γ B δ μ : ℝ) : Prop where
  rate : 0 < γ
  cap : 0 ≤ B
  small : 0 ≤ δ
  access : Access F
  scalar : Scalar F
  localVac : LocalVacua F
  patches : Patches F H γ B
  dominates : Dominates F γ Φ
  potential : DiagonalCost F μ Φ B
  hopping : Hopping F μ δ B T

def base (H : Family L d) (Φ T : Op d) := (∑ i, H i) + Φ + T

def fixedCost (B : ℝ) := price 2 1 1 B + 2*B

variable {F : Tests L d} {H : Family L d} {T Φ V A : Op d}
  {μ ν η δ γ B ε : ℝ}

theorem Background.lower (h : Background F H Φ T γ B δ μ) (hn : ν ≤ μ) :
    Background F H Φ T γ B δ ν :=
  { h with potential := Flow.lower hn h.potential, hopping := h.hopping.lower hn }

theorem Background.ham (h : Background F H Φ T γ B δ μ) (hm : μ ≤ 1) :
    Ham F μ (base H Φ T) (fixedCost B) := by
  refine Budget.mono (Budget.add (Budget.add (h.patches.ham h.cap μ) h.potential.ham)
    (h.hopping.ham h.cap)) ?_
  unfold fixedCost
  linarith [price_mono (p := 2) (n := 1) hm h.cap le_rfl]

theorem Background.generation (h : Background F H Φ T γ B δ μ)
    (hh : Done F μ A η) (hη : η ≤ 1) (hs : 3*δ + 2*zoneCount F.net.D*η ≤ γ/2)
    (hm : μ ≤ 1) (he : 0 < ε) (he' : ε ≤ μ) :
    Generation F (base H Φ T + A) μ (μ-ε) (gain F.net.D B γ / ε^3) := by
  rintro S n X u hw hx ⟨p,hp,hb,hl⟩ hu
  have h₁ := he'.trans hm
  have hm' := he.le.trans he'
  have hg := h.rate
  by_cases hk : Kept F S n X u
  · have h₀ := price_nonneg (p := 0) (μ := μ) (n := n) hu
    have h₃ := gain_pos F.net.D h.cap hg
    refine ⟨0,0,Budget.zero_le (by positivity),Budget.zero_le (by positivity),?_⟩
    rw [Ring.lie_def,mul_zero,zero_mul,sub_zero,sub_zero,sub_zero]
    exact Budget.mono (priced hw hx hk hu) (gain_keep _ h.cap hg hu he h₁)
  have hn : Short F n := by
    by_contra hz
    exact hk ⟨p,hp,Or.inl ⟨hb,fun he => (hz he).elim⟩⟩
  have hf : Feasible p := by
    by_contra hz
    exact hk ⟨p,hp,Or.inl ⟨hb,fun _ i => Passive.of_kills
      ⟨by by_contra he; exact hz ((hp i).feasible he),hl i⟩⟩⟩
  have ha : ¬ Idle F p := fun hi =>
    hk ⟨p,hp,Or.inl ⟨hb,fun _ i => Passive.of_kills
      ⟨((hp i).comm_p hi).eq.trans (hl i),hl i⟩⟩⟩
  obtain ⟨Y,R,hy,hr,hd⟩ := h.patches.assemble (ν := μ-ε) hg h.access h.scalar
    h.dominates h.potential hw hn hp ha hf hx hb hu hl
  have h₂ := hy.background h.scalar hn h.patches h.cap he h.potential hr
  have h₃ := (hy.hopping h.access hm' he h.small h.cap h.hopping).add
    (hy.done h.localVac hm' he hh)
  obtain ⟨W,hW,h₄⟩ := h₃
  refine ⟨∑ i, Y i,-W, Budget.mono (priced hw hy.supp hy.gen hy.gpos)
    (gain_generator _ h.cap hg hu he h₁),Budget.mono (Seed.neg hW)
    (gain_growth hg hu hy.charge hs _ _),?_⟩
  have hk := (done_bounds F).cone (μ-ε)
  have h₅ := hk.add (hk.add hd (Done.neg h₂)) (Done.neg h₄)
  apply hk.mono _ (gain_total F h.cap hg hu he h₁ hm hη)
  convert h₅ using 1
  simp only [base,Ring.lie_def,mul_add,add_mul]
  abel

end Flow

namespace Flow
open Estimates

def loss (D : ℕ) (B γ : ℝ) := 4*gain D B γ + 3

theorem loss_pos (D : ℕ) {B γ : ℝ} (hB : 0 ≤ B) (hg : 0 < γ) :
    0 < loss D B γ := by
  have := gain_pos D hB hg
  unfold loss; positivity

variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H : Family L d} {T Φ V A X : Op d}
  {μ η δ γ B ε u t : ℝ}

theorem Background.linear (h : Background F H Φ T γ B δ μ)
    (hh : Done F μ A η) (hη : η ≤ 1) (hs : 3*δ + 2*zoneCount F.net.D*η ≤ γ/2)
    (hm : μ ≤ 1) (he : 0 < ε) (he' : ε ≤ μ)
    (hz : (base H Φ T + A).IsHermitian) (hv : V.IsHermitian) (hi : Input F μ V u) :
    Removal (Gen F) (Done F) (base H Φ T + A) V (μ-ε) (loss F.net.D B γ/ε^3*u) := by
  have hp := gain_pos F.net.D h.cap h.rate
  have h₁ := sub_nonneg.mpr he'
  have h₂ := sub_le_self μ he.le
  obtain ⟨Y,hy,hg,hd⟩ := (h.generation hh hη hs hm he he').remove hz h₁ h₂
    (by positivity) h.access h.scalar hv hi
  have hc : (4*(gain F.net.D B γ/ε^3)+3)*u ≤ loss F.net.D B γ/ε^3*u := by
    apply mul_le_mul_of_nonneg_right _ (Budget.nonneg (Input.ham hi))
    rw [le_div_iff₀ (by positivity),add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    unfold loss
    linarith [pow_le_one₀ he.le (he'.trans hm) (n := 3)]
  exact ⟨Y,hy,Budget.mono hg hc,Budget.mono hd hc⟩

/-- The final loss can be chosen using only the parameters of the
weighted bounds. No parameter below depends on the number of cells. -/
structure Window (D : ℕ) (γ B δ μ η t : ℝ) : Prop where
  pos : 0 < μ
  hi : μ ≤ 1
  bound : η ≤ 1
  small : 3*δ + 2*zoneCount D*η ≤ γ/2
  width : 8*t ≤ μ
  room : 4*t ≤ η
  start : Small (bracketCost D) (loss D B γ) (fixedCost B+1) t

theorem window_exists (D : ℕ) (B : ℝ) (hm : 0 < μ) (hμ : μ ≤ 1)
    (he : 0 < η) (hη : η ≤ 1) (hs : 3*δ + 2*zoneCount D*η ≤ γ/2) :
    ∃ t, Window D γ B δ μ η t := by
  obtain ⟨t,ht,h⟩ := choose_small (bracketCost D) (loss D B γ) (fixedCost B+1)
    (show 0 < min (μ/8) (η/4) by positivity)
  exact ⟨t,hm,hμ,hη,hs,by linarith [(le_min_iff.mp ht).1],
    by linarith [(le_min_iff.mp ht).2],h⟩

theorem Background.iteration (h : Background F H Φ T γ B δ μ) (hl : F.low = true)
    (hw : Window F.net.D γ B δ μ η t) :
    Iteration (Gen F) (Ham F) (Done F) (base H Φ T) (bracketCost F.net.D)
      (loss F.net.D B γ) (fixedCost B+1) t η (μ/2) := by
  have ht := hw.start.pos
  have hm := hw.pos
  refine ⟨ham_action _,done_bounds _,ham_cost _ (by positivity),by positivity,
    (loss_pos _ h.cap h.rate).le,by linarith [hw.room],hw.start,?_,?_⟩
  · intro s A _ hs ha
    have he : μ/2+4*s ≤ μ := by linarith [hw.width]
    exact Budget.mono (Budget.add ((h.lower he).ham (he.trans hw.hi)) (Done.ham ha))
      (add_le_add le_rfl hw.bound)
  intro s A V hp hs hZ hV ha hv
  have he : μ/2+4*s ≤ μ := by linarith [hw.width]
  have hh : s ≤ μ/2+4*s := by linarith
  have hi : Input F (μ/2+4*s) V (s^10) := by rw [Input,ite_eq_left hl]; exact hv
  have hf := (h.lower he).linear ha hw.bound hw.small (he.trans hw.hi) hp hh hZ hV hi
  rwa [show loss F.net.D B γ/s^3*s^10 = loss F.net.D B γ*s^7 by field_simp] at hf

theorem Background.finish (h : Background F H Φ T γ B δ μ) (hl : F.low = true)
    (hw : Window F.net.D γ B δ μ η t) (hx : X = base H Φ T + A + V)
    (hh : (base H Φ T + A).IsHermitian) (hv : V.IsHermitian)
    (ha : Done F μ A (η/2)) (hp : Ham F μ V (t^10)) :
    ∃ U ∈ unitary (Op d), Moves (Gen F) (bracketCost F.net.D) U μ (μ/2) 2 ∧
      Done F (μ/2) (dress U X - base H Φ T) η := by
  have he : μ/2+4*t ≤ μ := by linarith [hw.width]
  obtain ⟨U,hu,hm,hd⟩ := (h.iteration hl hw).finish hx hh hv
    (Budget.mono (Flow.lower he ha) (by linarith [hw.room])) (Flow.lower he hp)
  exact ⟨U,hu,fun P hP X u hX => hm P hP X u (hP.lower he hX),hd⟩

end Flow

end Elimination

section HighStep

/-! ## Leaving the whole particle vacuum unresolved in the first step -/

namespace Flow
open Estimates
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

def Tests.high (F : Tests L d) : Tests L d :=
  { F with
    low := false
    P := F.Pi
    M := 1
    Mge := le_rfl
    p_proj := F.pi_proj
    vac := by simp [F.pi_vac] }

variable {F : Tests L d} {H : Family L d} {T Φ X : Op d}
  {μ η δ γ B u v s : ℝ}

theorem Homog.high {p : Label L} (h : Homog F p H) : Homog F.high p H :=
  fun i => ⟨(h i).particle,(h i).face,(h i).loop⟩

theorem Ham.from_high (h : Ham F.high μ X u) : Ham F μ X u := by
  apply Budget.lift h
  rintro _ _ ⟨S,n,Y,t,hs,hy,hp,ht,rfl,rfl⟩ _
  have he : SmallNorm Y t := by simpa [Tests.high] using hp.norm ht
  obtain ⟨p,hk,_⟩ := hp
  exact priced hs hy (P := Term F) ⟨p,fun i =>
    ⟨(hk i).particle,(hk i).face,(hk i).loop⟩,Or.inl he⟩ ht

theorem Done.from_high (h : Done F.high μ X u) : Done F μ (F.M • X) u := by
  apply Budget.linear h (F.M • ·) (by fun_prop) (smul_add _)
  rintro _ _ ⟨S,n,Y,t,hs,hy,hp,ht,rfl,rfl⟩ _
  have he : SmallNorm Y t := by simpa [Tests.high] using hp.term.norm ht
  obtain ⟨p,hk,h⟩ := hp
  have hk' : Homog F p Y := fun i => ⟨(hk i).particle,(hk i).face,(hk i).loop⟩
  have hl : Large F.high n Y t := by
    refine ⟨by simpa [Tests.high],fun hn i => ?_⟩
    rcases h with h|h
    · obtain ⟨z,hz,h₁,h₂⟩ := h.2 hn i
      rw [hz (by simp [Tests.high]),zero_smul] at h₁ h₂
      exact ⟨h₁,h₂⟩
    exact h.2 hn _
  have hh : Large F n (F.M • Y) t := by
    refine ⟨he.scale F.mpos.le,fun hn i => ?_⟩
    obtain ⟨h₁,h₂⟩ : Kills F.Pi (Y i) := hl.2 hn i
    exact ⟨by rw [Pi.smul_apply,Matrix.smul_mul,h₁,smul_zero],
      by rw [Pi.smul_apply,Matrix.mul_smul,h₂,smul_zero]⟩
  rw [Finset.smul_sum]
  exact priced hs (hy.scale F.M) (P := Kept F) ⟨_,hk'.scale _,Or.inr hh⟩ ht

theorem DiagonalCost.high (h : DiagonalCost F μ Φ u) : Ham F.high μ Φ u := by
  apply Budget.lift h
  rintro _ _ ⟨S,n,Y,t,hs,hy,⟨_,hn,hp⟩,ht,rfl,rfl⟩ _
  have hk : Homog F 0 Y := fun i => (hp i).central.neutral.graded _
  exact priced hs hy (P := Term F.high) ⟨0,hk.high,Or.inl hn⟩ ht

theorem Patches.high (h : Patches F H γ B) (hv : 0 ≤ v) (he : v*F.M = 1) :
    Patches F.high (v • H) γ B where
  sup := h.sup.scale _
  bound := by
    have hh := h.bound.scale hv
    rw [← mul_assoc,he] at hh
    exact hh
  active hx hn := mem_real _ (h.active hx hn) _
  neutral i := ⟨fun j => ((h.neutral i).particle j).smul_right v,
    fun j => ((h.neutral i).face j).smul_right v,fun j => ((h.neutral i).loop j).smul_right v⟩
  herm i := (h.herm i).smul (star_trivial v)
  lower i := by
    have hh := smul_le_smul_of_nonneg_left (h.lower i) hv
    rw [smul_smul,← mul_assoc,he] at hh
    exact hh
  kill i A hn := by rw [Pi.smul_apply,Matrix.smul_mul,h.kill i A hn,smul_zero]

theorem Hop.high {q : Cell L} (h : Hop F q H s u) (hv : 0 ≤ v) (he : v*F.M = 1) :
    Hop F.high q (v • H) s u where
  small := h.small
  big := h.big
  hom := (h.hom.scale _).high
  norm := by
    have hh := h.norm.scale hv
    rw [← mul_assoc,he] at hh
    exact hh
  vac r := by
    have hh : Kills F.high.Pi (H r) := h.vac r
    exact ⟨by rw [Pi.smul_apply,Matrix.smul_mul,hh.1,smul_zero],
      by rw [Pi.smul_apply,Matrix.mul_smul,hh.2,smul_zero]⟩
  donor r Z hz := by rw [Pi.smul_apply,Matrix.smul_mul,h.donor r Z hz,smul_zero]
  sector r Z a b ha hb hx hy := by
    rw [Pi.smul_apply,Matrix.smul_mul,norm_smul,Real.norm_of_nonneg hv]
    have hh := mul_le_mul_of_nonneg_left (h.sector _ _ _ _ ha hb hx hy) hv
    rw [← mul_assoc v,← mul_assoc v,← mul_assoc v,he] at hh
    exact hh

theorem Hopping.high (h : Hopping F μ δ B T) (hv : 0 ≤ v) (he : v*F.M = 1) :
    Hopping F.high μ δ B (v • T) := by
  apply Budget.linear h (v • ·) (by fun_prop) (smul_add _)
  rintro _ a ⟨S,m,Y,q,s,u,hs,hy,hk,hd,hc,rfl⟩ ha
  rw [Finset.smul_sum]
  exact Budget.atom ⟨S,m,v • Y,q,s,u,hs,hy.scale _,hk.high hv he,hd,hc,rfl⟩ ha

end Flow

namespace Flow
open Estimates
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H : Family L d} {T Φ X : Op d}
  {μ η δ γ B u v s : ℝ}

theorem Background.high (h : Background F H Φ T γ B δ μ) (hv : 0 ≤ v) (he : v*F.M = 1) :
    Background F.high (v • H) 0 (v • T) γ B δ μ := by
  refine ⟨h.rate,h.cap,h.small,⟨fun ha hn => h.access.num ha hn,
    fun ha hn => h.access.face ha hn⟩,fun e => (by simp [Tests.high] at e),
    ⟨fun hs hn hx hz => h.localVac.high hs hn hx hz,
      fun hs hn hx hz he _ => h.localVac.high hs hn hx hz he⟩,h.patches.high hv he,?_,
    Budget.zero_le h.cap,h.hopping.high hv he⟩
  unfold Dominates
  rw [show violations F.high = 0 by simp [violations,Tests.high],smul_zero,zero_add]
  exact smul_nonneg h.rate.le zero_le_one

def fastCost (D : ℕ) (B γ μ : ℝ) := loss D B γ / (μ/4)^3
def fastRate (D : ℕ) (B γ μ : ℝ) :=
  3*bracketCost D*fastCost D B γ μ / (μ/4)

theorem fastCost_pos (D : ℕ) (hb : 0 ≤ B) (hg : 0 < γ) (hm : 0 < μ) :
    0 < fastCost D B γ μ :=
  div_pos (loss_pos _ hb hg) (by positivity)

theorem fastRate_pos (D : ℕ) (hb : 0 ≤ B) (hg : 0 < γ) (hm : 0 < μ) :
    0 < fastRate D B γ μ := by
  have := bracketCost_pos D
  have := fastCost_pos D hb hg hm
  unfold fastRate; positivity

theorem Background.fast (h : Background F H Φ T γ B δ μ)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hs : 3*δ ≤ γ/2)
    (hz : (base H Φ T).IsHermitian) (hx : X.IsHermitian) (hi : Input F μ X u)
    (hr : fastRate F.net.D B γ μ*u ≤ 1/2) :
    let r := fastRate F.net.D B γ μ*u
    ∃ U ∈ unitary (Op d), Moves (Gen F) (bracketCost F.net.D) U μ (μ/2) (1+2*r) ∧
      ∃ A V, A.IsHermitian ∧ V.IsHermitian ∧
      Done F (μ/2) A (fastCost F.net.D B γ μ*u) ∧
      Ham F (μ/2) V (2*r^2*fixedCost B+2*r*u) ∧
      dress U (base H Φ T+X) = base H Φ T + A + V ∧
      ∀ Z w, Ham F μ Z w → Ham F (μ/2) (dress U Z - Z) (2*r*w) := by
  have he : 0 < μ/4 := by positivity
  have hd := h.linear (A := 0) Budget.zero zero_le_one (by simpa) hm' he (by linarith)
    (by rwa [add_zero]) hx hi
  rw [add_zero] at hd
  have hu := Budget.nonneg (Input.ham hi)
  have hc := fastCost_pos F.net.D h.cap h.rate hm
  let a := fastCost F.net.D B γ μ*u
  have ha : 0 ≤ a := mul_nonneg hc.le hu
  let r := fastRate F.net.D B γ μ*u
  have he' : 3*bracketCost F.net.D*a/(μ/4) ≤ r := le_of_eq (by unfold r fastRate a; ring)
  obtain ⟨Y,hy,hg,hD⟩ := hd
  let U := NormedSpace.exp Y
  have h₁ : μ-μ/4 ≤ μ := by linarith
  have h₂ : μ/4 ≤ μ-μ/4 := by linarith
  have h₃ : μ-μ/4-μ/4 = μ/2 := by ring
  have hZ := h.ham hm'
  have hP := ham_action F
  have h₄ := hP.remainder he h₂ hg hy (hP.lower h₁ hZ) (hP.lower h₁ (Input.ham hi))
    ha he' hr
  rw [h₃] at h₄
  have hh := hx.sub (bracket_herm hz hy)
  refine ⟨U,Paths.exp_unit_skew hy,?_,_,_,hh,
    (dress_herm _ (hz.add hx)).sub (hz.add hh),Flow.lower (by linarith) hD,
    h₄,(add_sub_cancel _ _).symm,?_⟩
  · intro Q hq Z w hw
    rw [← h₃]
    exact hq.transport he h₂ hg hy (hq.lower h₁ hw) ha he' hr
  intro Z w hw
  rw [← h₃]
  exact hP.change he h₂ hg hy (hP.lower h₁ hw) ha he' hr

end Flow

end HighStep

section TwoStages

/-! ## Combining the particle and flux scales -/

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H : Family L d} {T Φ X W Z : Op d}
  {μ η δ γ B u v a t R K f : ℝ}

structure Room (R K f B η t a : ℝ) : Prop where
  pos : 0 < a
  rate : R*a ≤ 1/2
  kept : K*a ≤ η/2
  small : (2*R^2*f + 2*R + 2*R*B + 2)*a ≤ t^10

theorem room_exists (hr : 0 < R) (hk : 0 < K) (hf : 0 ≤ f) (hb : 0 ≤ B)
    (he : 0 < η) (ht : 0 < t) : ∃ a, Room R K f B η t a := by
  let Q := 2*R^2*f + 2*R + 2*R*B + 2
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨min (min ((1/2)/R) ((η/2)/K)) (t^10/Q),by positivity,?_,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ hr]; exact (min_le_left ..).trans (min_le_left ..)
  · rw [mul_comm,← le_div_iff₀ hk]; exact (min_le_left ..).trans (min_le_right ..)
  · rw [mul_comm,← le_div_iff₀ hq]; exact min_le_right ..

theorem Room.total (h : Room R K f B η t a)
    (hr : 0 ≤ R) (hf : 0 ≤ f) (hb : 0 ≤ B) (hv : 0 ≤ v)
    (h₁ : u ≤ a) (h₂ : u^2 ≤ a*v) :
    2*(R*u)^2*f + 2*(R*u)*u + 2*(R*u)*(v*B) + 2*(a*v) ≤ v*t^10 := by
  calc
    _ = (2*R^2*f + 2*R)*u^2 + 2*R*B*(u*v) + 2*(a*v) := by ring
    _ ≤ (2*R^2*f + 2*R)*(a*v) + 2*R*B*(a*v) + 2*(a*v) :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hv) (by positivity))) _
    _ = v*((2*R^2*f + 2*R + 2*R*B + 2)*a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.small hv

theorem fixed_nonneg (hb : 0 ≤ B) : 0 ≤ fixedCost B := by
  unfold fixedCost price; positivity

omit [Fintype d] [DecidableEq d] in
theorem fast_base (H : Family L d) (Φ T : Op d) (v : ℝ) :
    base (v • H) 0 (v • T) = v • (base H Φ T - Φ) := by
  rw [base,base,smul_sub,smul_add,smul_add,Finset.smul_sum]
  simp only [Pi.smul_apply,add_zero]
  abel

end Flow
namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {H : Family L d} {T Φ X W Z : Op d}
  {μ η δ γ B u v a t : ℝ}

def LocalMove (N : Net L d) (U : Op d) (μ : ℝ) :=
  ∀ i O c, Observable N i μ O c → Observable N i (μ/4) (dress U O) (4*c)

theorem Background.reduce (h : Background F H Φ T γ B δ μ) (hl : F.low = true)
    (hm : μ ≤ 1) (hw : Window F.net.D γ B δ (μ/2) η t)
    (hr : Room (fastRate F.net.D B γ μ) (fastCost F.net.D B γ μ) (fixedCost B) B η t a)
    (hv : 0 < v) (he : v*F.M = 1)
    (h₁ : u ≤ a) (h₂ : u^2 ≤ a*v)
    (hb : (base H Φ T).IsHermitian) (hp : Φ.IsHermitian)
    (hW : W.IsHermitian) (hZ : Z.IsHermitian)
    (hi : Input F.high μ W u) (hz : Ham F.high μ Z (a*v)) :
    ∃ U ∈ unitary (Op d), LocalMove F.net U μ ∧
      Done F (μ/4) (F.M • dress U (v • base H Φ T + W + Z) - base H Φ T) η := by
  have ht := hw.start.pos
  have hη : 0 < η := by linarith [hw.room]
  have hs : 3*δ ≤ γ/2 := by
    have := zoneCount_pos F.net.D
    nlinarith [hw.small]
  have hm' : 0 < μ := by linarith [hw.pos]
  let R := fastRate F.net.D B γ μ
  have hR : 0 < R := fastRate_pos _ h.cap h.rate hm'
  have hK := fastCost_pos F.net.D h.cap h.rate hm'
  have hfast : R*u ≤ 1/2 := (mul_le_mul_of_nonneg_left h₁ hR.le).trans hr.rate
  have hb' : (base (v • H) 0 (v • T)).IsHermitian := by
    rw [fast_base _ Φ]
    exact (hb.sub hp).smul (star_trivial v)
  obtain ⟨U,hu,hmU,A,V,ha,hV,hk,hv',hd,hc⟩ :=
    (h.high hv.le he).fast hm' hm hs hb' hW hi hfast
  have hmU' : Moves (Gen F.high) (bracketCost F.high.net.D) U μ (μ/2) 2 := by
    intro P hP Y c hy
    exact (hP.cone _).mono (hmU P hP Y c hy)
      (mul_le_mul_of_nonneg_right (by change 1+2*(R*u) ≤ 2; linarith) (hP.nonneg hy))
  have hc' := hc _ _ ((ham_bounds F.high).scale h.potential.high hv.le)
  let V' := V + (dress U (v • Φ) - v • Φ) + dress U Z
  have hV' : V'.IsHermitian := by
    have hh := hp.smul (star_trivial v)
    exact (hV.add ((dress_herm _ hh).sub hh)).add (dress_herm _ hZ)
  have hsum : Ham F.high (μ/2) V' (v*t^10) :=
    Budget.mono (Budget.add (Budget.add hv' hc') (hmU' _ (ham_action _) _ _ hz))
      (hr.total hR.le (fixed_nonneg h.cap) h.cap hv.le h₁ h₂)
  have hsum' := (ham_bounds F).scale (Ham.from_high hsum) F.mpos.le
  have he' : F.M * v = 1 := by rwa [mul_comm]
  rw [← mul_assoc,he',one_mul] at hsum'
  have hk' : Done F (μ/2) (F.M • A) (η/2) := Budget.mono (Done.from_high hk)
    ((mul_le_mul_of_nonneg_left h₁ hK.le).trans hr.kept)
  have hx : F.M • dress U (v • base H Φ T + W + Z) =
      base H Φ T + F.M • A + F.M • V' := by
    have e : v • base H Φ T + W = base (v • H) 0 (v • T) + W + v • Φ := by
      rw [fast_base _ Φ,smul_sub]; abel
    rw [e,dress_add,dress_add,hd,fast_base _ Φ,smul_sub]
    unfold V'
    simp only [smul_add,smul_sub,smul_smul,he',one_smul]
    abel
  obtain ⟨U',hu',hm',hd'⟩ := (h.lower (by linarith : μ/2 ≤ μ)).finish hl hw hx
    (hb.add (ha.smul (star_trivial _))) (hV'.smul (star_trivial _)) hk' hsum'
  have eq : μ/2/2 = μ/4 := by ring
  rw [dress_smul,eq] at hd'
  refine ⟨U'*U,(unitary _).mul_mem hu' hu,?_,by rw [dress_comp]; exact hd'⟩
  intro i O c hO
  rw [dress_comp,← eq,show 4*c = 2*(2*c) by ring]
  exact hm' _ (obs_action F i) _ _ (hmU' _ (obs_action F.high i) _ _ hO)

end Flow

end TwoStages

section Relative

/-! ## Local to global form bounds for the retained interactions -/

namespace Flow
open Estimates Filter Topology
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {A B P Q : Op d} {S : Finset (Cell L)} {n : ℕ}
  {a b c u μ : ℝ}

/-- The number operator in a union of patches has unit gap, jointly
with the commuting fluxes. -/
def Units (F : Tests L d) :=
  ∀ S : Finset (Cell L), ∃ P, IsStarProjection P ∧ (∀ i ∈ S, F.num i * P = 0) ∧
    (∀ i, Commute P (F.face i)) ∧ 1-P ≤ ∑ i ∈ S, F.num i

def charge (F : Tests L d) (i : Cell L) := F.M • F.num i + reject (F.face i)
def total (F : Tests L d) := ∑ i, charge F i

theorem charge_pos (F : Tests L d) (i : Cell L) : 0 ≤ charge F i :=
  add_nonneg (smul_nonneg F.mpos.le (F.pos _)) (F.ref.reflect _).defect.nonneg

theorem total_pos (F : Tests L d) : 0 ≤ total F :=
  Finset.sum_nonneg fun _ _ => charge_pos _ _

theorem Units.cuts (h : Units F) (S : Finset (Cell L)) :
    ∃ P Q, IsStarProjection P ∧ IsStarProjection Q ∧ (∀ i ∈ S, F.num i * P = 0) ∧
      (∀ i ∈ S, F.num i * Q = 0) ∧ (∀ i ∈ S, F.face i * Q = Q) ∧
      F.M • (1-P) ≤ ∑ i ∈ S, charge F i ∧ 1-Q ≤ ∑ i ∈ S, charge F i := by
  obtain ⟨P,hp,hN,hc,h₁⟩ := h S
  let E := vacuum S.toList F.face
  have he := F.ref.proj S.toList
  have h₂ : 1-E ≤ ∑ i ∈ S, reject (F.face i) := by
    apply (F.ref.union_bound _).trans_eq
    unfold count
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  have hc' : Commute P E := vacuum_commute fun _ _ => hc _
  refine ⟨P,P*E,hp,hp.mul he hc',hN,fun i hi => by rw [← mul_assoc,hN i hi,zero_mul],
    fun i hi => by rw [← mul_assoc,(hc _).symm.eq,mul_assoc,F.ref.fixed
      (show i ∈ S.toList by simpa)],?_,?_⟩
  · simp only [charge,Finset.sum_add_distrib,← Finset.smul_sum]
    exact (smul_le_smul_of_nonneg_left h₁ F.mpos.le).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (F.ref.reflect i).defect.nonneg))
  simp only [charge,Finset.sum_add_distrib,← Finset.smul_sum]
  exact (product_union hp he hc').trans (add_le_add
    (h₁.trans (le_smul_of_one_le_left (Finset.sum_nonneg fun _ _ => F.pos _) F.Mge)) h₂)

theorem charge_count (F : Tests L d) (S : Finset (Cell L)) :
    (∑ r, ∑ i ∈ moveBy r S, charge F i) = (S.card:ℝ) • total F := by
  have e (r : Cell L) : (∑ i ∈ moveBy r S, charge F i) = ∑ i ∈ S, charge F (r+i) :=
    Finset.sum_image (add_right_injective r).injOn
  simp only [e]
  rw [Finset.sum_comm,Nat.cast_smul_eq_nsmul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight i) (charge F)

theorem Kills.compress (h : Kills P A) : (1-P)*A*(1-P) = A := by
  rw [sub_mul,one_mul,h.2,sub_zero,mul_sub,mul_one,h.1,sub_zero]

theorem Kills.relative (h : Kills P A) (hp : IsStarProjection P) (ha : ‖A‖ ≤ u) :
    -(A+star A) ≤ (2*u) • (1-P) := by
  have he : (A+star A).IsHermitian := by
    change star (A+star A) = _
    rw [star_add,star_star,add_comm]
  have hn : ‖-(A+star A)‖ ≤ 2*u := by
    rw [norm_neg,two_mul]
    exact (norm_add_le _ _).trans (add_le_add ha (by rwa [norm_star]))
  have hh := compress_mono (order_of_norm he.neg hn)
    (P := 1-P) hp.one_sub.isSelfAdjoint
  rwa [compress_scalar hp.one_sub,mul_neg,neg_mul,mul_add,add_mul,h.compress,
    (h.adjoint hp.isSelfAdjoint).compress] at hh

end Flow
namespace Flow
open Estimates Filter Topology
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {A B P Q : Op d} {S : Finset (Cell L)} {n : ℕ}
  {a b c u μ : ℝ}

theorem Kills.low (h : Kills F.Pi A) : Kills F.P A := by
  have e := congrArg star F.incl
  rw [star_mul,show star F.Pi = F.Pi from F.pi_proj.isSelfAdjoint,
    show star F.P = F.P from F.p_proj.isSelfAdjoint] at e
  exact ⟨by rw [← F.incl,← mul_assoc,h.1,zero_mul],by rw [← e,mul_assoc,h.2,mul_zero]⟩

omit [DecidableEq d] in
theorem Kills.left_star (hp : IsStarProjection P) (h : star A * P = 0) : P * A = 0 := by
  simpa [show star P = P from hp.isSelfAdjoint] using congrArg star h

theorem Passive.scalar_part (h : Passive F A) (hn : ‖A‖ ≤ u) :
    ∃ z : ℂ, ‖z‖ ≤ u ∧ Kills F.P (A-z • 1) ∧ ‖A-z • 1‖ ≤ 2*u := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hn
  by_cases hP : F.P = 0
  · exact ⟨0,by simpa,by simp [Kills,hP],by simpa using hn.trans (by linarith : u ≤ 2*u)⟩
  obtain ⟨z,_,h₁,h₂⟩ := h
  have hz := (scalar_norm F.p_proj hP (X := A) (z := z) (by
    rw [mul_assoc,h₁,Matrix.mul_smul,F.p_proj.isIdempotentElem.eq])).trans hn
  refine ⟨z,hz,⟨by rw [sub_mul,Matrix.smul_mul,one_mul,h₁,sub_self],
    by rw [mul_sub,Matrix.mul_smul,mul_one,h₂,sub_self]⟩,?_⟩
  rw [two_mul]
  apply (norm_sub_le _ _).trans (add_le_add hn _)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _ (.one _))).trans hz

theorem Kept.local_bound {X : Family L d} (h : Kept F S n X u)
    (hv : LocalVacua F) (hq : Units F) (hs : Size F.net.D S n)
    (hn : Short F n) (hsu : Supported F.net S X) (hu : 0 ≤ u) (r : Cell L) :
    ∃ z : ℂ, ‖z‖ ≤ u ∧ Kills F.P (X r - z • 1) ∧
      -((X r - z • 1) + star (X r - z • 1)) ≤
        (4*u) • ∑ i ∈ moveBy r (halo (2*F.net.D*n) S), charge F i := by
  let Z := halo (2*F.net.D*n) (moveBy r S)
  rw [← halo_move]
  obtain ⟨P,Q,hp,hq,h₁,h₂,h₃,h₄,h₅⟩ := hq.cuts Z
  obtain ⟨p,hk,h|h⟩ := h
  · obtain ⟨z,hz,hx,he⟩ := (h.2 hn r).scalar_part (h.1 r)
    have hm : X r - z • 1 ∈ F.net.reg (moveBy r S) :=
      sub_mem (hsu r) ((F.net.reg _).smul_mem (one_mem _) _)
    have hk' : Kills Q (X r - z • 1) :=
      ⟨hv.full (hs.move r) hn hm hx.1 h₂ (fun _ => h₃),
        Kills.left_star hq (hv.full (hs.move r) hn (star_mem hm)
          (hx.adjoint F.p_proj.isSelfAdjoint).1 h₂ (fun _ => h₃))⟩
    refine ⟨z,hz,hx,(hk'.relative hq he).trans ?_⟩
    rw [show 2*(2*u) = 4*u by ring]
    exact smul_le_smul_of_nonneg_left h₅ (by positivity)
  refine ⟨0,by simpa,?_,?_⟩
  · simpa using (h.2 hn r).low
  have hx := h.2 hn r
  have hk' : Kills P (X r) :=
    ⟨hv.high (hs.move r) hn (hsu r) hx.1 h₁,
      Kills.left_star hp (hv.high (hs.move r) hn (star_mem (hsu r))
        (hx.adjoint F.pi_proj.isSelfAdjoint).1 h₁)⟩
  simp only [zero_smul,sub_zero]
  apply (hk'.relative hp (h.1 r)).trans
  rw [show 2*(F.M*u) = (2*u)*F.M by ring,← smul_smul]
  exact (smul_le_smul_of_nonneg_left h₄ (by positivity)).trans
    (smul_le_smul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => charge_pos _ _))

end Flow
namespace Flow
open Estimates Filter Topology
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {A B P Q : Op d} {S : Finset (Cell L)} {n : ℕ}
  {a b c u μ : ℝ}

def Relative (F : Tests L d) (A : Op d) (a : ℝ) :=
  Kills F.P A ∧ -(A+star A) ≤ a • total F

theorem relativeCone (F : Tests L d) : Cone (Relative F) where
  zero := by simp [Relative,Kills]
  add := by
    rintro A B a b ⟨⟨h₁,h₂⟩,h⟩ ⟨⟨h₃,h₄⟩,k⟩
    refine ⟨⟨by rw [add_mul,h₁,h₃,zero_add],by rw [mul_add,h₂,h₄,zero_add]⟩,?_⟩
    rw [star_add,add_add_add_comm,neg_add,add_smul]
    exact add_le_add h k
  mono h e := ⟨h.1,h.2.trans (smul_le_smul_of_nonneg_right e (total_pos F))⟩
  limit := by
    intro f c x a h hf hc
    refine ⟨⟨tendsto_nhds_unique (hf.mul_const _) ?_,tendsto_nhds_unique (hf.const_mul _) ?_⟩,
      le_of_tendsto_of_tendsto' (hf.add hf.star).neg (hc.smul tendsto_const_nhds) fun i =>
        (h i).2⟩
    · exact tendsto_const_nhds.congr (fun i => (h i).1.1.symm)
    exact tendsto_const_nhds.congr (fun i => (h i).1.2.symm)

def Centered (F : Tests L d) := Lift (fun z : ℂ => fun a => ‖z‖ ≤ a)
  (Relative F) (fun z => z • 1) ((L:ℝ)^2) (4*zoneCount F.net.D)

theorem centeredCone (F : Tests L d) : Cone (Centered F) := by
  have hc : Cone (fun z : ℂ => fun u => ‖z‖ ≤ u) :=
    ⟨norm_zero.le,fun h k => (norm_add_le _ _).trans (add_le_add h k),
      fun h e => h.trans e,fun h hf hu => le_of_tendsto_of_tendsto' hf.norm hu h⟩
  have := zoneCount_pos F.net.D
  exact liftCone hc ⟨1,zero_le_one,by simp⟩ (relativeCone F) (by fun_prop)
    (fun _ _ => add_smul _ _ _) (by positivity) (by positivity)

theorem sum_estimate {X : Family L d} (h : SmallNorm X u) :
    ‖∑ i, X i‖ ≤ (L:ℝ)^2*u := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => h i).trans_eq
  simp [Cell,pow_two]

theorem Kept.center {X : Family L d} (h : Kept F S n X u)
    (hv : LocalVacua F) (hq : Units F) (hs : Size F.net.D S n)
    (hn : Short F n) (hsu : Supported F.net S X) (hu : 0 ≤ u) (hm : 0 ≤ μ) :
    Centered F (∑ i, X i) (price 2 μ n u) := by
  choose z hz hk he using h.local_bound hv hq hs hn hsu hu
  refine ⟨∑ r, z r,?_,?_⟩
  · apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun i _ => (hz i).trans (le_price (p := 2) hs.pos hm hu)).trans_eq
    simp [Cell,pow_two]
  dsimp only
  rw [Finset.sum_smul,← Finset.sum_sub_distrib]
  constructor
  · exact ⟨by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun r _ => (hk r).1,
      by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun r _ => (hk r).2⟩
  rw [star_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply (Finset.sum_le_sum fun i _ => he i).trans
  rw [← Finset.smul_sum,charge_count,smul_smul]
  apply smul_le_smul_of_nonneg_right _ (total_pos F)
  have hh : ((halo (2*F.net.D*n) S).card:ℝ) ≤ zoneCount F.net.D*n^2 := by
    unfold zoneCount
    exact_mod_cast hs.zone
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*u)).trans
  have h₁ := price_mono (p := 2) (n := n) hm hu le_rfl
  simpa [price,mul_assoc,mul_left_comm,mul_comm] using
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*zoneCount F.net.D from
      mul_nonneg (by norm_num) (zoneCount_pos _).le))

end Flow
namespace Flow
open Estimates Filter Topology
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {A B P Q : Op d} {S : Finset (Cell L)} {n : ℕ}
  {a b c u μ : ℝ}

def herm (A : Op d) : Op d := (1/2:ℝ) • (A+star A)

omit [Fintype d] [DecidableEq d] in
theorem herm_star (A : Op d) : (herm A).IsHermitian := by
  change star (herm A) = _
  rw [herm,star_smul,star_trivial,star_add,star_star,add_comm]

theorem herm_norm (A : Op d) : ‖herm A‖ ≤ ‖A‖ := by
  rw [herm,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le A (star A),norm_star A]

omit [Fintype d] [DecidableEq d] in
theorem herm_sub (A B : Op d) : herm (A-B) = herm A - herm B := by
  rw [herm,herm,herm,star_sub,sub_add_sub_comm,smul_sub]

omit [Fintype d] [DecidableEq d] in
theorem herm_eq (h : A.IsHermitian) : herm A = A := by
  rw [herm,h.star_eq,← two_smul ℝ,smul_smul]
  norm_num

theorem herm_scalar (z : ℂ) : herm (z • (1 : Op d)) = z.re • (1 : Op d) := by
  rw [herm,star_smul,star_one,← add_smul,Complex.star_def,Complex.add_conj,
    Complex.coe_smul,smul_smul,show (1/2:ℝ)*(2*z.re) = z.re by ring]

theorem Relative.hermitian (h : Relative F A (4*zoneCount F.net.D*u)) :
    Kills F.P (herm A) ∧ -herm A ≤ (2*zoneCount F.net.D*u) • total F := by
  have k := h.1.adjoint F.p_proj.isSelfAdjoint
  refine ⟨⟨by rw [herm,Matrix.smul_mul,add_mul,h.1.1,k.1,zero_add,smul_zero],
    by rw [herm,Matrix.mul_smul,mul_add,h.1.2,k.2,zero_add,smul_zero]⟩,?_⟩
  rw [herm,← smul_neg,show 2*zoneCount F.net.D*u = (1/2:ℝ)*(4*zoneCount F.net.D*u) by ring,
    ← smul_smul]
  exact smul_le_smul_of_nonneg_left h.2 (by norm_num)

def finalRate (D : ℕ) (μ : ℝ) := μ / (100*D)

def remainderSize (F : Tests L d) (μ : ℝ) :=
  (L:ℝ)^2 * F.M * Real.exp (-finalRate F.net.D μ * L)

theorem tail_price (h : ¬ Short F n) (hn : 0 < n) (hm : 0 ≤ μ) (hu : 0 ≤ u) :
    (L:ℝ)^2*(F.M*u) ≤ remainderSize F μ * price 2 μ n u := by
  have hd := F.net.pos
  have hp := F.mpos
  have he : (L:ℝ) ≤ 100*(F.net.D:ℝ)*n := by
    exact_mod_cast (le_of_not_gt h : L ≤ 100*F.net.D*n)
  have hr : finalRate F.net.D μ*L ≤ μ*n := by
    rw [finalRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left he hm]
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hn')
    (Real.one_le_exp (by linarith : 0 ≤ -finalRate F.net.D μ*L + μ*n))
  unfold remainderSize price
  rw [Real.exp_add] at hh
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ (L:ℝ)^2*(F.M*u)) hh).trans_eq
  ring

theorem Done.release (h : Done F μ A a) (hh : A.IsHermitian) (hm : 0 ≤ μ)
    (hv : LocalVacua F) (hq : Units F) :
    ∃ (z : ℝ) (V : Op d), V.IsHermitian ∧ Kills F.P V ∧
      -V ≤ (2*zoneCount F.net.D*a) • total F ∧ ‖A-z • 1-V‖ ≤ remainderSize F μ*a := by
  have hp := F.mpos
  have hc := liftCone (normCone d) (show ControlledCost (fun X : Op d => fun u => ‖X‖ ≤ u)
      from ⟨1,zero_le_one,by simp⟩)
    (centeredCone F) continuous_id (fun _ _ => rfl)
    (show 0 ≤ remainderSize F μ by unfold remainderSize; positivity) zero_le_one
  obtain ⟨E,he,hc'⟩ := hc.of_atoms h (by
    rintro _ _ ⟨S,n,X,u,hs,hx,hk,hu,rfl,rfl⟩ hn
    by_cases ht : Short F n
    · refine ⟨0,?_,by rw [id,sub_zero,one_mul]; exact hk.center hv hq hs ht hx hu hm⟩
      dsimp only
      rw [norm_zero]
      exact mul_nonneg (by unfold remainderSize; positivity) hn
    exact ⟨_,(sum_estimate (hk.term.norm hu)).trans (tail_price ht hs.pos hm hu),
      by rw [id,sub_self,one_mul]; exact (centeredCone F).mono (centeredCone F).zero hn⟩)
  rw [id,one_mul] at hc'
  obtain ⟨z,_,hk⟩ := hc'
  obtain ⟨h₁,h₂⟩ := Relative.hermitian hk
  refine ⟨z.re,_,herm_star _,h₁,h₂,?_⟩
  rw [herm_sub,herm_sub,herm_eq hh,herm_scalar,show A-z.re • 1-(A-herm E-z.re • 1) =
    herm E by abel]
  exact (herm_norm _).trans he

end Flow

end Relative

end Kitaev
