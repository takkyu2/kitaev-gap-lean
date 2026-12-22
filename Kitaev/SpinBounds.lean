module

public import Kitaev.Patches

/-!
# Uniform estimates on the physical spin perturbations

This module simultaneously decomposes all translates of a rotated one-site spin, resolves
each unit cell into its dimer sign and register occupancy, and proves that transverse
Pauli components flip total particle parity whereas path operators preserve it.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Batch

/-! ## Simultaneous decomposition of all translates of a rotated local spin

An arc has one common pair of relative endpoints and one common support.
Its entries need no gauge-dependent translation convention.
-/

namespace Batch
open Paths Kitaev.Flow Real
variable {L : ℕ} [NeZero L] {μ ν a b c M t ρ : ℝ} {V : Mat L}
  {X Y P : Family L (Space L)} {i j k l u r : Cell L} {S T : Finset (Cell L)} {n m : ℕ}

abbrev Spins (L : ℕ) := Family L (Space L)

def localSpin (s : Bool) (p : Axis) (i : Cell L) : Spins L :=
  fun r => σ (r+i,s) p

structure Segment (μ : ℝ) (S : Finset (Cell L)) (n : ℕ) (i j : Cell L)
    (X : Spins L) (a : ℝ) : Prop where
  shape : Shape S n
  start : i ∈ S
  finish : j ∈ S
  arc : ∀ r, Arc (r+i) (r+j) (X r)
  inside : ∀ r, On (moveBy r S) (X r)
  bound : ∀ r, exp (μ*n) * ‖X r‖ ≤ a

def pieces (μ : ℝ) (X : Spins L) (a : ℝ) :=
  ∃ n S i j, 0 ∈ S ∧ Segment μ S n i j X a

theorem pieces.nonneg (h : pieces μ X a) : 0 ≤ a := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact le_trans (by positivity) (h.bound 0)

theorem pieces.scale (h : pieces μ X a) (z : ℂ) : pieces μ (z • X) (‖z‖*a) := by
  obtain ⟨n,S,i,j,hu,h⟩ := h
  refine ⟨n,S,i,j,hu,h.shape,h.start,h.finish,fun r => (h.arc r).smul z,
    fun r => (h.inside r).smul z,?_⟩
  intro r
  rw [Pi.smul_apply,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.bound r) (norm_nonneg _)

theorem pieces.fourth (h : Budget (pieces μ) X a) : Budget (pieces μ) ((4:ℂ)⁻¹ • X) a :=
  (h.scale _ (fun _ _ h _ => h.scale _)).mono
    (mul_le_of_le_one_left h.nonneg (by norm_num))

theorem Segment.rev (h : Segment μ S n i j X a) : Segment μ S n j i X a :=
  ⟨h.shape,h.finish,h.start,fun r => (h.arc r).rev,h.inside,h.bound⟩

def bracket (X Y : Spins L) : Spins L := fun r => ⁅X r,Y r⁆

theorem Segment.join (h : Segment μ S n i j X a) (g : Segment μ T m j k Y b) (hu : 0 ∈ T) :
    pieces μ (bracket X Y) (2*a*b) := by
  refine ⟨n+m,S ∪ T,i,k,Finset.mem_union_right _ hu,h.shape.glue g.shape h.finish g.start,
    Finset.mem_union_left _ h.start,Finset.mem_union_right _ g.finish,
    fun r => (h.arc r).bracket (g.arc r),?_,?_⟩
  · intro r
    rw [move_union,bracket,Ring.lie_def]
    exact ((h.inside r).times (g.inside r)).sub (by
      rw [Finset.union_comm]; exact (g.inside r).times (h.inside r))
  intro r
  rw [Nat.cast_add,mul_add,Real.exp_add]
  calc
    _ ≤ exp (μ*n)*exp (μ*m)*(2*‖X r‖*‖Y r‖) :=
      mul_le_mul_of_nonneg_left (comm_norm _ _) (by positivity)
    _ = 2*(exp (μ*n)*‖X r‖)*(exp (μ*m)*‖Y r‖) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (h.bound r) (by norm_num)) (g.bound r)
      (by positivity) (mul_nonneg (by norm_num) ((by positivity : 0 ≤ exp (μ*n)*‖X r‖).trans
        (h.bound r)))

theorem Segment.attach (h : Segment μ S n i j X a) (g : Segment μ T m k l Y b)
    (hu : 0 ∈ T) (he : i=k ∨ i=l ∨ j=k ∨ j=l) : pieces μ (bracket X Y) (2*a*b) := by
  rcases he with he|he|he|he
  · subst k; exact h.rev.join g hu
  · subst l; exact h.rev.join g.rev hu
  · subst k; exact h.join g hu
  subst l; exact h.join g.rev hu

def strand (V : Mat L) (i u : Cell L) : Spins L :=
  fun r => rep L V (r+i) (r+i+u)

theorem segment (h : Strip V n S u) (ht : exp (μ*n)*‖V‖ ≤ a) (i : Cell L) :
    Segment μ (moveBy i S) n i (i+u) (strand V i u) a := by
  refine ⟨h.shape.move _,by simpa [mem_move] using h.start,by simpa [mem_move] using h.finish,
    ?_,?_,?_⟩
  · intro r; rw [← add_assoc]; exact rep_arc _ _ _
  · intro r; rw [move_move]; exact h.inside _
  exact fun r => (mul_le_mul_of_nonneg_left (rep_entry V (r+i) _) (exp_pos _).le).trans ht

theorem strand_sum (h : Strip V n S u) (r : Cell L) :
    rotor L V = (4:ℂ)⁻¹ • ∑ i, strand V i u r := by
  rw [h.rotor_eq]
  exact congrArg ((4:ℂ)⁻¹ • ·) (Equiv.sum_comp (Equiv.addLeft r)
    (fun i => rep L V i (i+u))).symm

end Batch
namespace Batch
open Paths Kitaev.Flow Real
variable {L : ℕ} [NeZero L] {μ ν a b c M t ρ : ℝ} {V : Mat L}
  {X Y P : Family L (Space L)} {i j k l u r : Cell L} {S T : Finset (Cell L)} {n m : ℕ}

def act (V : Mat L) (X : Spins L) : Spins L :=
  fun r => ⁅rotor L V, X r⁆

theorem act_eq (h : Strip V n S u) (X : Spins L) :
    act V X = (4:ℂ)⁻¹ • ∑ i, bracket (strand V i u) X := by
  funext r
  rw [act,strand_sum h r,Ring.lie_def,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [Pi.smul_apply,Finset.sum_apply,bracket,Ring.lie_def]

theorem outside (h : Segment μ S n i j X a) (V : Mat L) (he : k ∉ hit i j u) :
    bracket (strand V k u) X = 0 := by
  rw [mem_hit] at he
  push Not at he
  funext r
  have hh := ((h.arc r).rep_cross V (r+k) (r+k+u)).symm
  rw [overlap_symm,add_assoc r k u] at hh
  simp [overlap,δ,he.1,he.2.1,he.2.2.1,he.2.2.2] at hh
  rw [bracket,Ring.lie_def,Pi.zero_apply,strand,add_assoc]
  exact sub_eq_zero.mpr hh.eq

theorem packet_act (h : packet μ V a) (ha : 0 ≤ a) (hx : pieces μ X b) (hb : 0 ≤ b) :
    Budget (pieces μ) (act V X) (8*a*b) := by
  obtain ⟨n,S,u,hV,ht⟩ := h
  obtain ⟨m,T,i,j,hu,hX⟩ := hx
  rw [act_eq hV,← Finset.sum_subset (Finset.subset_univ (hit i j u))
    (fun k _ hk => outside hX V hk)]
  apply pieces.fourth
  have hc : ((hit i j u).card:ℝ) ≤ 4 := by exact_mod_cast hit_card i j u
  have he : (hit i j u).card * (2*a*b) ≤ 8*a*b :=
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*a*b)).trans (le_of_eq (by ring))
  refine Budget.mono ?_ he
  apply Budget.finite_sum
  intro k hk
  exact Budget.atom ((segment hV ht k).attach hX hu (mem_hit.mp hk)) (by positivity)

theorem iterate (h : Thin μ V a) (hx : Budget (pieces μ) X b) :
    Budget (pieces μ) (act V X) (8*a*b) := by
  refine Budget.bilinear h hx act ?_ ?_ ?_ (by norm_num) (fun _ _ _ _ h k i j =>
    packet_act h i k j)
  · apply continuous_pi
    intro r
    have hc := (rotor L).continuous_of_finiteDimensional.comp
      (continuous_fst (X := Mat L) (Y := Spins L))
    have hd := (continuous_apply r).comp (continuous_snd (X := Mat L) (Y := Spins L))
    simp only [Function.uncurry,act,Ring.lie_def]
    exact (hc.mul hd).sub (hd.mul hc)
  · intro A B X
    funext r
    simp only [Pi.add_apply,act,map_add,Ring.lie_def,add_mul,mul_add]
    abel
  intro A X Y
  funext r
  simp only [Pi.add_apply,act,Ring.lie_def,add_mul,mul_add]
  abel

end Batch
namespace Batch
open Paths Kitaev.Flow Real
variable {L : ℕ} [NeZero L] {μ ν a b c M t ρ : ℝ} {V : Mat L}
  {X Y P : Family L (Space L)} {i j k l u r : Cell L} {S T : Finset (Cell L)} {n m : ℕ}

def kick (s : Bool) (p : Axis) (A : Obs L) : Spins L :=
  fun r => changeAt (r,s) p A

theorem kick_eq (h : Strip V n S u) (s : Bool) (p : Axis) :
    kick s p (rotor L V) = (4:ℂ)⁻¹ • ∑ i, fun r => changeAt (r,s) p (strand V i u r) := by
  funext r
  rw [kick,strand_sum h r,changeAt,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [Pi.smul_apply,Finset.sum_apply,changeAt]

theorem packet_kick (h : packet (2*μ) V a) (hμ : 0 < μ) (s : Bool) (p : Axis) :
    Budget (pieces μ) (kick s p (rotor L V)) (injCost μ * a) := by
  obtain ⟨n,S,u,hm,ht⟩ := h
  rw [kick_eq hm]
  apply pieces.fourth
  have he : ∀ i ∈ Finset.univ, i ∉ meets (0 : Cell L) S →
      (fun r => changeAt (r,s) p (strand V i u r)) = 0 := by
    intro i _ hi
    funext r
    have hx : (r,s).1 ∉ moveBy (r+i) S := by
      rwa [← move_move,mem_move,sub_self,← mem_meets]
    rw [Pi.zero_apply,changeAt,strand,((hm.inside (r+i)) (r,s) hx p).symm.eq,
      mul_assoc,σ_sq,mul_one,sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ _) he]
  have hc : ((meets (0 : Cell L) S).card:ℝ) ≤ n+1 := by
    exact_mod_cast (show (meets (0 : Cell L) S).card ≤ n+1 from
      Finset.card_image_le.trans hm.shape.card)
  have hcost : (meets (0 : Cell L) S).card * (exp (μ*n) * (2*‖V‖)) ≤ injCost μ * a := by
    calc
      _ ≤ (n+1:ℝ) * (exp (μ*n) * (2*‖V‖)) := by gcongr
      _ = ((n+1:ℝ)*exp (μ*n)*2)*‖V‖ := by ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right (exp_count hμ _ (Nat.cast_nonneg n))
          (norm_nonneg _)).trans
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ht (injCost_pos hμ).le
  refine Budget.mono ?_ hcost
  apply Budget.finite_sum
  intro i hi
  have hu := mem_meets.mp hi
  have hg := segment hm ht i
  refine Budget.atom ⟨n,_,i,i+u,hu,hg.shape,hg.start,hg.finish,?_,?_,?_⟩ (by positivity)
  · exact fun r => (hg.arc r).sub ((hg.arc r).conj (r,s) p)
  · intro r
    have ho := On.spin (i := (r,s)) (S := moveBy r (moveBy i S))
      (by rw [mem_move,sub_self]; exact hu) p
    exact (hg.inside r).sub ((ho.mul (hg.inside r)).mul ho)
  exact fun r => mul_le_mul_of_nonneg_left ((change_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left (rep_entry _ _ _) (by norm_num))) (exp_pos _).le

theorem kick_thin (h : Thin (2*μ) V a) (hμ : 0 < μ) (s : Bool) (p : Axis) :
    Budget (pieces μ) (kick s p (rotor L V)) (injCost μ * a) := by
  apply Budget.map h (fun Z => kick s p (rotor L Z)) _ _ (injCost_pos hμ).le
  · exact fun _ _ h _ => packet_kick h hμ s p
  · apply continuous_pi
    intro r
    have hc := (rotor L).continuous_of_finiteDimensional
    exact hc.sub ((continuous_const.mul hc).mul continuous_const)
  intro U W
  funext r
  simp only [kick,changeAt,Pi.add_apply,map_add,mul_add,add_mul]
  abel

end Batch
namespace Batch
open Paths Kitaev.Flow Real
variable {L : ℕ} [NeZero L] {μ ν a b c M t ρ : ℝ} {V : Mat L}
  {X Y P : Family L (Space L)} {i j k l u r : Cell L} {S T : Finset (Cell L)} {n m : ℕ}

open Evolution

inductive Run (P : Spins L) (μ M : ℝ) : Spins L → ℝ → Prop
  | base : Run P μ M P 1
  | scale {X : Spins L} {a : ℝ} (z : ℂ) (h : Run P μ M X a) : Run P μ M (z • X) (‖z‖*a)
  | step {X Y : Spins L} {a b : ℝ} (h : pieces μ X a) (k : Run P μ M Y b) :
      Run P μ M (X*Y) (M*a*b)

theorem Run.nonneg (h : Run P μ M X a) (hm : 0 ≤ M) : 0 ≤ a := by
  induction h with
  | base => exact zero_le_one
  | scale _ _ i => exact mul_nonneg (norm_nonneg _) i
  | step h _ i => exact mul_nonneg (mul_nonneg hm h.nonneg) i

theorem run_mul (h : Budget (pieces μ) X a) (k : Budget (Run P μ M) Y b)
    (hm : 0 ≤ M) : Budget (Run P μ M) (X*Y) (M*a*b) :=
  h.bilinear k (· * ·) continuous_mul add_mul mul_add hm
    fun _ _ _ _ i j ha hb => .atom (.step i j) (mul_nonneg (mul_nonneg hm ha) hb)

theorem run_scale (h : Budget (Run P μ M) X a) (ht : 0 ≤ t) :
    Budget (Run P μ M) (t • X) (t*a) := by
  have he := h.scale (t : ℂ) (fun _ _ hz _ => .scale _ hz)
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_of_nonneg ht] using he

def terms (V : Mat L) (X : Spins L) (n : ℕ) : Spins L :=
  fun r => term (rotor L V) (X r) n

theorem terms_pieces (hv : Thin μ V b) (h : Budget (pieces μ) X a) (n : ℕ) :
    Budget (pieces μ) (terms V X n) (weight (8*b) n * a) := by
  have hp (n : ℕ) : Budget (pieces μ) (fun r => (ad (rotor L V) ^ n) (X r)) ((8*b)^n * a) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      simp only [ad_succ]
      rw [pow_succ',mul_assoc (8*b)]
      exact iterate hv ih
  have hh := (hp n).scale (((n.factorial:ℝ)⁻¹ : ℝ):ℂ) fun _ _ h _ => h.scale _
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.coe_smul] at hh
  rw [weight,mul_assoc]
  exact hh

theorem step (he : act V P = X*P) (n : ℕ) :
    terms V P (n+1) = ((n:ℝ)+1)⁻¹ • (∑ k ∈ Finset.range (n+1),
      terms V X k * terms V P (n-k)) := by
  funext r
  simp only [Pi.smul_apply,Finset.sum_apply,Pi.mul_apply,terms]
  exact term_step (B := X r) (congrFun he r) n

theorem run_terms (hv : Thin μ V b) (h : Budget (pieces μ) X a)
    (he : act V P = X*P) (hm : 0 ≤ M) (n : ℕ) :
    Budget (Run P μ M) (terms V P n) (Evolution.cost (2*M*a*exp (2*(8*b))) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have e : terms V P 0 = P := by funext r; simp [terms,term]
      simp only [e,Evolution.cost,major,zero_min,pow_zero,mul_one]
      exact .atom .base zero_le_one
    | succ n =>
      rw [step he]
      refine Budget.mono ?_ (convolution hm h.nonneg
        (mul_nonneg (by norm_num) hv.nonneg) rfl n)
      apply run_scale _ (by positivity)
      apply Budget.sum
      intro k _
      exact run_mul (terms_pieces hv h k) (ih (n-k) (by omega)) hm

theorem runs (hv : Thin (2*μ) V c) (hμ : 0 < μ) (hs : star V = -V)
    (hm : 0 ≤ M) (s : Bool) (p : Axis) :
    Budget (Run (localSpin s p 0) μ M)
      (fun r => dress (NormedSpace.exp (rotor L V)) (σ (r,s) p)) (rotCost μ M c) := by
  have hd := kick_thin hv hμ s p
  have he : act V (localSpin s p 0) = kick s p (rotor L V) * localSpin s p 0 := by
    funext r
    rw [act,Pi.mul_apply,localSpin,add_zero,kick,Ring.lie_def,changeAt,sub_mul,
      mul_assoc _ (σ (r,s) p),σ_sq,mul_one]
  have hc := hd.nonneg
  obtain ⟨K,hK,hc'⟩ := cost_series (by positivity : 0 ≤ 2*M*(injCost μ*c)*exp (2*(8*c)))
  have hv' := hv.lower (by linarith : μ ≤ 2*μ)
  have hh : HasSum (terms V (localSpin s p 0))
      (fun r => dress (NormedSpace.exp (rotor L V)) (σ (r,s) p)) := by
    apply Pi.hasSum.mpr
    intro r
    simp only [terms,localSpin,add_zero]
    exact term_dress (rotor_skew hs) _
  exact (Budget.tsum (run_terms hv' hd he hm) hh hK).mono hc'

theorem spins (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ C : ℝ, 0 < μ ∧ 1 ≤ C ∧
      ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ →
      ∀ M : ℝ, 0 ≤ M → ∀ s : Bool, ∀ p : Axis,
        Budget (Run (localSpin s p 0) μ M)
          (fun r => dress (star (spinRot L ρ x y)) (σ (r,s) p)) (rotCost μ M C) := by
  obtain ⟨μ,C,hμ,hc,h⟩ := angle_thin h₀ hr
  refine ⟨μ/2,C,half_pos hμ,hc,?_⟩
  intro L _ x y ht M hm s p
  have hs := angle_skew L ht hr
  have hn : star (-angle L ρ x y) = -(-angle L ρ x y) := by rw [star_neg,hs]
  have hv : Thin (2*(μ/2)) (-angle L ρ x y) C := by
    rw [mul_div_cancel₀ _ (by norm_num)]; exact (h L x y ht).neg
  simp only [spinRot,exp_star_skew (rotor_skew hs),← map_neg]
  exact runs hv (half_pos hμ) hn hm s p

end Batch

end Batch

section Rooted

/-! ## Decompositions of translated observables with fixed parity -/

namespace Flow
open Real
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p q : Label L} {S T : Finset (Cell L)}
  {X Y : Family L d} {i : Cell L} {n m : ℕ} {a b u v μ ν : ℝ} {s t : Bit}

def degree (p : Label L) : Bit := ∑ i, (p.k i : Bit)

theorem degree_add (p q : Label L) : degree (p+q) = degree p + degree q := by
  unfold degree
  change (∑ i, ((p.k i+q.k i:ℤ) : Bit)) = _
  rw [← Finset.sum_add_distrib]
  simp

theorem degree_move (p : Label L) (i : Cell L) : degree (p.move i) = degree p :=
  Equiv.sum_comp (Equiv.subRight i) (fun r => (p.k r : Bit))

theorem Homog.times (h : Homog F p X) (k : Homog F q Y) : Homog F (p+q) (X*Y) :=
  fun r => (h r).times (k r)

theorem Homog.complex (h : Homog F p X) (z : ℂ) : Homog F p (z • X) :=
  fun r => ⟨fun i => ((h r).particle i).smul z,fun i => ((h r).face i).smul_right z,
    fun j => ((h r).loop j).smul_right z⟩

def Strand (F : Tests L d) (S : Finset (Cell L)) (s : Bit) (X : Family L d) (a : ℝ) :=
  Supported F.net S X ∧ SmallNorm X a ∧ ∃ p, Homog F p X ∧ degree p = s

abbrev Fixed (F : Tests L d) (S : Finset (Cell L)) (s : Bit) :=
  Budget (Strand F S s)

theorem Strand.mul (h : Strand F S s X a) (k : Strand F S t Y b) (ha : 0 ≤ a) :
    Strand F S (s+t) (X*Y) (a*b) := by
  obtain ⟨hx,hn,p,hp,rfl⟩ := h
  obtain ⟨hy,hm,q,hq,rfl⟩ := k
  exact ⟨fun r => mul_mem (hx _) (hy _),fun r => (norm_mul_le _ _).trans
    (mul_le_mul (hn _) (hm _) (norm_nonneg _) ha),_,hp.times hq,degree_add _ _⟩

theorem Fixed.mul (h : Fixed F S s X a) (k : Fixed F S t Y b) :
    Fixed F S (s+t) (X*Y) (a*b) := by
  simpa only [one_mul] using Budget.bilinear (R := Strand F S (s+t)) h k
    (· * ·) continuous_mul add_mul mul_add zero_le_one (by
      intro A c B e h k hc he
      rw [one_mul]
      exact Budget.atom (h.mul k hc) (mul_nonneg hc he))

def Anchored (F : Tests L d) (μ : ℝ) (s : Bit) (X : Family L d) (a : ℝ) :=
  ∃ S n u, Size F.net.D S n ∧ 0 ∈ S ∧ Strand F S s X u ∧ 0 ≤ u ∧ a = price 2 μ n u

abbrev Rooted (F : Tests L d) (μ : ℝ) (s : Bit) := Budget (Anchored F μ s)

theorem Fixed.rooted (h : Fixed F S s X a) (hs : Size F.net.D S n) (hz : 0 ∈ S) (μ : ℝ) :
    Rooted F μ s X (price 2 μ n a) := by
  apply Budget.map h id continuous_id (fun _ _ => rfl) (by positivity)
  intro Y b hy hb
  exact Budget.atom ⟨_,_,_,hs,hz,hy,hb,rfl⟩ (price_nonneg hb)

theorem Rooted.scale (h : Rooted F μ s X a) (z : ℂ) : Rooted F μ s (z • X) (‖z‖*a) := by
  apply Budget.scale h z
  rintro Y u ⟨S,n,b,hs,hz,⟨hy,hb,p,hp,hd⟩,hn,rfl⟩ _
  refine ⟨_,_,‖z‖*b,hs,hz,⟨fun i => (F.net.reg _).smul_mem (hy i) z,?_,_,
    hp.complex z,hd⟩,by positivity,?_⟩
  · intro i; rw [Pi.smul_apply,norm_smul]; gcongr; exact hb i
  unfold price; ring

theorem price_mul (hn : 0 < n) (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    price 2 μ (n+m) (u*v) ≤ 4 * price 2 μ n u * price 2 μ m v := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : ((n:ℝ)+m)^2 ≤ (2*(n:ℝ)*m)^2 := by gcongr; nlinarith
  unfold price
  rw [Nat.cast_add,mul_add,exp_add]
  convert mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ exp (μ*n)*exp (μ*m)*(u*v) by positivity) using 1 <;> ring

end Flow
namespace Flow
open Real
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p q : Label L} {S T : Finset (Cell L)}
  {X Y : Family L d} {i : Cell L} {n m : ℕ} {a b u v μ ν : ℝ} {s t : Bit}

theorem Rooted.shift_mul (h : Rooted F μ s X a) (k : Rooted F μ t Y b)
    (hi : cd 0 i ≤ F.net.D) :
    Rooted F μ (s+t) (fun r => X r * Y (r+i)) (4*a*b) := by
  apply Budget.bilinear h k (fun A B r => A r * B (r+i))
  · apply continuous_pi; intro r
    exact ((continuous_apply r).comp continuous_fst).mul
      ((continuous_apply (r+i)).comp continuous_snd)
  · intro A B X; funext r; simp only [Pi.add_apply,add_mul]
  · intro A B X; funext r; simp only [Pi.add_apply,mul_add]
  · norm_num
  · rintro A u B v ⟨S,n,c,hs,h₀,⟨hx,hc,p,hp,rfl⟩,hc',rfl⟩
      ⟨T,m,e,ht,ht₀,⟨hy,he,q,hq,rfl⟩,he',rfl⟩ _ _
    have hn : Near F.net.D S (moveBy i T) :=
      ⟨0,h₀,i,by simpa [mem_move] using ht₀,hi⟩
    refine Budget.mono (Budget.atom ⟨_,_,_,hs.glue (ht.move i) hn,Finset.mem_union_left _ h₀,
      ⟨hx.pair (hy.shift i),?_,_,hp.times (hq.shift i),?_⟩,mul_nonneg hc' he',rfl⟩
      (price_nonneg (mul_nonneg hc' he'))) (price_mul hs.pos ht.pos hc' he')
    · exact fun r => (norm_mul_le _ _).trans (mul_le_mul (hc r) (he _) (norm_nonneg _) hc')
    rw [degree_add,degree_move]

theorem Rooted.mul (h : Rooted F μ s X a) (k : Rooted F μ t Y b) :
    Rooted F μ (s+t) (X*Y) (4*a*b) := by
  change Rooted F μ (s+t) (fun r => X r * Y r) _
  simpa only [add_zero] using h.shift_mul k (i := 0) (by simp)

theorem Rooted.ham (h : Rooted F μ s X a) : Ham F.high μ (∑ r, X r) a := by
  apply Budget.linear h (fun X => ∑ i, X i) (by fun_prop)
    (by simp only [Pi.add_apply,Finset.sum_add_distrib,implies_true])
  rintro X c ⟨S,n,b,hs,_,⟨hy,hb,p,hp,_⟩,hn,rfl⟩ _
  exact priced hs hy (P := Term F.high) ⟨p,hp.high,Or.inl hb⟩ hn

theorem Rooted.input (h : Rooted F μ 1 X a) : Input F.high μ (∑ r, X r) a := by
  rw [Input,ite_eq_right (by simp [Tests.high])]
  apply Budget.linear h (fun X => ∑ i, X i) (by fun_prop)
    (by simp only [Pi.add_apply,Finset.sum_add_distrib,implies_true])
  rintro X c ⟨S,n,b,hs,_,⟨hy,hb,p,hp,hd⟩,hn,rfl⟩ _
  refine priced hs hy (P := Changing F.high) ⟨p,hp.high,hb,?_⟩ hn
  intro hi
  simp [degree,hi.1] at hd

theorem Rooted.point (h : Rooted F μ s X a) (r : Cell L) : Observable F.net r μ (X r) a := by
  apply Budget.linear h (fun X => X r) (continuous_apply _) (fun _ _ => rfl)
  rintro X c ⟨S,n,b,hs,hz,⟨hy,hb,_⟩,_,rfl⟩ _
  exact Flow.point (hs.move r) (by simpa [mem_move] using hz) (hy r) (hb r)

end Flow
/-! ## On-site mixing does not enlarge supports -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}

def embed (hn : Normal χ) : Obs L →⋆ₐ[ℂ] Op (World L α) :=
  (Sector.rotation (gates_reflect hn L).unit).comp (copy α)

theorem embed_apply (hn : Normal χ) (A : Obs L) :
    embed hn A = dress (gates L χ) (copy α A) := rfl

theorem embed_norm (hn : Normal χ) (A : Obs L) : ‖embed hn A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ _

theorem embed_fixed (hn : Normal χ) (h : ∀ i, Commute A (az i)) :
    embed hn A = copy α A := by
  rw [embed_apply,dress,(copy_gates χ h).symm.eq,mul_assoc,(gates_reflect hn L).unit.2,mul_one]

theorem cross_map {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (f : Op D →⋆ₐ[ℂ] Op E) {X Y : Op D} (h : Cross X Y s) : Cross (f X) (f Y) s := by
  unfold Cross at *
  rw [← map_mul,← map_mul,← map_smul,h]

theorem embed_cross (hn : Normal χ) (h : ∀ i, Commute A (az i)) (hB : Cross A B t) :
    Cross (copy α A) (embed hn B) t := by
  rw [← embed_fixed hn h]
  exact cross_map _ hB

theorem embed_az (hn : Normal χ) (h : Cross (az i) A t) :
    Cross (copy α (az i)) (embed hn A) t :=
  embed_cross hn (az_az i) h

theorem embed_W (hn : Normal χ) (h : Cross (W i) A t) :
    Cross (copy α (W i)) (embed hn A) t :=
  embed_cross hn (fun _ => (az_W _ _).symm) h

theorem embed_loop {s : Site L} (hn : Normal χ) (h : Cross (loopCheck s) A t) :
    Cross (copy α (loopCheck s)) (embed hn A) t :=
  embed_cross hn (fun _ => (az_loop _ _).symm) h

theorem gates_one (hn : Normal χ) (hx : Here {i} X) :
    dress (gates L χ) X = dress (gate χ i) X := by
  have hu := word_unitary (f := gate χ) (l := (cells L).erase i) fun j _ =>
    (gate_reflect hn j).unit
  rw [gates_split χ i,dress,dress,star_mul,mul_assoc (gate χ i) _ X,
    (gate_rest χ i hx).symm.eq,← mul_assoc (gate χ i) X,
    ← mul_assoc _ (star (word _ _)),mul_assoc _ _ (star (word _ _)),hu.2,mul_one]

theorem gate_disjoint (hn : Normal χ) (h : Here S X) (hy : Here {i} Y) (hi : i ∉ S) :
    Commute (dress (gates L χ) X) Y := by
  have ht : Here {i} (dress (gates L χ) Y) := by
    rw [gates_one hn hy,dress]
    have hu := here_gate (χ := χ) (Finset.mem_singleton_self i)
    exact (hu.mul hy).mul hu.star
  have he := h.comm ht (Finset.disjoint_singleton_right.mpr hi)
  have hu := (gates_reflect hn L).unit
  have hx := he.map (Sector.rotation hu)
  change Commute (dress (gates L χ) X) (dress (gates L χ) (dress (gates L χ) Y)) at hx
  have hh := dress_cancel hu Y
  rw [(gates_reflect hn L).herm.star_eq] at hh
  rwa [hh] at hx

theorem embed_support (hn : Normal χ) (h : On S A) : Here S (embed hn A) := by
  have hx := here_up (Option α) h
  exact ⟨fun i hi a b => gate_disjoint hn hx (here_slot (Finset.mem_singleton_self i) a b)
      (Finset.mem_compl.mp hi),
    fun i hi a => gate_disjoint hn hx (here_up _ (On.spin (Finset.mem_singleton_self _) a)) hi⟩

end Patch

end Rooted

section CellCharges

/-! ## Face and loop signs of the spin families -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}

variable {U V : Spins L} {p : Axis} {a : Bool}

def Signs (U : Spins L) : Prop :=
  ∃ (f : Cell L → Bit) (g : Cell L → Site L → Bit),
    (∀ r b, Cross (W b) (U r) (f (b-r))) ∧
    (∀ r j, Cross (loopCheck j) (U r) (g r j))

theorem Signs.mul (h : Signs U) (k : Signs V) : Signs (U*V) := by
  obtain ⟨f,g,h₁,h₂⟩ := h
  obtain ⟨f',g',k₁,k₂⟩ := k
  exact ⟨f+f',g+g',fun r b => (h₁ r b).mul_right (k₁ r b),
    fun r j => (h₂ r j).mul_right (k₂ r j)⟩

theorem spin_faces (L : ℕ) [NeZero L] (a : Bool) (p : Axis) :
    ∃ x y : Cell L, ∀ i b : Cell L, Cross (σ (i,a) p) (W b) (δ i (b+x)+δ i (b+y)) := by
  cases a <;> fin_cases p
  · exact ⟨0,ey,fun i b => by rw [add_zero]; exact sa_x_W i b⟩
  · exact ⟨0,ex,fun i b => by rw [add_zero]; exact sa_y_W i b⟩
  · exact ⟨ex,ey,tz_W⟩
  · exact ⟨ex,diagStep,ax_W⟩
  · exact ⟨ey,diagStep,sb_y_W⟩
  · exact ⟨ex,ey,sb_z_W⟩

theorem spin_signs (a : Bool) (p : Axis) (i : Cell L) : Signs (localSpin a p i) := by
  obtain ⟨x,y,h⟩ := spin_faces L a p
  choose g hg using fun (r : Cell L) (j : Site L) =>
    (loop_path j.1 j.2).pauli (r+i,a) p
  refine ⟨fun b => δ i (b+x)+δ i (b+y),g,?_,fun r j => (hg r j).symm⟩
  intro r b
  have he (z : Cell L) : δ i (b-r+z) = δ (r+i) (b+z) := by
    rw [← δ_shift _ _ r,add_comm i,show b-r+z+r=b+z by abel]
  simp only [he]
  exact (h _ _).symm

theorem arc_signs (hL : 2 ≤ L) (h : ∀ r, Arc (r+i) (r+j) (U r)) : Signs U := by
  refine ⟨0,0,fun r b => cross_zero.mpr ((h r).flux hL b).symm,?_⟩
  intro r s
  have e := (h r).path (loop_path s.1 s.2)
  rw [overlap,bit_pair] at e
  exact e.symm

theorem spin_inside (hi : i ∈ S) (a : Bool) (p : Axis) (r : Cell L) :
    On (moveBy r S) (localSpin a p i r) :=
  On.spin (i := (r+i,a)) (by simpa [mem_move] using hi) _

def mapped (hn : Normal χ) (U : Spins L) : Family L (World L α) :=
  fun r => embed hn (U r)

theorem mapped_mul (hn : Normal χ) (U V : Spins L) :
    mapped hn (U*V) = mapped hn U * mapped hn V := by
  funext r; simp only [mapped,Pi.mul_apply,map_mul]

variable (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m) (hL : 2 ≤ L) (hn : Normal χ)

theorem neutral_fixed (h : Signs U) (ha : ∀ r b, Commute (U r) (az b))
    (hs : ∀ r, On (moveBy r S) (U r)) (hu : SmallNorm U u) :
    Fixed (tests hd hm hL) S 0 (mapped hn U) u := by
  obtain ⟨f,g,hf,hg⟩ := h
  refine Budget.atom ⟨fun r => (chart hd hm hL).include_local (embed_support hn (hs r)),
    fun r => (embed_norm hn _).trans (hu r),⟨0,f,g⟩,?_,by simp [degree]⟩
      ((norm_nonneg _).trans (hu 0))
  intro r
  refine ⟨?_,fun b => embed_W hn (hf r b),fun j => embed_loop hn (hg r j)⟩
  intro b
  change Change (num o b) (embed hn (U r)) 0
  rw [embed_fixed hn (ha r),change_zero]
  exact num_copy (ha r b).symm

theorem longitudinal_fixed (hi : i ∈ S) (a : Bool) :
    Fixed (tests hd hm hL) S 0 (mapped hn (localSpin a 2 i)) 1 := by
  refine neutral_fixed hd hm hL hn (spin_signs a 2 i) ?_ (spin_inside hi _ _)
    (fun r => (norm_σ _ _).le)
  intro r b
  cases a
  · exact (az_tz _ _).symm
  exact (sa_sb _ _ _ _).symm.mul_right (sb_same _ _ _)

end Patch
/-! ## Resolving an individual cell into the dimer sign and the register value -/
namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}


abbrev Level (α : Type) := Bool × Option α

def slice (i : Cell L) (e : Level α) : Op (World L α) :=
  (if e.1 then reject (copy α (az i)) else accept (copy α (az i))) *
    slot (Space L) i e.2 e.2

theorem slice_total (i : Cell L) : ∑ e : Level α, slice i e = 1 := by
  simp only [Level,Fintype.sum_prod_type,slice,Fintype.sum_bool,↓reduceIte,
    Bool.false_eq_true,← Finset.mul_sum,slot_sum,mul_one,add_comm (reject _),
    accept_add_reject]

theorem slice_here (hi : i ∈ S) (e : Level α) : Here S (slice i e) := by
  have h : Here S (copy α (az i)) := here_up _ (az_support hi)
  apply Here.mul _ (here_slot hi _ _)
  split
  · exact Here_reject h
  exact ((Here.one _ _).add h).scale _

theorem slice_comm (e : Level α) (h : Commute A (az i)) :
    Commute (copy α A) (slice i e) := by
  apply Commute.mul_right _ (up_slot _ _ _ _)
  split
  · exact accept_commute (h.map (copy α)).neg_right
  exact accept_commute (h.map (copy α))

theorem slice_proj (i : Cell L) (e : Level α) : IsStarProjection (slice i e) := by
  have h := (az_reflect i).map (copy α)
  have k : Commute (copy α (az i)) (slot (Space L) i e.2 e.2) := up_slot _ _ _ _
  unfold slice
  split
  · exact h.defect.mul (slot_proj _ _) (accept_commute k.symm.neg_right).symm
  exact h.proj.mul (slot_proj _ _) (accept_commute k.symm).symm

theorem slice_dimer (i : Cell L) (e : Level α) :
    copy α (az i) * slice i e = if e.1 then -slice i e else slice i e := by
  have h := (az_reflect i).map (copy α)
  rw [slice,← mul_assoc]
  split
  · have hh := mul_accept h.neg
    rw [neg_mul,neg_eq_iff_eq_neg] at hh
    rw [reject,hh,neg_mul]
  rw [mul_accept h]

theorem slice_slot (i : Cell L) (e : Level α) (a : Option α) :
    slot (Space L) i a a * slice i e = if a = e.2 then slice i e else 0 := by
  have k : Commute (copy α (az i)) (slot (Space L) i a a) := up_slot _ _ _ _
  have h : Commute (slot (Space L) i a a)
      (if e.1 then reject (copy α (az i)) else accept (copy α (az i))) := by
    split
    · exact accept_commute k.symm.neg_right
    exact accept_commute k.symm
  rw [slice,← mul_assoc,h.eq,mul_assoc,slot_mul]
  by_cases ha : a=e.2 <;> simp [ha]

theorem slice_sign (i : Cell L) (e : Level α) :
    sign α i * slice i e = if e.2.isSome then -slice i e else slice i e := by
  obtain ⟨p,a⟩ := e
  cases a <;> simp [sign,empty,sub_mul,add_mul,slice_slot]

theorem slice_ghost (i : Cell L) (e : Level α) :
    ghost α i * slice i e = if e.1 ^^ e.2.isSome then slice i e else 0 := by
  have he : tagged α i * slice i e =
      if e.1 ^^ e.2.isSome then -slice i e else slice i e := by
    rw [tagged,mul_assoc,slice_sign]
    cases ha : e.2.isSome <;> cases hp : e.1 <;>
      simp [slice_dimer,hp]
  rw [ghost,reject]
  split
  · apply accept_fixed; rw [neg_mul,he,ite_eq_left ‹_›,neg_neg]
  apply reject_fixed; rw [he,ite_eq_right ‹_›]

def block (i : Cell L) (e f : Level α) (X : Op (World L α)) :=
  slice i e * X * slice i f

theorem block_zero {e f : Level α} (he : e.1 = f.1) (h : Cross (copy α (az i)) X 1) :
    block i e f X = 0 := by
  have hc (s : Level α) := slice_comm s (Commute.refl (az i))
  apply ((Cross.comm_mul_right (hc e) h).mul_right_comm (hc f)).vanish
    ((az_reflect i).map _) _ one_ne_zero
  rw [Commute,SemiconjBy,← mul_assoc,← mul_assoc,slice_dimer,he,
    mul_assoc _ (slice _ _) _,(hc f).symm.eq,slice_dimer]
  split <;> simp

theorem block_norm (i : Cell L) (e f : Level α) (X : Op (World L α)) :
    ‖block i e f X‖ ≤ ‖X‖ := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _ (slice_proj i f))).trans
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ (slice_proj i e)))

end Patch
/-! ## Charge changes and parity, with coincident patch labels allowed -/
namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}


theorem block_here (hx : Here S X) (hi : i ∈ S) (e f : Level α) :
    Here S (block i e f X) :=
  ((slice_here hi _).mul hx).mul (slice_here hi _)

theorem block_change {Z : Cell L → Op (World L α)} {v : Level α → ℤ}
    (hz : ∀ j, Here {j} (Z j)) (hp : IsStarProjection (Z i))
    (hv : ∀ e, Z i * slice i e = (v e : ℝ) • slice i e)
    (hx : Here {i} X) (j : Cell L) (e f : Level α) :
    Change (Z j) (block i e f X) ((v e-v f)*hit j i) := by
  by_cases hj : j = i
  · subst j
    have he := congrArg star (hv f)
    rw [star_mul,(slice_proj i f).isSelfAdjoint.star_eq,hp.isSelfAdjoint.star_eq,
      star_smul,star_trivial,(slice_proj i f).isSelfAdjoint.star_eq] at he
    rw [Change,hit,ite_eq_left rfl,mul_one,Int.cast_sub,sub_smul,block,Ring.lie_def,
      ← mul_assoc,← mul_assoc,hv,Matrix.smul_mul,Matrix.smul_mul,
      mul_assoc _ (slice _ _) _,he,Matrix.mul_smul]
  rw [hit,ite_eq_right hj,mul_zero,change_zero]
  exact (hz j).comm (block_here hx (Finset.mem_singleton_self i) _ _)
    (Finset.disjoint_singleton.mpr hj)

def tagValue (e : Level α) : ℤ := if e.1 ^^ e.2.isSome then 1 else 0
def modeValue (p : α) (e : Level α) : ℤ := if some p = e.2 then 1 else 0

def loadAt (o : α → Cell L) (i : Cell L) (e : Level α) (b : Cell L) : ℤ :=
  tagValue e * hit b i + ∑ p, modeValue p e * hit (b-o p) i

theorem block_num (o : α → Cell L) (hx : Here {i} X) (b : Cell L) (e f : Level α) :
    Change (num o b) (block i e f X) (loadAt o i e b - loadAt o i f b) := by
  have hg : Change (ghost α b) (block i e f X) ((tagValue e-tagValue f)*hit b i) :=
    block_change (Z := ghost α) (v := tagValue)
      (fun j => ghost_support (Finset.mem_singleton_self j)) (ghost_proj _ _)
      (by intro a; rw [slice_ghost,tagValue]; split <;> simp) hx b e f
  have hp (p : α) : Change (occupied (b-o p) p) (block i e f X)
      ((modeValue p e-modeValue p f)*hit (b-o p) i) :=
    block_change (Z := fun j => occupied j p) (v := modeValue p)
      (fun j => here_slot (Finset.mem_singleton_self j) _ _) (occupied_proj _ _)
      (by intro a; rw [occupied,slice_slot,modeValue]; split <;> simp) hx _ e f
  unfold Change at *
  rw [num,particles,Ring.lie_def,add_mul,mul_add,add_sub_add_comm,← Ring.lie_def,hg,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,loadAt,loadAt,add_sub_add_comm,
    ← sub_mul,← Finset.sum_sub_distrib,Int.cast_add,Int.cast_sum,add_smul,Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← sub_mul,← Ring.lie_def,hp]

omit [NeZero L] in
theorem load_move (o : α → Cell L) (i r b : Cell L) (e : Level α) :
    loadAt o (r+i) e b = loadAt o i e (b-r) := by
  have he (k : Cell L) : hit k (r+i) = hit (k-r) i := by
    simp [hit,sub_eq_iff_eq_add,add_comm i r]
  rw [loadAt,loadAt,he]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [he,sub_right_comm]

theorem load_sum (o : α → Cell L) (i : Cell L) (e : Level α) :
    (∑ b, (loadAt o i e b : Bit)) = if e.1 then 1 else 0 := by
  have ht (k : Cell L) : (∑ b, (hit b k : Bit)) = 1 := by simp [hit]
  have hs (p : α) : (∑ b, (hit (b-o p) i : Bit)) = 1 :=
    (Equiv.sum_comp (Equiv.subRight (o p)) (fun b => (hit b i : Bit))).trans (ht _)
  simp only [loadAt,Int.cast_add,Int.cast_mul,Int.cast_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,ht,mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hs,mul_one]
  obtain ⟨a,x⟩ := e
  cases a <;> cases x <;> simp [modeValue,tagValue,bit_pair]

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}

def splitCost (α : Type) [Fintype α] : ℝ := (Fintype.card (Level α) : ℝ)^2

omit [DecidableEq α] in
theorem splitCost_ge (α : Type) [Fintype α] : 1 ≤ splitCost α := by
  have h : (1:ℝ) ≤ Fintype.card (Level α) := by exact_mod_cast Fintype.card_pos
  exact one_le_pow₀ h

def component (i : Cell L) (e f : Level α) (X : Family L (World L α)) :
    Family L (World L α) := fun r => block (r+i) e f (X r)

theorem components (i : Cell L) (X : Family L (World L α)) :
    (∑ e, ∑ f, component i e f X) = X := by
  funext r
  simp only [Finset.sum_apply,component,block,← Finset.mul_sum,slice_total,mul_one,
    ← Finset.sum_mul,one_mul]

theorem load_degree (o : α → Cell L) (i : Cell L) {e f : Level α} (he : e.1 ≠ f.1) :
    ∑ b, ((loadAt o i e b - loadAt o i f b : ℤ) : Bit) = 1 := by
  rw [show (∑ b, ((loadAt o i e b - loadAt o i f b : ℤ) : Bit)) =
      (∑ b, (loadAt o i e b : Bit)) - ∑ b, (loadAt o i f b : Bit) by
        simp only [Int.cast_sub,Finset.sum_sub_distrib],
    load_sum,load_sum,sub_eq_add_neg,bit_neg]
  cases h : e.1 <;> cases k : f.1 <;> simp_all

variable (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m) (hL : 2 ≤ L) (hn : Normal χ)
  {U : Spins L}

theorem component_fixed (hi : i ∈ S) (h : Signs U) (hu : SmallNorm U 1)
    (ha : ∀ r, Cross (az (r+i)) (U r) 1) (hs : ∀ r, On {r+i} (U r)) (e f : Level α) :
    Fixed (tests hd hm hL) S 1 (component i e f (mapped hn U)) 1 := by
  by_cases he : e.1 = f.1
  · have hz : component i e f (mapped hn U) = 0 :=
      funext fun r => block_zero he (embed_az hn (ha r))
    rw [hz]
    exact Budget.zero_le zero_le_one
  obtain ⟨g,l,hg,hl⟩ := h
  have hs' (r) : Here {r+i} (embed hn (U r)) := embed_support hn (hs r)
  refine Budget.atom ⟨?_,?_,⟨fun b => loadAt o i e b-loadAt o i f b,g,l⟩,?_,
    load_degree o i he⟩ zero_le_one
  · intro r
    apply (chart hd hm hL).include_local
    exact (block_here (hs' r) (Finset.mem_singleton_self _) e f).mono
      (Finset.singleton_subset_iff.mpr (by simpa [mem_move] using hi))
  · exact fun r => (block_norm _ _ _ _).trans ((embed_norm hn _).trans (hu r))
  intro r
  refine ⟨?_,fun b => (Cross.comm_mul_right (slice_comm e (az_W _ _).symm)
      (embed_W hn (hg r b))).mul_right_comm (slice_comm f (az_W _ _).symm),
    fun j => (Cross.comm_mul_right (slice_comm e (az_loop _ _).symm)
      (embed_loop hn (hl r j))).mul_right_comm (slice_comm f (az_loop _ _).symm)⟩
  intro b
  have hh := block_num o (hs' r) b e f
  rw [load_move,load_move] at hh
  exact hh

theorem transverse_fixed (hi : i ∈ S) (a : Bool) {p : Axis} (hp : p ≠ 2) :
    Fixed (tests hd hm hL) S 1 (mapped hn (localSpin a p i)) (splitCost α) := by
  have he (e f : Level α) := component_fixed hd hm hL hn hi (spin_signs a p i)
    (fun _ => (norm_σ _ _).le)
    (fun r => by simpa only [localSpin,δ,↓reduceIte] using (transverse_az (r+i,a) hp (r+i)).symm)
    (fun r => On.spin (i := (r+i,a)) (Finset.mem_singleton_self _) p) e f
  simpa only [components,Finset.card_univ,mul_one,splitCost,sq] using
    Budget.finite_sum (s := Finset.univ) fun e _ =>
      Budget.finite_sum (s := Finset.univ) fun f _ => he e f

end Patch

end CellCharges

section SpinBounds

/-! ## Splitting a path operator at its two endpoints -/
namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}

open Real
variable {U : Spins L} {n : ℕ} {w : ℝ}

theorem endSpin_cancel (i : Cell L) (U : Spins L) : localSpin true 0 i * (localSpin true 0 i * U) = U := by
  funext r
  simp only [localSpin,Pi.mul_apply,← mul_assoc,σ_sq,one_mul]

theorem endSpin_norm (i : Cell L) (U : Spins L) (r : Cell L) :
    ‖(localSpin true 0 i * U) r‖ = ‖U r‖ :=
  CStarRing.norm_coe_unitary_mul (⟨_,(ax_reflect (r+i)).unit⟩ : unitary _) _

theorem closed_az (h : Arc i j A) (b : Cell L) :
    Commute (ax j * (ax i * A)) (az b) := by
  have he := (ax_az j b).mul_left ((ax_az i b).mul_left (h.dimer b))
  rw [← add_assoc (δ i b),bit_pair,zero_add,bit_pair,cross_zero] at he
  exact he

theorem shrink_norm (h : Segment ν S n i j U u) :
    SmallNorm (localSpin true 0 j * (localSpin true 0 i * U)) (exp (-(ν*n))*u) := by
  intro r
  rw [endSpin_norm,endSpin_norm,Real.exp_neg,inv_mul_eq_div,le_div_iff₀' (exp_pos _)]
  exact h.bound r

variable (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m) (hL : 2 ≤ L)
  (hn : Normal χ) (hw : splitCost α ≤ w)

theorem endSpin_fixed (hi : i ∈ S) :
    Fixed (tests hd hm hL) S 1 (mapped hn (localSpin true 0 i)) (splitCost α) :=
  transverse_fixed hd hm hL hn hi true (by decide : (0:Axis) ≠ 2)

include hw in
theorem arc_fixed (h : Segment ν S n i j U u) :
    Fixed (tests hd hm hL) S 0 (mapped hn U) (w^2 * (exp (-(ν*n))*u)) := by
  have hc := neutral_fixed hd hm hL hn
    ((spin_signs true 0 j).mul ((spin_signs true 0 i).mul (arc_signs hL h.arc)))
    (fun r b => closed_az (h.arc r) b)
    (fun r => (spin_inside h.finish true 0 r).mul
      ((spin_inside h.start true 0 r).mul (h.inside r))) (shrink_norm h)
  have he := (Fixed.mul (Budget.mono (endSpin_fixed hd hm hL hn h.start) hw)
    (Budget.mono (endSpin_fixed hd hm hL hn h.finish) hw)).mul hc
  rw [bit_pair,zero_add,← sq,← mapped_mul,← mapped_mul,mul_assoc] at he
  simpa only [endSpin_cancel] using he

include hw in
theorem arc_rooted (hp : 0 < μ) (hv : 2*μ ≤ ν) (h : pieces ν U u) :
    Rooted (tests hd hm hL) μ 0 (mapped hn U) (factor 2 μ * w^2 * u) := by
  have hu := h.nonneg
  obtain ⟨n,S,i,j,h₀,h⟩ := h
  have hs := Size.of_shape (tests hd hm hL).net.pos h.shape ⟨0,h₀⟩
  apply Budget.mono ((arc_fixed hd hm hL hn hw h).rooted hs h₀ μ)
  apply (price_bound _ _ hp (by positivity)).trans
  rw [mul_assoc (factor 2 μ)]
  apply mul_le_mul_of_nonneg_left _ (factor_pos _ hp).le
  rw [mul_left_comm,← mul_assoc (exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mul_le_of_le_one_left hu (Real.exp_le_one_iff.mpr
    (by rw [← sub_eq_add_neg]; exact sub_nonpos.mpr (by gcongr)))

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}

open Real
variable {U : Spins L} {w : ℝ} {a : Bool} {p : Axis}

def spinParity (p : Axis) : Bit := if p = 2 then 0 else 1

def surcharge (μ w : ℝ) := 4*(factor 2 μ * w^2)

theorem surcharge_nonneg (hp : 0 < μ) (w : ℝ) : 0 ≤ surcharge μ w :=
  mul_nonneg (by norm_num) (mul_nonneg (factor_pos _ hp).le (sq_nonneg _))

theorem mapped_smul (hn : Normal χ) (z : ℂ) (U : Spins L) :
    mapped hn (z • U) = z • mapped hn U := by
  funext r
  simp only [mapped,Pi.smul_apply,map_smul]

theorem mapped_cont (hn : Normal χ) : Continuous (mapped (L := L) hn) := by
  apply continuous_pi
  intro r
  exact (embed hn).toAlgHom.toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply r)

variable (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m) (hL : 2 ≤ L)
  (hn : Normal χ) (hw : splitCost α ≤ w) (hp : 0 < μ) (hv : 2*μ ≤ ν)

include hw in
theorem initial_fixed (a : Bool) (p : Axis) :
    Fixed (tests hd hm hL) {0} (spinParity p) (mapped hn (localSpin a p 0)) w := by
  rw [spinParity]
  split
  · subst p
    exact Budget.mono (longitudinal_fixed hd hm hL hn (Finset.mem_singleton_self _) _)
      ((splitCost_ge _).trans hw)
  exact Budget.mono (transverse_fixed hd hm hL hn (Finset.mem_singleton_self _) a ‹_›) hw

include hw hp hv in
theorem run_rooted (h : Run (localSpin a p 0) ν (surcharge μ w) U u) :
    Rooted (tests hd hm hL) μ (spinParity p) (mapped hn U) (price 2 μ 1 w * u) := by
  induction h with
  | base =>
    rw [mul_one]
    exact (initial_fixed hd hm hL hn hw _ _).rooted (Size.one _ _) (Finset.mem_singleton_self _) μ
  | scale z _ ih =>
    rw [mapped_smul,mul_left_comm]
    exact ih.scale z
  | @step A B x y h _ ih =>
    have hh := (arc_rooted hd hm hL hn hw hp hv h).mul ih
    rw [zero_add] at hh
    rw [mapped_mul,show price 2 μ 1 w * (surcharge μ w * x * y) =
      4 * (factor 2 μ*w^2*x) * (price 2 μ 1 w * y) by unfold surcharge; ring]
    exact hh

include hw hp hv in
theorem rotated_rooted (h : Budget (Run (localSpin a p 0) ν (surcharge μ w)) U u) :
    Rooted (tests hd hm hL) μ (spinParity p) (mapped hn U) (price 2 μ 1 w * u) := by
  refine Budget.map h _ (mapped_cont hn) ?_ (price_nonneg (zero_le_one.trans
    ((splitCost_ge α).trans hw))) (fun _ _ h _ => run_rooted hd hm hL hn hw hp hv h)
  intro U V
  funext r
  simp only [mapped,Pi.add_apply,map_add]

end Patch
namespace Bridge
open Patch Kitaev.Flow

/-- The rotated image of every translated Pauli matrix, before summing over cells. -/
def Spins {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
    (S : Sector (Space L) D) (F : Tests L D) (μ U : ℝ) :=
  ∀ a : Bool, ∀ p : Axis, Rooted F μ (spinParity p) (fun r => S.act (σ (r,a) p)) U

end Bridge

namespace Patch
open Tensor Registers Paths Kitaev.Flow Batch
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {i j k r b : Cell L} {S : Finset (Cell L)}
  {A B : Obs L} {X Y : Op (World L α)} {s t : Bit} {m u μ ν : ℝ}

variable {ρ : ℝ} {n : ℕ}

def overhead (n : ℕ) := (2*(25*(n:ℝ)^2+1))^2

omit [DecidableEq α] in
theorem Profile.overhead (h : Profile o χ n) : splitCost α ≤ overhead n := by
  simp only [splitCost,Patch.overhead,Level,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_option,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  gcongr
  exact h.cast_card

theorem overhead_ge (n : ℕ) : 1 ≤ overhead n :=
  one_le_pow₀ (by nlinarith [sq_nonneg (n:ℝ)] : 1 ≤ 2*(25*(n:ℝ)^2+1))

def ControlledPlan (P : Plan ρ) (U : ℝ) :=
  ∀ (L : ℕ) [NeZero L] (α : Type) [Fintype α] [DecidableEq α]
    {o : α → Cell L} {χ : α → ℝ} (h : Profile o χ P.k)
    {K : Triple} (hk : Region ρ K) (hL : 2 ≤ L),
    Bridge.Spins (sector L h.norm hk P.subunit) (tests h.size (P.scale hk) hL) P.μ U

theorem control_exists (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ (P : Plan ρ) (U : ℝ), 1 ≤ U ∧ ControlledPlan P U := by
  obtain ⟨ν,C,hν,hc,h⟩ := Batch.spins hr.le hr'
  obtain ⟨P,hp⟩ := plan_exists hr hr' (half_pos hν)
  let M := surcharge P.μ (overhead P.k)
  have hm : 0 ≤ M := surcharge_nonneg P.pos _
  refine ⟨P,price 2 P.μ 1 (overhead P.k) * rotCost ν M C,
    one_le_mul_of_one_le_of_one_le ((overhead_ge _).trans (le_price (by decide) P.pos.le
      (zero_le_one.trans (overhead_ge _)))) (rotCost_ge hν hm (zero_le_one.trans hc)),?_⟩
  intro L _ α _ _ o χ ho K hk hL a p
  exact rotated_rooted ho.size (P.scale hk) hL ho.norm ho.overhead P.pos
    (by linarith : 2*P.μ ≤ ν) (h L _ _ hk.2.2 M hm a p)

end Patch

end SpinBounds

end Kitaev
