module

public import Kitaev.PhysicalBand

/-!
# Norm bounds and locality

This module establishes norm closure for weighted local decompositions, bounds spatial
supports using periodic geometry, Pauli generation, and overlap counting, and provides
the abstract fixed-point operations used in the local conjugation iteration.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Budget

/-! ## Closed weighted decompositions

The predicate `Budget P A c` means that the cost of decomposing A into atoms
from P is at most c, including limits at fixed finite volume. No choice of a
preferred decomposition is part of the norm estimates.
-/

section Budget
open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

inductive Budget (P : E → ℝ → Prop) : E → ℝ → Prop
  | atom {x c} (h : P x c) (hc : 0 ≤ c) : Budget P x c
  | zero : Budget P 0 0
  | add {x y a b} (h : Budget P x a) (k : Budget P y b) : Budget P (x+y) (a+b)
  | mono {x a b} (h : Budget P x a) (hab : a ≤ b) : Budget P x b
  | limit {f : ℕ → E} {c : ℕ → ℝ} {x a} (h : ∀ i, Budget P (f i) (c i))
      (hf : Tendsto f atTop (𝓝 x)) (hc : Tendsto c atTop (𝓝 a)) : Budget P x a

namespace Budget
variable {P P' : E → ℝ → Prop} {Q : F → ℝ → Prop} {R : G → ℝ → Prop}
  {x : E} {y : F} {a b c : ℝ}

theorem nonneg (h : Budget P x a) : 0 ≤ a := by
  induction h with
  | atom _ hc => exact hc
  | zero => exact le_rfl
  | add _ _ i j => exact add_nonneg i j
  | mono _ he i => exact i.trans he
  | limit _ _ hc i => exact ge_of_tendsto' hc i

theorem zero_le (hc : 0 ≤ c) : Budget P 0 c := zero.mono hc

theorem sum {ι : Type} {s : Finset ι} {f : ι → E} {d : ι → ℝ}
    (h : ∀ i ∈ s, Budget P (f i) (d i)) :
    Budget P (∑ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (P := P))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tsum {f : ℕ → E} {d : ℕ → ℝ} (h : ∀ i, Budget P (f i) (d i))
    (hf : HasSum f x) (hd : HasSum d a) : Budget P x a :=
  limit (fun _ => sum fun i _ => h i) hf.tendsto_sum_nat hd.tendsto_sum_nat

theorem of_tendsto {f : ℕ → E} (h : ∀ i, Budget P (f i) a)
    (hf : Tendsto f atTop (𝓝 x)) : Budget P x a := limit h hf tendsto_const_nhds

theorem lift (h : Budget P x a) (k : ∀ z t, P z t → 0 ≤ t → Budget P' z t) :
    Budget P' x a := by
  induction h with
  | atom h hc => exact k _ _ h hc
  | zero => exact zero
  | add _ _ i j => exact i.add j
  | mono _ he i => exact i.mono he
  | limit _ hf hc i => exact limit i hf hc

theorem map (h : Budget P x a) (T : E → F) (ht : Continuous T)
    (ha : ∀ u v, T (u+v) = T u + T v) (hc : 0 ≤ c)
    (k : ∀ z t, P z t → 0 ≤ t → Budget Q (T z) (c*t)) :
    Budget Q (T x) (c*a) := by
  induction h with
  | atom h hp => exact k _ _ h hp
  | zero =>
    have he : T 0 = 0 := by simpa using (ha 0 0).symm
    rw [he,mul_zero]
    exact zero
  | add _ _ i j => rw [ha,mul_add]; exact i.add j
  | mono _ he i => exact i.mono (mul_le_mul_of_nonneg_left he hc)
  | limit _ hf ha i => exact limit i (ht.continuousAt.tendsto.comp hf) (ha.const_mul _)

theorem bilinear (h : Budget P x a) (k : Budget Q y b) (T : E → F → G)
    (ht : Continuous (Function.uncurry T))
    (hl : ∀ u v w, T (u+v) w = T u w + T v w)
    (hr : ∀ u v w, T u (v+w) = T u v + T u w) (hc : 0 ≤ c)
    (e : ∀ z t w r, P z t → Q w r → 0 ≤ t → 0 ≤ r → Budget R (T z w) (c*t*r)) :
    Budget R (T x y) (c*a*b) := by
  rw [mul_right_comm]
  apply h.map (fun u => T u y) (ht.comp (f := fun u => (u,y)) (by fun_prop))
    (fun u v => hl _ _ _) (mul_nonneg hc k.nonneg)
  intro z t hz hp
  rw [mul_right_comm]
  exact k.map (T z) (ht.comp (f := fun v => (z,v)) (by fun_prop)) (hr z)
    (mul_nonneg hc hp) (fun w r hw hq => e z t w r hz hw hp hq)

theorem norm_le (h : Budget P x a) (hc : 0 ≤ c)
    (k : ∀ z t, P z t → 0 ≤ t → ‖z‖ ≤ c*t) : ‖x‖ ≤ c*a := by
  induction h with
  | atom h hp => exact k _ _ h hp
  | zero => simp
  | add _ _ i j => rw [mul_add]; exact (norm_add_le _ _).trans (add_le_add i j)
  | mono _ he i => exact i.trans (mul_le_mul_of_nonneg_left he hc)
  | limit _ hf ha i => exact le_of_tendsto_of_tendsto' hf.norm (ha.const_mul _) i

theorem norm (h : Budget P x a) (k : ∀ z t, P z t → ‖z‖ ≤ t) : ‖x‖ ≤ a := by
  simpa only [one_mul] using h.norm_le (c := 1) zero_le_one
    (fun z t hz _ => (k z t hz).trans (one_mul t).symm.le)

end Budget
end Budget

namespace Budget
open Filter Topology

section Operations
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {P : E → ℝ → Prop} {Q : F → ℝ → Prop} {x : E} {a b c : ℝ}

theorem linear (h : Budget P x a) (T : E → F) (ht : Continuous T)
    (ha : ∀ u v, T (u+v) = T u + T v)
    (k : ∀ z t, P z t → 0 ≤ t → Budget Q (T z) t) :
    Budget Q (T x) a := by
  simpa only [one_mul] using h.map (Q := Q) T ht ha zero_le_one fun z t hz hp =>
    (one_mul t).symm ▸ k z t hz hp

theorem scale {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E] (h : Budget P x a) (z : 𝕜)
    (k : ∀ u t, P u t → 0 ≤ t → P (z • u) (‖z‖*t)) : Budget P (z • x) (‖z‖*a) :=
  h.map _ (continuous_const.smul continuous_id) (smul_add z) (norm_nonneg z)
    fun u t hu ht => atom (k u t hu ht) (mul_nonneg (norm_nonneg _) ht)

theorem finite_sum {ι : Type} {s : Finset ι} {f : ι → E}
    (h : ∀ i ∈ s, Budget P (f i) a) : Budget P (∑ i ∈ s, f i) (s.card*a) := by
  simpa using sum (d := fun _ => a) h

theorem series [CompleteSpace E] {f : ℕ → E} {d : ℕ → ℝ}
    (h : ∀ i, Budget P (f i) (d i)) (hd : HasSum d a)
    (hn : ∀ z t, P z t → ‖z‖ ≤ t) : Budget P (∑' i, f i) a :=
  tsum h (Summable.of_norm_bounded hd.summable (fun i => (h i).norm hn)).hasSum hd

theorem geometric [CompleteSpace E] {f : ℕ → E} (h₀ : 0 ≤ b) (hb : b < 1)
    (h : ∀ i, Budget P (f i) (a * b^i))
    (hn : ∀ z t, P z t → ‖z‖ ≤ t) : Budget P (∑' i, f i) (a * (1-b)⁻¹) :=
  series h ((hasSum_geometric_of_lt_one h₀ hb).mul_left a) hn

theorem imply (h : Budget P x a) (S : E → Prop) (h₀ : S 0)
    (ha : ∀ u v, S u → S v → S (u+v))
    (hl : ∀ (f : ℕ → E) u, (∀ i, S (f i)) → Tendsto f atTop (𝓝 u) → S u)
    (k : ∀ z t, P z t → S z) : S x := by
  induction h with
  | atom h _ => exact k _ _ h
  | zero => exact h₀
  | add _ _ i j => exact ha _ _ i j
  | mono _ _ i => exact i
  | limit _ hf _ i => exact hl _ _ i hf

end Operations

section Algebra
variable {E : Type} [NormedRing E] {P : E → ℝ → Prop} {x y : E} {a b : ℝ}

theorem product (h : Budget P x a) (k : Budget P y b)
    (e : ∀ z t w r, P z t → P w r → 0 ≤ t → 0 ≤ r → Budget P (z*w) (t*r)) :
    Budget P (x*y) (a*b) := by
  simpa only [one_mul] using h.bilinear (R := P) k (· * ·) continuous_mul add_mul mul_add
    zero_le_one (fun z t w r hz hw ht hr => by rw [one_mul]; exact e z t w r hz hw ht hr)

end Algebra
end Budget

end Budget

section Geometry

/-! ## Metric balls and finite supports on the cell torus -/

section CellGeometry
variable {L : ℕ} [NeZero L]

def cd (i j : Cell L) := separation (i,false) (j,false)

omit [NeZero L] in
theorem cd_site (i j : Site L) : cd i.1 j.1 = separation i j := rfl

omit [NeZero L] in
@[simp] theorem cd_self (i : Cell L) : cd i i = 0 := separation_self _

omit [NeZero L] in
theorem cd_symm (i j : Cell L) : cd i j = cd j i := separation_symm _ _

theorem cd_tri (i j k : Cell L) : cd i k ≤ cd i j + cd j k :=
  separation_triangle (i,false) (j,false) (k,false)

omit [NeZero L] in
@[simp] theorem cd_shift (i j k : Cell L) : cd (i+j) (i+k) = cd j k := by
  simp [cd,separation,ringDist]

omit [NeZero L] in
@[simp] theorem cd_offset (i j : Cell L) : cd i (i+j) = cd 0 j := by
  simpa using (cd_shift i 0 j)

omit [NeZero L] in
@[simp] theorem cd_diff (i j : Cell L) : cd 0 (j-i) = cd i j := by
  simpa [add_sub_cancel] using (cd_offset i (j-i)).symm

theorem cd_add (i j : Cell L) : cd 0 (i+j) ≤ cd 0 i + cd 0 j := by
  simpa using cd_tri 0 i (i+j)

omit [NeZero L] in
@[simp] theorem cd_neg (i : Cell L) : cd 0 (-i) = cd 0 i := by
  simpa using (cd_diff i 0).trans (cd_symm i 0)

def box (L : ℕ) [NeZero L] (n : ℕ) :=
  Finset.univ.filter (fun i : Cell L => cd 0 i ≤ n)

@[simp] theorem mem_box {n : ℕ} {i : Cell L} : i ∈ box L n ↔ cd 0 i ≤ n := by
  simp [box]

@[simp] theorem box_zero (n : ℕ) : 0 ∈ box L n := by simp

def offsets (L n : ℕ) : Finset (ZMod L) :=
  (Finset.Icc (-(n : ℤ)) (n:ℤ)).image fun k : ℤ => (k : ZMod L)

theorem in_offsets {n : ℕ} {i : ZMod L} (hi : ringDist 0 i ≤ n) : i ∈ offsets L n := by
  rw [ringDist, sub_zero] at hi
  rw [offsets,Finset.mem_image]
  rcases le_total (0-i).val i.val with h | h
  · refine ⟨-((0-i).val : ℤ),Finset.mem_Icc.mpr (by omega),?_⟩
    simp
  refine ⟨i.val,Finset.mem_Icc.mpr (by omega),by simp⟩

omit [NeZero L] in
theorem offsets_size (L n : ℕ) : (offsets L n).card ≤ 2*n+1 := by
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem box_size (L : ℕ) [NeZero L] (n : ℕ) : (box L n).card ≤ (2*n+1)^2 := by
  have he : box L n ⊆ offsets L n ×ˢ offsets L n := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (mem_box.mp hi)
    exact Finset.mem_product.mpr ⟨in_offsets h₁,in_offsets h₂⟩
  refine (Finset.card_le_card he).trans ?_
  rw [Finset.card_product,pow_two]
  exact Nat.mul_le_mul (offsets_size _ _) (offsets_size _ _)

def moveBy (r : Cell L) (S : Finset (Cell L)) := S.image (r + ·)

omit [NeZero L] in
theorem mem_move {r i : Cell L} {S : Finset (Cell L)} :
    i ∈ moveBy r S ↔ i-r ∈ S := by
  rw [moveBy,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa
  exact fun h => ⟨i-r,h,by simp⟩

omit [NeZero L] in
@[simp] theorem move_size (r : Cell L) (S : Finset (Cell L)) : (moveBy r S).card = S.card :=
  Finset.card_image_of_injective _ (add_right_injective _)

omit [NeZero L] in
theorem move_move (r s : Cell L) (S : Finset (Cell L)) :
    moveBy r (moveBy s S) = moveBy (r+s) S := by
  ext; simp [mem_move,sub_sub]

omit [NeZero L] in
@[simp] theorem move_zero (S : Finset (Cell L)) : moveBy 0 S = S := by
  ext; simp [mem_move]

omit [NeZero L] in
theorem move_union (r : Cell L) (S T : Finset (Cell L)) :
    moveBy r (S ∪ T) = moveBy r S ∪ moveBy r T := by
  simp [moveBy]

def hood (r : Cell L) (n : ℕ) := moveBy r (box L n)

@[simp] theorem mem_hood {i j : Cell L} {n : ℕ} : j ∈ hood i n ↔ cd i j ≤ n := by
  rw [hood,mem_move,mem_box,cd_diff]

theorem hood_size (i : Cell L) (n : ℕ) : (hood i n).card ≤ (2*n+1)^2 := by
  rw [hood,move_size]
  exact box_size _ _

end CellGeometry

/-! ## Sizes that add under concatenation -/

section Shape
variable {L : ℕ} [NeZero L] {S T : Finset (Cell L)} {i j : Cell L} {n m : ℕ}

structure Shape (S : Finset (Cell L)) (n : ℕ) : Prop where
  card : S.card ≤ n+1
  diam : ∀ i ∈ S, ∀ j ∈ S, cd i j ≤ n

omit [NeZero L] in
theorem Shape.move (h : Shape S n) (r : Cell L) : Shape (moveBy r S) n := by
  refine ⟨by rw [move_size]; exact h.card,?_⟩
  intro i hi j hj
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hj
  rw [cd_shift]
  exact h.diam _ hi' _ hj'

theorem Shape.glue (hs : Shape S n) (ht : Shape T m) (hi : i ∈ S) (hj : i ∈ T) :
    Shape (S ∪ T) (n+m) := by
  constructor
  · have hp : 0 < (S ∩ T).card := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hj⟩⟩
    have := Finset.card_union_add_card_inter S T
    have := hs.card
    have := ht.card
    omega
  intro r hr s hs'
  rcases Finset.mem_union.mp hr with hr|hr <;> rcases Finset.mem_union.mp hs' with hs'|hs'
  · exact (hs.diam _ hr _ hs').trans (Nat.le_add_right _ _)
  · exact (cd_tri r i s).trans (Nat.add_le_add (hs.diam _ hr _ hi) (ht.diam _ hj _ hs'))
  · rw [cd_symm]
    exact (cd_tri s i r).trans (Nat.add_le_add (hs.diam _ hs' _ hi) (ht.diam _ hj _ hr))
  exact (ht.diam _ hr _ hs').trans (Nat.le_add_left _ _)

omit [NeZero L] in
theorem shape_singleton (i : Cell L) : Shape {i} 0 := by
  constructor <;> simp

theorem shape_box (L : ℕ) [NeZero L] (n : ℕ) : Shape (box L n) ((2*n+1)^2) where
  card := (box_size _ _).trans (Nat.le_succ _)
  diam i hi j hj := by
    have hc := cd_tri i 0 j
    rw [cd_symm i 0] at hc
    nlinarith [mem_box.mp hi,mem_box.mp hj]

end Shape

/-- The algebra generated by the spins in S, expressed via the commutant. -/
def On {L : ℕ} [NeZero L] (S : Finset (Cell L)) (A : Obs L) :=
  ∀ i : Site L, i.1 ∉ S → ∀ a, Commute A (σ i a)

namespace On
section Algebra
variable {L : ℕ} [NeZero L] {S T : Finset (Cell L)} {A B : Obs L} {i : Site L} {n : ℕ}

theorem zero (S : Finset (Cell L)) : On S 0 := fun _ _ _ => Commute.zero_left _

theorem one (S : Finset (Cell L)) : On S 1 := fun _ _ _ => Commute.one_left _

theorem mono (h : On S A) (hs : S ⊆ T) : On T A :=
  fun j hj => h j fun ht => hj (hs ht)

theorem mul (h : On S A) (k : On S B) : On S (A*B) :=
  fun j hj a => (h j hj a).mul_left (k j hj a)

theorem times (h : On S A) (k : On T B) : On (S ∪ T) (A*B) :=
  (h.mono Finset.subset_union_left).mul (k.mono Finset.subset_union_right)

theorem add (h : On S A) (k : On S B) : On S (A+B) :=
  fun j hj a => (h j hj a).add_left (k j hj a)

theorem smul {R : Type} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] (h : On S A) (z : R) : On S (z • A) :=
  fun j hj a => (h j hj a).smul_left z

theorem adjoint (h : On S A) : On S (star A) := by
  intro i hi a
  apply Commute.star_left
  rw [show star (σ i a) = σ i a from σ_hermitian _ _]
  exact h i hi a

theorem neg (h : On S A) : On S (-A) := fun j hj a => (h j hj a).neg_left

theorem sub (h : On S A) (k : On S B) : On S (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {α : Type} {s : Finset α} {f : α → Obs L} (h : ∀ j ∈ s, On S (f j)) :
    On S (∑ i ∈ s, f i) := fun j hj a => Commute.sum_left _ _ _ fun k hk => h k hk j hj a

theorem spin {i : Site L} (h : i.1 ∈ S) (a : Axis) : On S (σ i a) :=
  fun j hj b => σ_commute (by rintro rfl; contradiction) a b

theorem loc (h : On S A) (h₀ : i.1 ∈ S) (hs : Shape S n) : Local i n A :=
  fun j hj => h j fun hk => Nat.not_lt_of_le (hs.diam _ h₀ _ hk) hj

theorem local_iff : On (hood i.1 n) A ↔ Local i n A := by
  simp only [On,Local,mem_hood,not_le,cd_site]

end Algebra
end On

end Geometry

section LocalAlgebra

/-! ## An operator commuting with all local X and Z matrices is scalar -/

section Irreducible
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Op (Spin ι)}

theorem σ_mul_entry (A : Op (Spin ι)) (i : ι) (a : Axis) (s t : Spin ι) :
    (σ i a * A) s t = phase a (turn i a s i) * A (turn i a s) t := by
  have he (u : Spin ι) : s = turn i a u ↔ u = turn i a s :=
    ⟨fun h => by rw [h,turn_turn],fun h => by rw [h,turn_turn]⟩
  simp [Matrix.mul_apply,σ_apply,he,ite_mul]

theorem diag_spin (h : ∀ i, Commute A (σ i 2)) {s t : Spin ι} (hne : s ≠ t) : A s t = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he := congrArg (fun B : Op (Spin ι) => B s t) (h i).eq
  simp only [mul_σ_apply,σ_mul_entry,show ∀ u : Spin ι, turn i 2 u = u by simp [turn],
    phase,Matrix.cons_val_two] at he
  cases h₁ : s i <;> cases h₂ : t i <;> simp [h₁,h₂] at hi he
  · linear_combination -he / 2
  linear_combination he / 2

theorem diag_move (h : ∀ i, Commute A (σ i 0)) (i : ι) (t : Spin ι) :
    A (turn i 0 t) (turn i 0 t) = A t t := by
  have he := congrArg (fun B : Op (Spin ι) => B (turn i 0 t) t) (h i).eq
  simpa [mul_σ_apply,σ_mul_entry,phase] using he

theorem diag_constant (h : ∀ i, Commute A (σ i 0)) (s t : Spin ι) : A s s = A t t := by
  suffices ∀ S : Finset ι, ∀ u : Spin ι, (∀ i ∉ S, u i = t i) → A u u = A t t from
    this Finset.univ s (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u hu
    rw [show u = t by funext i; exact hu i (by simp)]
  | @insert i S hi ih =>
    intro u hu
    by_cases he : u i = t i
    · refine ih u fun j hj => ?_
      by_cases hj' : j = i
      · rwa [hj']
      exact hu j (by simp [hj,hj'])
    rw [← diag_move h i]
    apply ih
    intro j hj
    by_cases hj' : j = i
    · subst j
      cases h₁ : u i <;> cases h₂ : t i <;> simp [h₁,h₂] at he ⊢
    rw [turn_other hj']
    exact hu j (by simp [hj,hj'])

theorem spin_scalar (hx : ∀ i, Commute A (σ i 0)) (hz : ∀ i, Commute A (σ i 2)) :
    ∃ z : ℂ, A = z • (1 : Op (Spin ι)) ∧ ‖z‖ = ‖A‖ := by
  let z := A (fun _ => false) (fun _ => false)
  have h : A = z • (1 : Op (Spin ι)) := by
    ext i j : 1
    by_cases he : i = j
    · subst j
      rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      exact diag_constant hx _ _
    simp [he,diag_spin hz he]
  exact ⟨z,h,by conv_rhs => rw [h,norm_smul,norm_one,mul_one]⟩

end Irreducible

/-! ## Stripping one Pauli generator at a time -/

namespace Pauli
section Split
variable {d : Type} [Fintype d] [DecidableEq d] {R V A B : Op d}

def same (R A : Op d) := (1/2 : ℝ) • (A + R*A*R)

def diff (R A : Op d) := (1/2 : ℝ) • (A - R*A*R)

theorem split (h : Reflection V) (R A : Op d) : A = same R A + V * (V * diff R A) := by
  rw [← mul_assoc,h.sq,one_mul,same,diff,← smul_add,add_add_sub_cancel,
    ← two_smul ℝ,smul_smul]
  norm_num

theorem same_comm (hr : Reflection R) (A : Op d) : Commute (same R A) R := by
  apply Commute.smul_left
  rw [Commute,SemiconjBy,add_mul,mul_add,mul_assoc (R*A),hr.sq,mul_one,
    ← mul_assoc R,← mul_assoc R,hr.sq,one_mul,add_comm]

theorem diff_anti (hr : Reflection R) (A : Op d) : Cross (diff R A) R 1 := by
  apply cross_one.mpr
  rw [diff,Matrix.smul_mul,Matrix.mul_smul,← smul_neg,sub_mul,mul_sub,mul_assoc (R*A),
    hr.sq,mul_one,← mul_assoc R,← mul_assoc R,hr.sq,one_mul,neg_sub]

omit [DecidableEq d] in
theorem preserve {k : Bit} (h : Commute A B) (hr : Cross R B k) : Commute (R*A*R) B := by
  simpa using (hr.mul_left_comm h).mul_left hr

theorem split_norm (hr : Reflection R) (hv : Reflection V) (A : Op d) :
    ‖same R A‖ ≤ ‖A‖ ∧ ‖V * diff R A‖ ≤ ‖A‖ := by
  have he : ‖R*A*R‖ = ‖A‖ := by
    simpa only [dress,show star R = R from hr.herm] using norm_dress hr.unit A
  rw [CStarRing.norm_coe_unitary_mul (⟨V,hv.unit⟩ : unitary (Op d)) (diff R A),
    same,diff,norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor
  · linarith [norm_add_le A (R*A*R)]
  linarith [norm_sub_le A (R*A*R)]

end Split
end Pauli

namespace Pauli
section Generate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def test (g : ι × Bool) := σ g.1 (if g.2 then 2 else 0)
def dual (g : ι × Bool) := σ g.1 (if g.2 then 0 else 2)

theorem test_ref (g : ι × Bool) : Reflection (test g) := σ_reflection _ _
theorem dual_ref (g : ι × Bool) : Reflection (dual g) := σ_reflection _ _

theorem dual_cross (g : ι × Bool) : Cross (dual g) (test g) 1 := by
  apply cross_one.mpr
  apply σ_anticommute
  cases g.2 <;> decide

theorem dual_comm {g j : ι × Bool} (h : j ≠ g) : Commute (dual g) (test j) := by
  obtain ⟨i,b⟩ := g
  obtain ⟨k,c⟩ := j
  by_cases he : i = k
  · subst k
    cases b <;> cases c <;> first | contradiction | exact Commute.refl _
  exact σ_commute he _ _

def Restricted (S : Finset (ι × Bool)) (A : Op (Spin ι)) :=
  ∀ j ∉ S, Commute A (test j)

theorem reduce {S : Finset (ι × Bool)} {A : Op (Spin ι)} {g : ι × Bool}
    (h : Restricted (insert g S) A) :
    Restricted S (same (test g) A) ∧ Restricted S (dual g * diff (test g) A) := by
  unfold Restricted
  rw [← forall_and]
  intro j
  rw [← forall_and]
  intro hj
  by_cases he : j = g
  · subst j
    refine ⟨same_comm (test_ref _) _, ?_⟩
    simpa using (dual_cross g).mul_left (diff_anti (test_ref g) A)
  have ha := h j (by simp [hj,he])
  have hc : Commute (test g * A * test g) (test j) :=
    preserve ha (σ_cross _ _ _ _)
  exact ⟨(ha.add_left hc).smul_left _,(dual_comm he).mul_left ((ha.sub_left hc).smul_left _)⟩

theorem generate (P : Op (Spin ι) → ℝ → Prop) (M : ℝ) (hm : 1 ≤ M)
    (h₀ : ∀ z : ℂ, P (z • 1) ‖z‖)
    (ha : ∀ A B u v, P A u → P B v → P (A+B) (u+v))
    (hw : ∀ A u v, u ≤ v → P A u → P A v)
    (S : Finset (ι × Bool)) (hs : ∀ g ∈ S, ∀ A c, P A c → P (dual g * A) (M*c))
    (A : Op (Spin ι)) (h : Restricted S A) : P A ((2*M)^S.card * ‖A‖) := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨z,rfl,hz⟩ := spin_scalar (A := A)
      (fun i => h (i,false) (by simp)) (fun i => h (i,true) (by simp))
    simpa only [Finset.card_empty,pow_zero,one_mul,← hz] using h₀ z
  | @insert g S hg ih =>
    obtain ⟨he,ho⟩ := reduce h
    have ht := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have hp := ha _ _ _ _ (ht _ he) (hs g (Finset.mem_insert_self ..) _ _ (ht _ ho))
    rw [← split (dual_ref _) _ _] at hp
    apply hw _ _ _ _ hp
    obtain ⟨h₁,h₂⟩ := split_norm (test_ref g) (dual_ref g) A
    rw [Finset.card_insert_of_notMem hg,pow_succ]
    have hM : 0 ≤ M := by linarith
    calc
      _ ≤ (2*M)^S.card * ‖A‖ + M * ((2*M)^S.card * ‖A‖) := by gcongr
      _ = (1+M) * ((2*M)^S.card * ‖A‖) := by ring
      _ ≤ 2*M * ((2*M)^S.card * ‖A‖) := by gcongr; linarith
      _ = _ := by ring

end Generate
end Pauli

section LocalAlgebra
variable {L : ℕ} [NeZero L] {S T : Finset (Cell L)} {A B : Obs L}

theorem On.generate (ho : On S A) (P : Obs L → ℝ → Prop) (M : ℝ) (hm : 1 ≤ M)
    (h₀ : ∀ z : ℂ, P (z • 1) ‖z‖)
    (ha : ∀ A B u v, P A u → P B v → P (A+B) (u+v))
    (hw : ∀ A u v, u ≤ v → P A u → P A v)
    (hs : ∀ i : Site L, i.1 ∈ S → ∀ a A c, P A c → P (σ i a * A) (M*c)) :
    P A ((2*M)^(S.card * 4) * ‖A‖) := by
  let X := (S ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool)
  have hx : X.card = S.card * 4 := by simp [X,mul_assoc]
  rw [← hx]
  apply Pauli.generate P M hm h₀ ha hw X
  · exact fun g hg => hs g.1 (Finset.mem_product.mp (Finset.mem_product.mp hg).1).1 _
  intro g hg
  exact ho g.1 (by simpa [X] using hg) _

theorem On.comm (h : On S A) (h' : On T B) (hd : Disjoint S T) : Commute A B := by
  apply h.generate (fun Z _ => Commute Z B) 1 le_rfl
  · exact fun z => (Commute.one_left _).smul_left z
  · exact fun _ _ _ _ h k => h.add_left k
  · exact fun _ _ _ _ h => h
  exact fun i hi a _ _ k => (h' i (Finset.disjoint_left.mp hd hi) a).symm.mul_left k

end LocalAlgebra

end LocalAlgebra

section Contacts

/-! ## Supports for products of local interactions -/

namespace Flow
section Supports
variable {L D m n : ℕ} [NeZero L] {S T : Finset (Cell L)} {r i j : Cell L}

def Near (D : ℕ) (S T : Finset (Cell L)) :=
  ∃ i ∈ S, ∃ j ∈ T, cd i j ≤ D

structure Size (D : ℕ) (S : Finset (Cell L)) (n : ℕ) : Prop where
  ne : S.Nonempty
  card : S.card ≤ n
  diam : ∀ i ∈ S, ∀ j ∈ S, cd i j + D ≤ D*n

omit [NeZero L] in
theorem Size.pos (h : Size D S n) : 0 < n := h.ne.card_pos.trans_le h.card

omit [NeZero L] in
theorem Size.one (D : ℕ) (r : Cell L) : Size D {r} 1 := by
  constructor <;> simp

omit [NeZero L] in
theorem Size.of_shape (hD : 1 ≤ D) (h : Shape S n) (hne : S.Nonempty) :
    Size D S (n+1) := by
  refine ⟨hne,h.card,fun i hi j hj => ?_⟩
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right ((h.diam _ hi _ hj).trans (Nat.le_mul_of_pos_left _ hD)) _

omit [NeZero L] in
@[simp] theorem moved (r : Cell L) : r+i ∈ moveBy r S ↔ i ∈ S := by simp [mem_move]

omit [NeZero L] in
theorem Size.move (h : Size D S n) (r : Cell L) : Size D (moveBy r S) n := by
  refine ⟨h.ne.image _,by rw [move_size]; exact h.card,?_⟩
  intro i hi j hj
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hj
  rw [cd_shift]
  exact h.diam _ hi' _ hj'

omit [NeZero L] in
theorem Near.symm (h : Near D S T) : Near D T S := by
  obtain ⟨i,hi,j,hj,h⟩ := h
  exact ⟨j,hj,i,hi,by rwa [cd_symm]⟩

omit [NeZero L] in
@[simp] theorem near_move : Near D (moveBy r S) (moveBy r T) ↔ Near D S T := by
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,hi',j,hj',by rwa [cd_shift] at h⟩
  rintro ⟨i,hi,j,hj,h⟩
  exact ⟨_,(moved r).mpr hi,_,(moved r).mpr hj,by rwa [cd_shift]⟩

theorem Size.glue (h : Size D S n) (k : Size D T m) (a : Near D S T) :
    Size D (S ∪ T) (n+m) := by
  obtain ⟨i,hi,j,hj,hc⟩ := a
  have edge (u v) (hu : u ∈ S) (hv : v ∈ T) : cd u v+D ≤ D*(n+m) := by
    rw [Nat.mul_add]
    have := cd_tri u i v
    have := cd_tri i j v
    have := h.diam _ hu _ hi
    have := k.diam _ hj _ hv
    omega
  refine ⟨h.ne.mono Finset.subset_union_left, (Finset.card_union_le _ _).trans
    (Nat.add_le_add h.card k.card),?_⟩
  intro u hu v hv
  rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
  · exact (h.diam _ hu _ hv).trans (Nat.mul_le_mul_left D (by omega))
  · exact edge u v hu hv
  · rw [cd_symm]; exact edge v u hv hu
  exact (k.diam _ hu _ hv).trans (Nat.mul_le_mul_left D (by omega))

def halo (D : ℕ) (S : Finset (Cell L)) := S.biUnion fun i => hood i D

@[simp] theorem mem_halo : i ∈ halo D S ↔ ∃ j ∈ S, cd j i ≤ D := by simp [halo]

theorem halo_move (D : ℕ) (r : Cell L) (S : Finset (Cell L)) :
    halo D (moveBy r S) = moveBy r (halo D S) := by
  ext i
  obtain ⟨i,rfl⟩ : ∃ j, i = r+j := ⟨i-r,by simp⟩
  rw [moved,mem_halo,mem_halo]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hj
    exact ⟨j,hj',by rwa [cd_shift] at h⟩
  rintro ⟨j,hj,h⟩
  exact ⟨_,(moved r).mpr hj,by rwa [cd_shift]⟩

theorem halo_card (D : ℕ) (S : Finset (Cell L)) :
    (halo D S).card ≤ S.card * (2*D+1)^2 :=
  Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => hood_size _ _

theorem Size.ball (h : Size D S n) {R : ℕ} (hi : i ∈ S) :
    halo R S ⊆ hood i (D*n+R) := by
  intro j hj
  obtain ⟨u,hu,he⟩ := mem_halo.mp hj
  exact mem_hood.mpr ((cd_tri _ _ _).trans
    (Nat.add_le_add (by have := h.diam _ hi _ hu; omega) he))

theorem Size.zone (h : Size D S n) :
    (halo (2*D*n) S).card ≤ (6*D+1)^2 * n^2 := by
  obtain ⟨i,hi⟩ := h.ne
  apply (Finset.card_le_card (h.ball hi)).trans
  apply (hood_size _ _).trans
  rw [← mul_pow]
  have := h.pos
  gcongr
  nlinarith

end Supports
end Flow

namespace Flow
section Contact
variable {L D m n : ℕ} [NeZero L] {S T : Finset (Cell L)} {r i j : Cell L}

def touches (S T : Finset (Cell L)) := S.biUnion fun i => T.image fun j => i-j

omit [NeZero L] in
@[simp] theorem mem_touches : r ∈ touches S T ↔ ∃ i ∈ S, i ∈ moveBy r T := by
  simp only [touches,Finset.mem_biUnion,Finset.mem_image,moveBy,sub_eq_iff_eq_add]
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact ⟨u,hu,v,hv,h.symm⟩
  rintro ⟨u,hu,v,hv,h⟩
  exact ⟨u,hu,v,hv,h.symm⟩

omit [NeZero L] in
theorem touches_card (S T : Finset (Cell L)) : (touches S T).card ≤ S.card*T.card :=
  Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_image_le

def contacts (D : ℕ) (S T : Finset (Cell L)) := touches (halo D S) T

@[simp] theorem mem_contacts :
    r ∈ contacts D S T ↔ Near D S (moveBy r T) := by
  rw [contacts,mem_touches]
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨u,hu,he⟩ := mem_halo.mp hv
    exact ⟨u,hu,v,h,he⟩
  rintro ⟨u,hu,v,hv,h⟩
  exact ⟨v,mem_halo.mpr ⟨u,hu,h⟩,hv⟩

def crossCount (D : ℕ) : ℝ := ((2*D+1:ℕ) : ℝ)^2

theorem crossCount_pos (D : ℕ) : 0 < crossCount D := by unfold crossCount; positivity

theorem contact_count (h : Size D S n) (k : Size D T m) :
    ((contacts D S T).card : ℝ) ≤ crossCount D*n*m := by
  have hc : (contacts D S T).card ≤ (2*D+1)^2*n*m := by
    apply (touches_card (halo D S) T).trans
    exact Nat.mul_le_mul ((halo_card _ _).trans (by rw [Nat.mul_comm]; gcongr; exact h.card))
      k.card
  unfold crossCount
  exact_mod_cast hc

end Contact
end Flow

end Contacts

section Estimates

/-! ## Closed budgets and elimination of auxiliary unknowns -/

namespace Estimates
open Filter Topology
section Cones
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {P R : E → ℝ → Prop} {Q : F → ℝ → Prop} {x : E} {a b c t : ℝ}

structure Cone (P : E → ℝ → Prop) : Prop where
  zero : P 0 0
  add : ∀ {x y a b}, P x a → P y b → P (x+y) (a+b)
  mono : ∀ {x a b}, P x a → a ≤ b → P x b
  limit : ∀ {f : ℕ → E} {c : ℕ → ℝ} {x a}, (∀ i, P (f i) (c i)) →
    Tendsto f atTop (𝓝 x) → Tendsto c atTop (𝓝 a) → P x a

def ControlledCost (P : E → ℝ → Prop) := ∃ M : ℝ, 0 ≤ M ∧ ∀ x a, P x a → ‖x‖ ≤ M*a

theorem budgetCone (P : E → ℝ → Prop) : Cone (Budget P) :=
  ⟨.zero, .add, .mono, .limit⟩

theorem ControlledCost.budget (h : ControlledCost P) : ControlledCost (Budget P) := by
  obtain ⟨M,hm,h⟩ := h
  exact ⟨M,hm,fun _ _ hx => hx.norm_le hm (fun _ _ hx _ => h _ _ hx)⟩

theorem Cone.of_atoms (h : Cone P) (hx : Budget R x a)
    (k : ∀ x a, R x a → 0 ≤ a → P x a) : P x a := by
  induction hx with
  | atom hr ha => exact k _ _ hr ha
  | zero => exact h.zero
  | add _ _ i j => exact h.add i j
  | mono _ hab i => exact h.mono i hab
  | limit _ hf hc i => exact h.limit i hf hc

theorem Cone.map {T : F → E} (h : Cone P) (ht : Continuous T)
    (ha : ∀ x y, T (x+y) = T x + T y) (hc : 0 ≤ c) :
    Cone (fun y b => P (T y) (c*b)) where
  zero := by
    have he : T 0 = 0 := by simpa using (ha 0 0).symm
    rw [he,mul_zero]
    exact h.zero
  add := fun hx hy => by rw [ha,mul_add]; exact h.add hx hy
  mono := fun hx hb => h.mono hx (mul_le_mul_of_nonneg_left hb hc)
  limit := fun i hf hb => h.limit i (ht.continuousAt.tendsto.comp hf) (hb.const_mul _)

theorem ControlledCost.subseq [ProperSpace E] (h : ControlledCost P)
    {f : ℕ → E} {p : ℕ → ℝ} (h₁ : ∀ n, P (f n) (p n)) (hp : Tendsto p atTop (𝓝 t)) :
    ∃ (y : E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 y) := by
  obtain ⟨M,hm,h⟩ := h
  obtain ⟨B,hB⟩ := hp.bddAbove_range
  have h₂ (n) : f n ∈ Metric.closedBall (0 : E) (M*B) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (h _ _ (h₁ n)).trans (mul_le_mul_of_nonneg_left (hB ⟨n,rfl⟩) hm)
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq h₂
  exact ⟨y,hy⟩

/-- Lifts `X` to a bounded witness `Y` while retaining the residual `X - T Y`;
at fixed volume, compactness permits arbitrary limits of admissible atoms. -/
def Lift (Q : F → ℝ → Prop) (P : E → ℝ → Prop) (T : F → E) (a b : ℝ) (x : E) (t : ℝ) :=
  ∃ y, Q y (a*t) ∧ P (x - T y) (b*t)

theorem liftCone [ProperSpace F] {T : F → E}
    (hq : Cone Q) (hbq : ControlledCost Q) (hp : Cone P)
    (ht : Continuous T) (had : ∀ x y, T (x+y) = T x + T y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Cone (Lift Q P T a b) where
  zero := by
    have he : T 0 = 0 := by simpa using (had 0 0).symm
    exact ⟨0,by rw [mul_zero]; exact hq.zero,by rw [he,sub_zero,mul_zero]; exact hp.zero⟩
  add := by
    rintro x y u v ⟨z,hz,h⟩ ⟨w,hw,k⟩
    refine ⟨z+w,by rw [mul_add]; exact hq.add hz hw,?_⟩
    rw [had,mul_add,add_sub_add_comm]
    exact hp.add h k
  mono := by
    rintro x u v ⟨z,hz,h⟩ he
    exact ⟨z,hq.mono hz (mul_le_mul_of_nonneg_left he ha),
      hp.mono h (mul_le_mul_of_nonneg_left he hb)⟩
  limit := by
    intro f p x t h hf ht'
    choose g hg hpg using h
    obtain ⟨y,φ,hφ,hy⟩ := hbq.subseq hg (ht'.const_mul a)
    have hn := hφ.tendsto_atTop
    exact ⟨y,hq.limit (fun n => hg (φ n)) hy ((ht'.const_mul a).comp hn),
      hp.limit (fun n => hpg (φ n))
        ((hf.comp hn).sub (ht.continuousAt.tendsto.comp hy)) ((ht'.const_mul b).comp hn)⟩

end Cones
end Estimates

namespace Estimates
open Filter Topology
section Iteration
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {P R : E → ℝ → Prop} {Q : F → ℝ → Prop} {x : E} {t a b : ℝ}

theorem Cone.contract (hr : Cone R) (hp : ControlledCost P) (hx : P x t) (ht : 0 ≤ t)
    (step : ∀ z s, P z s → ∃ w, P w (s/2) ∧ R (z-w) s) : R x (2*t) := by
  have hi (n : ℕ) : ∃ y, P y (t*(1/2)^n) ∧ R (x-y) (2*t*(1-(1/2)^n)) := by
    induction n with
    | zero => exact ⟨x,by simpa,by simpa using hr.zero⟩
    | succ n ih =>
      obtain ⟨y,h,k⟩ := ih
      obtain ⟨w,hw,hw'⟩ := step _ _ h
      refine ⟨w,?_,?_⟩
      · convert hw using 1
        ring
      rw [show x-w = x-y+(y-w) by abel,
        show (2*t*(1-(1/2:ℝ)^(n+1))) = 2*t*(1-(1/2)^n)+t*(1/2)^n by ring]
      exact hr.add k hw'
  choose f hf hq using hi
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨M,_,hm⟩ := hp
  have h₀ : Tendsto f atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hm _ _ (hf n)) ?_)
    simpa using (he.const_mul t).const_mul M
  have hp' : Tendsto (fun n => x-f n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub h₀
  refine hr.limit (fun n => hr.mono (hq n) ?_) hp' tendsto_const_nhds
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- An exact inverse modulo R from an estimate on one generation of P.
Neither the atom decomposition nor the choice of inverse must be unique. -/
theorem solve [ProperSpace E] [ProperSpace F] {T : F → E} (hr : Cone R) (hq : Cone Q)
    (hQ : ControlledCost Q) (hP : ControlledCost (Budget P))
    (hc : Continuous T) (had : ∀ y z, T (y+z) = T y + T z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : Budget P x t)
    (step : ∀ z s, P z s → 0 ≤ s → ∃ u w, Q u (a*s) ∧ Budget P w (s/2) ∧
      R (z - T u - w) (b*s)) :
    ∃ u, Q u (a*(2*t)) ∧ R (x - T u) (b*(2*t)) := by
  let D := Lift (Budget P) R id (1/2) b
  have hd : Cone D := by
    exact liftCone (budgetCone _) hP hr continuous_id (fun _ _ => rfl) (by norm_num) hb
  have h := liftCone hq hQ hr hc had ha hb
  refine h.contract hP hx hx.nonneg ?_
  intro z s hz
  have h' := liftCone hq hQ hd hc had ha zero_le_one
  obtain ⟨u,hu,w,hw,he⟩ := h'.of_atoms hz (fun v c hv ho => by
    obtain ⟨u,w,hu,hw,he⟩ := step v c hv ho
    refine ⟨u,hu,?_⟩
    rw [one_mul]
    exact ⟨w,by rwa [one_div,inv_mul_eq_div],he⟩)
  rw [one_mul] at hw he
  exact ⟨w,by simpa [div_eq_mul_inv,mul_comm] using hw,u,hu,by rw [sub_right_comm]; exact he⟩

end Iteration
end Estimates

end Estimates

end Kitaev
