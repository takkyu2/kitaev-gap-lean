module

public import Kitaev.SpinLift
public import Kitaev.Supports

/-!
# Convergence of the local conjugations

This module sums iterated commutator series with a controlled loss in the spatial decay
exponent, constructs the iterative conjugation scheme and its finite-volume limit, and
instantiates the weighted norm bounds for translated interactions and local observables.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Commutators

/-! ## Iterated commutators and unitary evolution -/

namespace Evolution
open NormedSpace

section Ad
variable {d : Type} [Fintype d] [DecidableEq d]

def ad (X : Op d) : Op d →L[ℂ] Op d :=
  ContinuousLinearMap.mul ℂ _ X - (ContinuousLinearMap.mul ℂ _).flip X

theorem ad_eq (X A : Op d) : ad X A = ⁅X,A⁆ := rfl

theorem ad_succ (X A : Op d) (n : ℕ) :
    (ad X ^ (n+1)) A = ⁅X,(ad X ^ n) A⁆ := by
  rw [pow_succ',mul_apply_eq_comp,ad_eq]

theorem ad_leibniz (X A B : Op d) :
    ad X (A*B) = ad X A * B + A * ad X B := by
  simp only [ad_eq,Ring.lie_def]
  noncomm_ring

theorem ad_exp (X A : Op d) :
    exp (ad X) A = exp X * A * exp (-X) := by
  let T : (Op d →L[ℂ] Op d) →L[ℂ] Op d := ContinuousLinearMap.apply ℂ (Op d) A
  have he := Paths.exp_intertwine T (ad X) X (fun _ => rfl) 1
  rw [mul_one] at he
  change exp (-X) * exp (ad X) A * exp X = A at he
  have h₁ : exp X * exp (-X) = 1 := by
    rw [← Matrix.exp_add_of_commute X _ (Commute.refl X).neg_right,add_neg_cancel,exp_zero]
  calc
    _ = exp X * (exp (-X) * exp (ad X) A * exp X) * exp (-X) := by
      rw [← mul_assoc,← mul_assoc,h₁,one_mul,mul_assoc,h₁,mul_one]
    _ = _ := by rw [he]

def term (X A : Op d) (n : ℕ) : Op d := (n.factorial:ℝ)⁻¹ • (ad X ^ n) A

theorem term_sum (X A : Op d) : HasSum (term X A) (exp X * A * exp (-X)) := by
  let T : (Op d →L[ℂ] Op d) →L[ℂ] Op d := ContinuousLinearMap.apply ℂ (Op d) A
  rw [← ad_exp]
  exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (ad X)).map T.toAddMonoidHom T.continuous)

theorem term_dress {X : Op d} (h : star X = -X) (A : Op d) :
    HasSum (term X A) (dress (exp X) A) := by
  rw [dress,Paths.exp_star_skew h]; exact term_sum _ _

theorem ad_product (X A B : Op d) (n : ℕ) :
    (ad X ^ n) (A*B) = ∑ k ∈ Finset.range (n+1),
      (n.choose k : ℝ) • ((ad X ^ k) A * (ad X ^ (n-k)) B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (ad X) n,mul_apply_eq_comp,ih,map_sum]
    have hsm (z : ℝ) (M : Op d) : ad X (z • M) = z • ad X M := by
      simp only [ad_eq,Ring.lie_def,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    have hs (k : ℕ) (M : Op d) : ad X ((ad X ^ k) M) = (ad X ^ (k+1)) M :=
      (ad_succ _ _ _).symm
    simp only [hsm,ad_leibniz,smul_add,Finset.sum_add_distrib,hs]
    rw [Finset.sum_range_succ (n := n) (f := fun k =>
      (n.choose k : ℝ) • ((ad X ^ (k+1)) A * (ad X ^ (n-k)) B))]
    rw [Finset.sum_range_succ' (n := n) (f := fun k =>
      (n.choose k : ℝ) • ((ad X ^ k) A * (ad X ^ (n-k+1)) B))]
    rw [Finset.sum_range_succ,Finset.sum_range_succ']
    simp only [Nat.choose_self,Nat.choose_zero_right,Nat.sub_self,Nat.sub_zero]
    rw [add_right_comm,← add_assoc,← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.choose_succ_succ,Nat.cast_add,add_smul,Nat.succ_sub_succ_eq_sub,
      show n-(k+1)+1 = n-k by have := Finset.mem_range.mp hk; omega]

end Ad
end Evolution

namespace Evolution
section Recursion
variable {d : Type} [Fintype d] [DecidableEq d]

theorem factorial_split {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : ℝ)⁻¹ * n.choose k =
      (k.factorial : ℝ)⁻¹ * ((n-k).factorial : ℝ)⁻¹ := by
  have he : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp
  exact he

theorem term_step {A B X : Op d} (h : ⁅X,A⁆ = B*A) (n : ℕ) :
    term X A (n+1) = ((n:ℝ)+1)⁻¹ • (∑ k ∈ Finset.range (n+1),
      term X B k * term X A (n-k)) := by
  rw [term,Nat.factorial_succ,pow_succ,mul_apply_eq_comp,ad_eq,h,ad_product,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,mul_inv,← smul_smul]
  apply congrArg (((n:ℝ)+1)⁻¹ • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [term,term,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
    factorial_split (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end Recursion
end Evolution

end Commutators

section Scales

/-! ## Exponentially weighted scales of interactions -/

namespace Estimates
open Evolution
section Scale
variable {d : Type} [Fintype d] [DecidableEq d]

abbrev Scale (d : Type) [Fintype d] := ℝ → Op d → ℝ → Prop

structure Bounds (P : Scale d) : Prop where
  cone : ∀ μ, Cone (P μ)
  lower : ∀ {μ ν x a}, ν ≤ μ → P μ x a → P ν x a
  scale : ∀ {μ x a r}, P μ x a → 0 ≤ r → P μ (r • x) (r*a)
  nonneg : ∀ {μ x a}, P μ x a → 0 ≤ a

structure Action (G P : Scale d) (C : ℝ) : Prop extends Bounds P where
  lowerGen : ∀ {μ ν x a}, ν ≤ μ → G μ x a → G ν x a
  pos : 0 ≤ C
  act : ∀ {μ δ : ℝ} {Y X u v}, 0 < δ → δ ≤ μ → G μ Y u → P μ X v →
    P (μ-δ) ⁅Y,X⁆ (C*u/δ*v)

variable {G P : Scale d} {C μ δ r u v : ℝ} {Y X : Op d}

theorem Bounds.series (h : Bounds P) {f : ℕ → Op d} {c : ℕ → ℝ}
    (hf : HasSum f X) (hc : HasSum c v) (hk : ∀ n, P μ (f n) (c n)) :
    P μ X v := by
  have hs (n : ℕ) : P μ (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, c i) := by
    induction n with
    | zero => simpa using (h.cone μ).zero
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact (h.cone μ).add ih (hk n)
  exact (h.cone μ).limit hs hf.tendsto_sum_nat hc.tendsto_sum_nat

theorem Action.iter (h : Action G P C) (hd : 0 < δ) (hy : G μ Y u) (hx : P μ X v)
    (k : ℕ) (he : k*δ ≤ μ) :
    P (μ-k*δ) ((ad Y ^ k) X) ((C*u/δ)^k*v) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at he ⊢
    rw [ad_succ,pow_succ',mul_assoc,← sub_sub]
    exact h.act hd (by linarith) (h.lowerGen
      (sub_le_self _ (by positivity)) hy) (ih (by linarith))

theorem Action.term (h : Action G P C) (hd : 0 < δ) (he : δ ≤ μ)
    (hy : G μ Y u) (hx : P μ X v) (hu : 0 ≤ u) (hr : 3*C*u/δ ≤ r) (n : ℕ) :
    P (μ-δ) (Evolution.term Y X n) (r^n*v) := by
  have hc := h.pos
  have hv := h.nonneg hx
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa [Evolution.term] using h.lower (sub_le_self μ hd.le) hx
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (n:ℝ)*(δ/n) = δ := by field_simp
  have ha := h.iter (show 0 < δ/n by positivity) hy hx n (by rwa [hf])
  rw [hf] at ha
  refine (h.cone _).mono (h.scale ha (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)) ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hv
  calc
    _ = ((n:ℝ)^n / n.factorial)*(C*u/δ)^n := by
      rw [show C*u/(δ/n) = n*(C*u/δ) by field_simp, mul_pow]
      ring
    _ ≤ Real.exp n * (C*u/δ)^n := by
      gcongr
      exact Real.pow_div_factorial_le_exp _ hn'.le _
    _ ≤ (3:ℝ)^n * (C*u/δ)^n := by
      rw [← mul_one (n:ℝ),Real.exp_nat_mul]
      gcongr
      exact Real.exp_one_lt_three.le
    _ ≤ r^n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by convert hr using 1; ring) _

end Scale
end Estimates

namespace Estimates
open NormedSpace Evolution
section Tail
variable {d : Type} [Fintype d] [DecidableEq d]
  {G P : Scale d} {C μ δ r u v : ℝ} {Y X : Op d}

theorem Action.tail (h : Action G P C) (hd : 0 < δ) (he : δ ≤ μ) (hy : G μ Y u)
    (hs : star Y = -Y) (hx : P μ X v) (hu : 0 ≤ u) (hr : 3*C*u/δ ≤ r)
    (hr' : r ≤ 1/2) (k : ℕ) :
    P (μ-δ) (dress (exp Y) X - ∑ i ∈ Finset.range k, Evolution.term Y X i) (2*r^k*v) := by
  have hc := h.pos
  have hv := h.nonneg hx
  have h₀ : 0 ≤ r := le_trans (by positivity) hr
  have h₁ := hasSum_geometric_of_lt_one h₀ (show r < 1 by linarith)
  have h₂ := h.series ((hasSum_nat_add_iff' k).mpr (term_dress hs X))
    ((h₁.mul_right (r^k)).mul_right v) (fun n => by
      simpa only [pow_add] using h.term hd he hy hx hu hr (n+k))
  apply (h.cone _).mono h₂
  have hinv : (1-r)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  gcongr

theorem term_zero (Y X : Op d) : term Y X 0 = X := by simp [term]
theorem term_one (Y X : Op d) : term Y X 1 = ⁅Y,X⁆ := by simp [term,ad_eq]

theorem Action.change (h : Action G P C) (hd : 0 < δ) (he : δ ≤ μ) (hy : G μ Y u)
    (hs : star Y = -Y) (hx : P μ X v) (hu : 0 ≤ u) (hr : 3*C*u/δ ≤ r)
    (hr' : r ≤ 1/2) :
    P (μ-δ) (dress (exp Y) X - X) (2*r*v) := by
  simpa [term_zero] using h.tail hd he hy hs hx hu hr hr' 1

theorem Action.transport (h : Action G P C) (hd : 0 < δ) (he : δ ≤ μ) (hy : G μ Y u)
    (hs : star Y = -Y) (hx : P μ X v) (hu : 0 ≤ u) (hr : 3*C*u/δ ≤ r)
    (hr' : r ≤ 1/2) : P (μ-δ) (dress (exp Y) X) ((1+2*r)*v) := by
  have ht := (h.cone _).add (h.change hd he hy hs hx hu hr hr')
    (h.lower (sub_le_self μ hd.le) hx)
  rwa [sub_add_cancel,add_comm (2*r*v),← one_add_mul] at ht

/-- The linear cancellation only needs the background Z. -/
theorem Action.remainder (h : Action G P C) (hd : 0 < δ) (he : δ ≤ μ) (hy : G μ Y u)
    (hs : star Y = -Y) {Z : Op d} {z : ℝ} (hz : P μ Z z)
    (hx : P μ X v) (hu : 0 ≤ u) (hr : 3*C*u/δ ≤ r)
    (hr' : r ≤ 1/2) :
    P (μ-δ) (dress (exp Y) (Z+X) - (Z + (X - ⁅Z,Y⁆))) (2*r^2*z+2*r*v) := by
  have ht := h.tail hd he hy hs hz hu hr hr' 2
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    term_zero,term_one] at ht
  convert (h.cone _).add ht (h.change hd he hy hs hx hu hr hr') using 1
  rw [dress_add,Ring.lie_def,Ring.lie_def]
  abel

end Tail
end Estimates

end Scales

section Iteration

/-! ## Removal of the first order term at one scale -/

namespace Estimates
open NormedSpace
section Removal
variable {d : Type} [Fintype d] [DecidableEq d]

/-- A bound on conjugation, quantified over any compatible observable scale. -/
def Moves (G : Scale d) (C : ℝ) (U : Op d) (μ ν m : ℝ) :=
  ∀ (P : Scale d), Action G P C → ∀ X v, P μ X v → P ν (dress U X) (m*v)

def Removal (G D : Scale d) (Z X : Op d) (ν a : ℝ) :=
  ∃ Y, star Y = -Y ∧ G ν Y a ∧ D ν (X - ⁅Z,Y⁆) a

variable {G P D : Scale d} {C μ ν τ u v z m n s r : ℝ} {Z X A U V : Op d}

omit [DecidableEq d] in
theorem dress_comp (U V X : Op d) : dress (U*V) X = dress U (dress V X) := by
  rw [dress,dress,dress,star_mul]
  simp only [mul_assoc]

theorem Moves.id (G : Scale d) (C μ : ℝ) : Moves G C 1 μ μ 1 :=
  fun _ _ _ _ hx => by simpa [dress]

theorem Moves.mono (h : Moves G C U μ ν m) (he : τ ≤ ν) (hn : m ≤ n) :
    Moves G C U μ τ n := by
  intro P hp X v hx
  exact (hp.cone τ).mono (hp.lower he (h P hp X v hx))
    (mul_le_mul_of_nonneg_right hn (hp.nonneg hx))

theorem Moves.comp (h : Moves G C V ν τ n) (k : Moves G C U μ ν m) :
    Moves G C (V*U) μ τ (n*m) := by
  intro P hp X v hx
  rw [dress_comp,mul_assoc]
  exact h P hp _ _ (k P hp _ _ hx)

omit [DecidableEq d] in
theorem bracket_herm (hz : Z.IsHermitian) (ha : star A = -A) :
    (⁅Z,A⁆ : Op d).IsHermitian := by
  change star ⁅Z,A⁆ = _
  have he : star Z = Z := hz
  rw [Ring.lie_def,star_sub,star_mul,star_mul,ha,he,neg_mul,mul_neg]
  abel

theorem Removal.step (h : Removal G D Z X (μ-s) u) (hp : Action G P C)
    (hz : P μ Z z) (hv : P μ X v) (hZ : Z.IsHermitian) (hX : X.IsHermitian)
    (hs : 0 < s) (he : 2*s ≤ μ) (hu : 0 ≤ u)
    (hr : 3*C*u/s ≤ r) (hr' : r ≤ 1/2) :
    ∃ U ∈ unitary (Op d), Moves G C U μ (μ-2*s) (1+2*r) ∧
      ∃ A V, A.IsHermitian ∧ V.IsHermitian ∧
        D (μ-s) A u ∧ P (μ-2*s) V (2*r^2*z+2*r*v) ∧
        dress U (Z+X) = Z + A + V := by
  obtain ⟨Y,hy,hg,hA⟩ := h
  have hh := hX.sub (bracket_herm hZ hy)
  have h₁ : μ-s ≤ μ := by linarith
  have h₂ : s ≤ μ-s := by linarith
  rw [two_mul,← sub_sub]
  refine ⟨exp Y,Paths.exp_unit_skew hy,?_,_,_,hh,
    (dress_herm _ (hZ.add hX)).sub (hZ.add hh),hA,?_,(add_sub_cancel _ _).symm⟩
  · intro Q hq B b hb
    exact hq.transport hs h₂ hg hy (hq.lower h₁ hb) hu hr hr'
  exact hp.remainder hs h₂ hg hy (hp.lower h₁ hz) (hp.lower h₁ hv) hu hr hr'

end Removal
end Estimates

namespace Estimates
open Filter Topology

def rate (C B s : ℝ) := (3*C*B)*s^6

structure Small (C B z t : ℝ) : Prop where
  pos : 0 < t
  small : 8*t ≤ 1
  gain : ∀ s, 0 < s → s ≤ t → B*s^7 ≤ s
  slow : ∀ s, 0 < s → s ≤ t → 2*rate C B s ≤ s
  next : ∀ s, 0 < s → s ≤ t →
    2*(rate C B s)^2*z+2*rate C B s*s^10 ≤ (s/2)^10

/-- The starting radius is chosen independently of the volume. -/
theorem choose_small (C B z : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ t ≤ m, Small C B z t := by
  have hg : ∀ᶠ s : ℝ in 𝓝 0, B*s^6 < 1 :=
    (show Continuous fun s : ℝ => B*s^6 by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have hs : ∀ᶠ s : ℝ in 𝓝 0, 2*(3*C*B)*s^5 < 1 :=
    (show Continuous fun s : ℝ => 2*(3*C*B)*s^5 by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have hn : ∀ᶠ s : ℝ in 𝓝 0, 2*(3*C*B)^2*s^2*z + 2*(3*C*B)*s^6 < (1/2)^10 :=
    (show Continuous fun s : ℝ => 2*(3*C*B)^2*s^2*z + 2*(3*C*B)*s^6 by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp (hg.and (hs.and hn))
  let t := min m (min (a/2) (1/8))
  have h₁ : t ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : t ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  have H (s : ℝ) (hp : 0 < s) (ht : s ≤ t) :=
    h (y := s) (by rw [Real.dist_eq,sub_zero,abs_of_pos hp]; linarith)
  refine ⟨t,min_le_left _ _,by unfold t; positivity,by linarith,?_,?_,?_⟩
  · intro s hp ht
    have := mul_le_mul_of_nonneg_right (H s hp ht).1.le hp.le
    linarith
  · intro s hp ht
    have := mul_le_mul_of_nonneg_right (H s hp ht).2.1.le hp.le
    unfold rate; linarith
  intro s hp ht
  have := mul_le_mul_of_nonneg_right (H s hp ht).2.2.le (pow_nonneg hp.le 10)
  unfold rate; linarith

end Estimates

namespace Estimates
open Filter Topology
variable {d : Type} [Fintype d] [DecidableEq d]
  {G P D : Scale d} {C B z t η μ : ℝ} {H X : Op d}

/-- All background estimates are required only inside the prescribed ball.
The norm comparison at the bottom scale may depend on the volume. -/
structure Iteration (G P D : Scale d) (H : Op d) (C B z t η μ : ℝ) : Prop where
  act : Action G P C
  done : Bounds D
  bound : ControlledCost (P μ)
  pos : 0 ≤ μ
  const : 0 ≤ B
  budget : 2*t ≤ η
  small : Small C B z t
  base : ∀ {s A}, 0 < s → s ≤ t → D (μ+4*s) A η → P (μ+4*s) (H+A) z
  remove : ∀ {s A V}, 0 < s → s ≤ t → (H+A).IsHermitian → V.IsHermitian →
    D (μ+4*s) A η → P (μ+4*s) V (s^10) →
    Removal G D (H+A) V (μ+4*s-s) (B*s^7)

def width (t : ℝ) (n : ℕ) := t*(1/2)^n

theorem width_succ (t : ℝ) (n : ℕ) : width t (n+1) = width t n/2 := by
  rw [width,width,pow_succ]; ring

theorem width_pos (ht : 0 < t) (n : ℕ) : 0 < width t n := by unfold width; positivity

theorem width_le (ht : 0 < t) (n : ℕ) : width t n ≤ t :=
  mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem Iteration.run (h : Iteration G P D H C B z t η μ)
    {A V : Op d} (hx : X = H + A + V) (hh : (H+A).IsHermitian) (hv : V.IsHermitian)
    (ha : D (μ+4*t) A (η-2*t)) (hp : P (μ+4*t) V (t^10)) (n : ℕ) :
    let s := width t n
    ∃ U ∈ unitary (Op d), Moves G C U (μ+4*t) (μ+4*s) (1+4*(t-s)) ∧
      ∃ A V, (H+A).IsHermitian ∧ V.IsHermitian ∧
        D (μ+4*s) A (η-2*s) ∧ P (μ+4*s) V (s^10) ∧ dress U X = H + A + V := by
  induction n with
  | zero =>
    simp only [width,pow_zero,mul_one,sub_self,mul_zero,add_zero]
    exact ⟨1,(unitary _).one_mem,Moves.id _ _ _,A,V,hh,hv,ha,hp,by simpa [dress]⟩
  | succ n ih =>
    let s := width t n
    have hs : 0 < s := width_pos h.small.pos n
    have ht : s ≤ t := width_le h.small.pos n
    obtain ⟨U,hu,hmove,A',V',hh',hv',ha',hp',he⟩ := ih
    have hD := (h.done.cone (μ+4*s)).mono ha' (show η-2*s ≤ η by linarith)
    have h₀ := h.small.small
    have h₁ := h.small.slow s hs ht
    have hr : 3*C*(B*s^7)/s ≤ rate C B s := le_of_eq (by unfold rate; field_simp)
    have hm := h.pos
    have hb := h.const
    obtain ⟨W,hw,hmove',A₁,V₁,hA,hV,h₁',h₂',he'⟩ :=
      (h.remove hs ht hh' hv' hD hp').step h.act (h.base hs ht hD) hp' hh' hv'
        hs (by linarith) (by positivity) hr (by linarith)
    rw [width_succ]
    change ∃ W ∈ unitary (Op d), Moves G C W _ (μ+4*(s/2)) _ ∧ _
    have hs' : μ+4*s-2*s = μ+4*(s/2) := by ring
    rw [hs'] at hmove' h₂'
    refine ⟨W*U,(unitary _).mul_mem hw hu,?_,A'+A₁,V₁,by rw [← add_assoc]; exact hh'.add hA,
      hV,?_,(h.act.cone _).mono h₂' (h.small.next s hs ht),?_⟩
    · apply (hmove'.comp hmove).mono le_rfl
      change (1+2*rate C B s)*(1+4*(t-s)) ≤ 1+4*(t-s/2)
      have hle := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 1+4*(t-s))
      nlinarith [mul_le_mul_of_nonneg_left h₀ hs.le,sq_nonneg s]
    · refine (h.done.cone _).mono ((h.done.cone _).add
        (h.done.lower (by change μ+4*(s/2) ≤ μ+4*s; linarith) ha')
        (h.done.lower (by linarith) h₁')) ?_
      change η-2*s+B*s^7 ≤ η-2*(s/2)
      linarith [h.small.gain s hs ht]
    rw [dress_comp,he,he',add_assoc H A' A₁]

end Estimates

namespace Estimates
open Filter Topology
variable {d : Type} [Fintype d] [DecidableEq d]
  {G P D : Scale d} {C B z t η μ : ℝ} {H X : Op d}

theorem sub_unitary {U : ℕ → Op d} (hu : ∀ n, U n ∈ unitary (Op d)) :
    ∃ W ∈ unitary (Op d), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (U ∘ φ) atTop (𝓝 W) := by
  have hb (n) : U n ∈ Metric.closedBall (0 : Op d) ‖(1:Op d)‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_eq (by simpa using CStarRing.norm_coe_unitary_mul ⟨U n,hu n⟩ 1)
  obtain ⟨W,_,φ,hφ,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  exact ⟨W,isClosed_unitary.mem_of_tendsto hw (Eventually.of_forall fun n => hu (φ n)),
    φ,hφ,hw⟩

/-- The limit of the iteration, taken in each finite volume. Exponentially
small, long interactions can still be present in D at the bottom scale. -/
theorem Iteration.finish (h : Iteration G P D H C B z t η μ)
    {A V : Op d} (hx : X = H + A + V) (hh : (H+A).IsHermitian) (hv : V.IsHermitian)
    (ha : D (μ+4*t) A (η-2*t)) (hp : P (μ+4*t) V (t^10)) :
    ∃ U ∈ unitary (Op d), Moves G C U (μ+4*t) μ 2 ∧ D μ (dress U X - H) η := by
  choose U hu hm A' V' _ _ hA hV he using h.run hx hh hv ha hp
  obtain ⟨W,hw,φ,hφ,ht⟩ := sub_unitary hu
  have hc (Z : Op d) : Tendsto (fun n => dress (U (φ n)) Z) atTop (𝓝 (dress W Z)) :=
    (ht.mul_const Z).mul ht.star
  have hμ (n : ℕ) : μ ≤ μ+4*width t n := by
    have := width_pos h.small.pos n
    linarith
  refine ⟨W,hw,?_,?_⟩
  · intro Q hq Z a hz
    refine (hq.cone _).limit (fun n =>
      (hm (φ n)).mono (hμ _) ?_ Q hq _ _ hz) (hc Z) tendsto_const_nhds
    linarith [h.small.small,width_pos h.small.pos (φ n)]
  have hv₀ : Tendsto V' atTop (𝓝 0) := by
    obtain ⟨M,_,hM⟩ := h.bound
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => hM _ _ (h.act.lower (hμ _) (hV n))) ?_
    have hw₀ : Tendsto (width t) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => t*(1/2)^n) atTop (𝓝 0)
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul t
    simpa using (hw₀.pow 10).const_mul M
  have h₁ (n) : D μ (dress (U n) X - V' n - H) η := by
    rw [he,add_sub_cancel_right,add_sub_cancel_left]
    exact (h.done.cone _).mono (h.done.lower (hμ _) (hA n))
      (sub_le_self _ (mul_nonneg (by norm_num) (width_pos h.small.pos n).le))
  refine (h.done.cone _).limit (fun n => h₁ (φ n)) ?_ tendsto_const_nhds
  simpa [Function.comp_def] using ((hc X).sub (hv₀.comp hφ.tendsto_atTop)).sub_const H

end Estimates

end Iteration

section Families

/-! ## Finite-volume algebras and translated families -/

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

structure Net (L : ℕ) [NeZero L] (d : Type) [Fintype d] [DecidableEq d] where
  D : ℕ
  pos : 0 < D
  reg : Finset (Cell L) → StarSubalgebra ℂ (Op d)
  mono : ∀ {S T}, S ⊆ T → reg S ≤ reg T
  apart : ∀ {S T X Y}, X ∈ reg S → Y ∈ reg T → ¬ Near D S T → Commute X Y

abbrev Family (L : ℕ) (d : Type) := Cell L → Op d

abbrev Kind (L : ℕ) (d : Type) := Finset (Cell L) → ℕ → Family L d → ℝ → Prop

def Supported (N : Net L d) (S : Finset (Cell L)) (X : Family L d) :=
  ∀ r, X r ∈ N.reg (moveBy r S)

variable {N : Net L d} {S T : Finset (Cell L)} {X Y : Family L d} {r : Cell L}

theorem Supported.mono (h : Supported N S X) (hs : S ⊆ T) : Supported N T X :=
  fun i => N.mono (Finset.image_mono _ hs) (h i)

theorem Supported.adjoint (h : Supported N S X) : Supported N S (star X) :=
  fun i => star_mem (h i)

theorem Supported.scale (h : Supported N S X) (c : ℝ) : Supported N S (c • X) :=
  fun i => by
    rw [Pi.smul_apply,← Complex.coe_smul]
    exact (N.reg _).smul_mem (h i) _

theorem Supported.shift (h : Supported N S X) (r : Cell L) :
    Supported N (moveBy r S) (fun i => X (i+r)) := fun i => by rw [move_move]; exact h _

theorem Supported.pair (h : Supported N S X) (k : Supported N T Y) :
    Supported N (S ∪ T) (fun i => X i * Y i) := fun i => mul_mem
  ((h.mono Finset.subset_union_left) i) ((k.mono Finset.subset_union_right) i)

theorem Supported.bracket (h : Supported N S X) (k : Supported N T Y) (r : Cell L) :
    Supported N (S ∪ moveBy r T) (fun i => ⁅Y (i+r),X i⁆) := by
  intro i
  dsimp only
  rw [Ring.lie_def]
  have ha := h.mono (Finset.subset_union_left (s₂ := moveBy r T)) i
  have hb := (k.shift r).mono (Finset.subset_union_right (s₁ := S)) i
  exact sub_mem (mul_mem hb ha) (mul_mem ha hb)

theorem Supported.disjoint (h : Supported N S X) (k : Supported N T Y)
    (hr : r ∉ contacts N.D S T) (i : Cell L) : Commute (X i) (Y (i+r)) :=
  N.apart (h i) (k.shift r i) (fun he => hr (mem_contacts.mpr (near_move.mp he)))

/-- The cost of a family does not include a volume factor. The label and
the support shift together, but the operators need not be translates. -/
theorem Supported.expand (h : Supported N S X) (k : Supported N T Y) :
    ⁅∑ i, Y i, ∑ i, X i⁆ =
      ∑ r ∈ contacts N.D S T, ∑ i, ⁅Y (i+r), X i⁆ := by
  have he (i : Cell L) : ⁅∑ j, Y j,X i⁆ = ∑ r, ⁅Y (i+r),X i⁆ := by
    simp only [Ring.lie_def,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact (Equiv.sum_comp (Equiv.addLeft i) fun j => ⁅Y j,X i⁆).symm
  rw [show ⁅∑ i, Y i, ∑ i, X i⁆ = ∑ i, ⁅∑ j,Y j, X i⁆ by
    simp only [Ring.lie_def,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]]
  simp only [he]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
  exact Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr (h.disjoint k hr i).symm.eq

end Flow

namespace Flow
open Estimates Real

def price (p : ℕ) (μ : ℝ) (n : ℕ) (u : ℝ) := (n:ℝ)^p * exp (μ*n) * u

theorem price_mono {p n : ℕ} {μ ν u v : ℝ} (h : ν ≤ μ) (hu : 0 ≤ u) (he : u ≤ v) :
    price p ν n u ≤ price p μ n v := by unfold price; gcongr

theorem price_nonneg {p n : ℕ} {μ u : ℝ} (h : 0 ≤ u) : 0 ≤ price p μ n u := by
  unfold price; positivity

theorem le_price {p n : ℕ} {μ u : ℝ} (hn : 0 < n) (hm : 0 ≤ μ) (hu : 0 ≤ u) :
    u ≤ price p μ n u := by
  have hs : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact le_mul_of_one_le_left hu (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs)
    (Real.one_le_exp (by positivity)))

variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]

def Atom (N : Net L d) (P : Kind L d) (p : ℕ) (μ : ℝ) (A : Op d) (a : ℝ) :=
  ∃ (S : Finset (Cell L)) (n : ℕ) (X : Family L d) (u : ℝ),
    Size N.D S n ∧ Supported N S X ∧ P S n X u ∧ 0 ≤ u ∧
    A = ∑ i, X i ∧ a = price p μ n u

def ListCost (N : Net L d) (P : Kind L d) (p : ℕ := 2) : Scale d :=
  fun μ => Budget (Atom N P p μ)

variable {N : Net L d} {S : Finset (Cell L)} {X : Family L d}
  {P : Kind L d} {m n p : ℕ} {μ ν u v : ℝ} {A : Op d}

theorem priced (h : Size N.D S n) (hx : Supported N S X) (hp : P S n X u) (hu : 0 ≤ u) :
    ListCost N P p μ (∑ i, X i) (price p μ n u) :=
  Budget.atom ⟨S,n,X,u,h,hx,hp,hu,rfl,rfl⟩ (price_nonneg hu)

theorem lower (h : ν ≤ μ) (hp : ListCost N P p μ A v) : ListCost N P p ν A v := by
  apply Budget.lift hp
  rintro _ _ ⟨S,n,X,u,hs,hx,hp,hu,rfl,rfl⟩ _
  exact Budget.mono (priced hs hx hp hu) (price_mono h hu le_rfl)

theorem cost_bound {M : ℝ} (N : Net L d) (p : ℕ) (hm : 0 ≤ M) (hμ : 0 ≤ μ)
    (h : ∀ S n X u, P S n X u → 0 ≤ u → ∀ i, ‖X i‖ ≤ M*u) :
    ControlledCost (ListCost N P p μ) := by
  refine ControlledCost.budget ⟨(L:ℝ)^2*M,by positivity,?_⟩
  rintro _ _ ⟨S,n,X,u,hs,_,hp,hu,rfl,rfl⟩
  calc
    _ ≤ ∑ i : Cell L, M*u := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => h _ _ _ _ hp hu i)
    _ = (L:ℝ)^2*M*u := by
      simp [Cell,Fintype.card_prod,ZMod.card]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_price hs.pos hμ hu) (by positivity)

theorem list_bounds (N : Net L d) (p : ℕ)
    (k : ∀ S n X u, P S n X u → 0 ≤ u → ∀ r : ℝ, 0 ≤ r → P S n (r • X) (r*u)) :
    Bounds (ListCost N P p) where
  cone _ := budgetCone _
  lower h := lower h
  scale := by
    intro μ A a r ha hr
    refine Budget.map ha (fun B => r • B) (by fun_prop) (smul_add r) hr ?_
    rintro _ _ ⟨S,n,X,u,hs,hx,hp,hu,rfl,rfl⟩ _
    refine Budget.atom ⟨S,n,r • X,r*u,hs,hx.scale _,k _ _ _ _ hp hu _ hr,
      by positivity,by simp [Finset.smul_sum],by unfold price; ring⟩
        (mul_nonneg hr (price_nonneg hu))
  nonneg h := Budget.nonneg h

end Flow

namespace Flow
open Real
section Prices
variable {x y u v a b c μ ε : ℝ}

theorem split_exp (μ ε x : ℝ) :
    exp ((μ-ε)*x) * exp (ε*x) = exp (μ*x) := by
  rw [← exp_add]; ring_nf

theorem moment_one (h : 0 < ε) (x μ : ℝ) :
    x * exp ((μ-ε)*x) ≤ exp (μ*x) / ε := by
  rw [le_div_iff₀ h, ← split_exp μ ε, show x*exp ((μ-ε)*x)*ε =
    exp ((μ-ε)*x)*(ε*x) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε*x)]) (by positivity)

theorem price_loss {n : ℕ} (he : 0 < ε) (hu : 0 ≤ u) :
    price 2 (μ-ε) n u ≤ (2/ε^2)*price 0 μ n u := by
  have h₁ : (ε*n)^2 ≤ 2*exp (ε*n) := by
    have := Real.pow_div_factorial_le_exp (ε*n) (by positivity) 2
    norm_num at this
    linarith
  unfold price
  rw [← split_exp μ ε,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right h₁ (show 0 ≤ exp ((μ-ε)*n)*u by positivity) using 1 <;>
    ring

theorem loss_one (hx : 1 ≤ x) (hy : 1 ≤ y) (he : 0 < ε) :
    x*y*((x+y)^2*exp ((μ-ε)*(x+y))) ≤
      (2/ε)*(x^2*exp (μ*x))*(y^2*exp (μ*y)) := by
  have hp : x+y ≤ 2*x*y := by nlinarith
  have hq := moment_one he (x+y) μ
  have h₀ : 0 < x := by linarith
  have h₁ : 0 < y := by linarith
  calc
    _ = (x*y*(x+y))*((x+y)*exp ((μ-ε)*(x+y))) := by ring
    _ ≤ (x*y*(2*x*y))*(exp (μ*(x+y))/ε) := by gcongr
    _ = _ := by rw [mul_add,exp_add]; ring

theorem price_pairs {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (he : 0 < ε) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ a*n*m) :
    c * price 2 (μ-ε) (n+m) (b*u*v) ≤
      (2*a*b/ε) * price 2 μ n u * price 2 μ m v := by
  refine (mul_le_mul_of_nonneg_right hc (price_nonneg (by positivity))).trans ?_
  have hl := loss_one (μ := μ) (by exact_mod_cast hn : (1:ℝ) ≤ n)
    (by exact_mod_cast hm : (1:ℝ) ≤ m) he
  unfold price
  rw [Nat.cast_add]
  convert mul_le_mul_of_nonneg_right hl (show 0 ≤ a*b*u*v by positivity) using 1 <;> ring

end Prices
end Flow

namespace Flow
open Estimates
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {N : Net L d} {P G : Kind L d} {a b μ ε : ℝ}

def bracketCost (D : ℕ) := 2 * crossCount D * 2

theorem bracketCost_pos (D : ℕ) : 0 < bracketCost D := by
  have := crossCount_pos D
  unfold bracketCost; positivity

theorem list_action (h : Bounds (ListCost N P))
    (hbr : ∀ S T n m X Y u v, Size N.D S n → Size N.D T m →
      Supported N S X → Supported N T Y →
      P S n X u → G T m Y v → 0 ≤ u → 0 ≤ v →
      ∀ r ∈ contacts N.D S T, P (S ∪ moveBy r T) (n+m)
        (fun i => ⁅Y (i+r),X i⁆) (2*u*v)) :
    Action (ListCost N G) (ListCost N P) (bracketCost N.D) where
  toBounds := h
  lowerGen h := lower h
  pos := (bracketCost_pos _).le
  act := by
    intro μ ε Y X u v he _ hy hx
    rw [mul_div_right_comm]
    refine Budget.bilinear hy hx (fun A B => ⁅A,B⁆)
      (by simp only [Ring.lie_def]; fun_prop)
      (by intro U V W; simp only [Ring.lie_def,add_mul,mul_add]; abel)
      (by intro U V W; simp only [Ring.lie_def,add_mul,mul_add]; abel)
      (div_nonneg (bracketCost_pos _).le he.le) ?_
    rintro _ _ _ _ ⟨T,m,Y',b,ht,hy',hg,hb,rfl,rfl⟩ ⟨S,n,X',a,hs,hx',hp,ha,rfl,rfl⟩ _ _
    rw [hx'.expand hy',mul_right_comm]
    refine Budget.mono (Budget.finite_sum (a := price 2 (μ-ε) (n+m) (2*a*b)) ?_) ?_
    · intro r hr
      exact priced (hs.glue (ht.move r) (mem_contacts.mp hr)) (hx'.bracket hy' r)
        (hbr _ _ _ _ _ _ _ _ hs ht hx' hy' hp hg ha hb r hr) (by positivity)
    exact price_pairs hs.pos ht.pos he ha hb (crossCount_pos _).le (by norm_num)
      (contact_count hs ht)

theorem bracket_norm (A B : Op d) : ‖⁅A,B⁆‖ ≤ 2*‖A‖*‖B‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  exact le_of_eq (by ring)

end Flow

end Families

section Observables

/-! ## Observables at a fixed cell -/

namespace Flow
open Estimates Real
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {N : Net L d} {S T : Finset (Cell L)} {X Y : Family L d}
  {i : Cell L} {A B : Op d} {μ a b u : ℝ} {n : ℕ}

def AtCell (i : Cell L) (S : Finset (Cell L)) (_ : ℕ) (X : Family L d) (u : ℝ) :=
  i ∈ S ∧ (∀ r, r ≠ 0 → X r = 0) ∧ ‖X 0‖ ≤ u

abbrev Observable (N : Net L d) (i : Cell L) := ListCost N (AtCell i (d := d))

theorem point_bounds (N : Net L d) (i : Cell L) : Bounds (Observable N i) := by
  apply list_bounds
  rintro S n X u ⟨hi,hx,h⟩ _ r hr
  refine ⟨hi,fun s hs => by simp [hx s hs],?_⟩
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h hr

theorem point_action {G : Kind L d} (N : Net L d) (i : Cell L)
    (h : ∀ S n Y u, G S n Y u → 0 ≤ u → ∀ r, ‖Y r‖ ≤ u) :
    Action (ListCost N G) (Observable N i) (bracketCost N.D) := by
  apply list_action (point_bounds N i)
  rintro S T n m X Y u v _ _ _ _ ⟨hi,hx,h₁⟩ hy _ hv r _
  refine ⟨Finset.mem_union_left _ hi,fun s hs => by simp [Ring.lie_def,hx s hs],?_⟩
  exact (bracket_norm _ _).trans (by rw [mul_right_comm]; gcongr; exact h _ _ _ _ hy hv _)

theorem point (hs : Size N.D S n) (hi : i ∈ S)
    (ha : A ∈ N.reg S) (hu : ‖A‖ ≤ u) :
    Observable N i μ A (price 2 μ n u) := by
  let X : Family L d := fun r => if r = 0 then A else 0
  have hx : Supported N S X := by
    intro r
    by_cases hr : r = 0
    · simpa [X,hr]
    simp [X,hr]
  have he : AtCell i S n X u := ⟨hi,fun r hr => by simp [X,hr],by simpa [X]⟩
  simpa [X] using (priced (p := 2) (μ := μ) hs hx he ((norm_nonneg _).trans hu))

theorem point_induct {Q : Op d → ℝ → Prop} (h : Observable N i μ A a)
    (hq : Cone Q) (k : ∀ S n A u, Size N.D S n → i ∈ S → A ∈ N.reg S → ‖A‖ ≤ u →
      Q A (price 2 μ n u)) : Q A a := by
  apply hq.of_atoms h
  rintro _ _ ⟨S,n,X,u,hs,hx,⟨hi,h,h₁⟩,_,rfl,rfl⟩ _
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun r _ hr => h r hr)]
  exact k _ _ _ _ hs hi (by simpa using hx 0) h₁

theorem point_mul (h : Observable N i μ A a) (k : Observable N i μ B b) :
    Observable N i μ (A*B) (4*a*b) := by
  have hp := (point_bounds N i).cone μ
  have hb := (point_bounds N i).nonneg k
  rw [mul_right_comm]
  apply point_induct h (hp.map (T := (· * B)) (by fun_prop) (fun _ _ => add_mul _ _ _)
    (by positivity))
  intro S n X u hs hi hx hu
  have hu' := (norm_nonneg _).trans hu
  have hn := price_nonneg (p := 2) (μ := μ) (n := n) hu'
  rw [mul_right_comm]
  apply point_induct k (hp.map (T := (X * ·)) (by fun_prop) (fun _ _ => mul_add _ _ _)
    (by positivity))
  intro T m Y v ht hj hy hv
  have hv' := (norm_nonneg _).trans hv
  have he : Near N.D S T := ⟨i,hi,i,hj,by simp⟩
  have hh := mul_mem (N.mono Finset.subset_union_left hx)
    (N.mono Finset.subset_union_right hy)
  refine hp.mono (point (hs.glue ht he) (Finset.mem_union_left _ hi) hh
    ((norm_mul_le X Y).trans (mul_le_mul hu hv (norm_nonneg _) hu'))) ?_
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hs.pos
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast ht.pos
  have h₂ : ((n:ℝ)+m)^2 ≤ (2*(n:ℝ)*m)^2 := by gcongr; nlinarith
  unfold price
  rw [Nat.cast_add,mul_add,exp_add]
  convert mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ exp (μ*n)*exp (μ*m)*(u*v) by positivity) using 1 <;> ring

end Flow

namespace Flow
open Estimates Real
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {N : Net L d} {i j : Cell L} {X : Op d} {μ u : ℝ} {n : ℕ}

def reach (μ : ℝ) (n : ℕ) := ((n:ℝ)+2)^2 * exp (μ*(n+1))

theorem Size.include_cell {D : ℕ} (hD : 0 < D) {S : Finset (Cell L)} {m : ℕ}
    (h : Size D S m) (hj : j ∈ S) (he : cd i j ≤ n) :
    Size D (S ∪ {i}) (m+(n+1)) := by
  constructor
  · exact h.ne.mono Finset.subset_union_left
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add h.card (by simp))
  have ha (u : Cell L) (hu : u ∈ S) : cd i u+D ≤ D*(m+(n+1)) := by
    rw [Nat.mul_add, Nat.mul_succ]
    have := Nat.le_mul_of_pos_left n hD
    have := cd_tri i j u
    have := h.diam _ hj _ hu
    omega
  intro v hv w hw
  simp only [Finset.mem_union, Finset.mem_singleton] at hv hw
  rcases hv with hv|rfl <;> rcases hw with hw|rfl
  · exact (h.diam _ hv _ hw).trans (Nat.mul_le_mul_left _ (by omega))
  · rw [cd_symm]; exact ha _ hv
  · exact ha _ hw
  rw [cd_self,zero_add]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem point_shift (h : Observable N j μ X u) (he : cd i j ≤ n) :
    Observable N i μ X (reach μ n*u) := by
  have hp := (point_bounds N i).cone μ
  apply point_induct h (hp.map (T := id) continuous_id (fun _ _ => rfl)
    (show 0 ≤ reach μ n by unfold reach; positivity))
  intro S m A a hs hj ha hb
  have h₁ := hs.include_cell N.pos hj he
  refine hp.mono (point h₁ (by simp) (N.mono Finset.subset_union_left ha) hb) ?_
  have ha' := (norm_nonneg _).trans hb
  have hm : (1:ℝ) ≤ m := by exact_mod_cast hs.pos
  unfold reach price
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_add,exp_add]
  have he' : ((m:ℝ)+(n+1))^2 ≤ (((n:ℝ)+2)*m)^2 := by gcongr; nlinarith
  convert mul_le_mul_of_nonneg_right he'
    (show 0 ≤ exp (μ*m)*exp (μ*(n+1))*a by positivity) using 1 <;> ring

theorem point_scale (h : Observable N i μ X u) (z : ℂ) :
    Observable N i μ (z • X) (‖z‖*u) := by
  have hp := (point_bounds N i).cone μ
  apply point_induct h (hp.map (T := (z • ·)) (by fun_prop) (smul_add z) (norm_nonneg z))
  intro S m A a hs hi ha hb
  rw [show ‖z‖*price 2 μ m a = price 2 μ m (‖z‖*a) by unfold price; ring]
  exact point hs hi ((N.reg _).smul_mem ha _) (by rw [norm_smul]; gcongr)

end Flow

namespace Flow
open Estimates Filter Topology Real
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {N : Net L d} {i : Cell L} {X : Op d} {μ u : ℝ}

theorem normCone (d : Type) [Fintype d] [DecidableEq d] :
    Cone (fun X : Op d => fun u => ‖X‖ ≤ u) where
  zero := norm_zero.le
  add h k := (norm_add_le _ _).trans (add_le_add h k)
  mono h e := h.trans e
  limit h hf hc := le_of_tendsto_of_tendsto' hf.norm hc h

theorem algCone (A : StarSubalgebra ℂ (Op d)) : Cone (fun X (_ : ℝ) => X ∈ A) where
  zero := zero_mem _
  add := add_mem
  mono := fun h _ => h
  limit h hf _ := A.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto hf
    (Eventually.of_forall h)

theorem point_truncate (h : Observable N i μ X u) (hm : 0 ≤ μ) (n : ℕ) :
    ∃ A ∈ N.reg (hood i (N.D*n)), ‖X-A‖ ≤ exp (-μ*n)*u := by
  have hk := liftCone (normCone d) (show ControlledCost (fun X : Op d => fun u => ‖X‖ ≤ u)
      from ⟨1,zero_le_one,by simp⟩)
    (algCone (N.reg (hood i (N.D*n)))) continuous_id (fun _ _ => rfl)
      (exp_pos (-μ*n)).le zero_le_one
  obtain ⟨E,he,ha⟩ := point_induct h hk (by
    intro S m Y a hs hi hy hb
    have ha := (norm_nonneg _).trans hb
    by_cases he : m ≤ n
    · refine ⟨0,by dsimp only; rw [norm_zero]; exact mul_nonneg (exp_pos _).le (price_nonneg ha),?_⟩
      rw [id,sub_zero]
      exact N.mono (fun j hj => mem_hood.mpr ((Nat.le_add_right _ _).trans
        ((hs.diam _ hi _ hj).trans (Nat.mul_le_mul_left _ he)))) hy
    refine ⟨Y,hb.trans ?_,by rw [id,sub_self]; exact zero_mem _⟩
    have hp : (1:ℝ) ≤ m := by exact_mod_cast hs.pos
    unfold price
    rw [← mul_assoc,mul_left_comm,← exp_add]
    exact le_mul_of_one_le_left ha (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp)
      (Real.one_le_exp (by rw [neg_mul,neg_add_eq_sub,sub_nonneg]; gcongr; omega))))
  exact ⟨X-E,ha,by rwa [sub_sub_cancel]⟩

end Flow

end Observables

end Kitaev
