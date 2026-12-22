module

public import Kitaev.Bridge

/-!
# A local expansion on the scale of the flux energy

This module applies fourth-order mixed differences in the transverse couplings so that
only loops involving both directions contribute to the central flux term, preserving the
prefactor x²y² before truncating the local expansion.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Differences

/-! ## Mixed differences of the square root in the weighted interaction norm

Evaluating the fourth mixed difference across the four increments (x, 0), (-x, 0),
(0, y), and (0, -y) keeps every corner inside the anisotropic region and yields a
volume-independent bound proportional to x² y². -/

namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

abbrev Point := ℝ × ℝ

def weight (d : Point) := |d.1| + |d.2|
theorem wpos (d : Point) : 0 ≤ weight d := add_nonneg (abs_nonneg _) (abs_nonneg _)

def move {E : Type} (d : Point) (f : Point → E) := fun p => f (d+p)
def diff {E : Type} [Sub E] (d : Point) (f : Point → E) := move d f - f

def Corners (l : List Point) : (Point → Prop) → Prop :=
  l.foldr (fun d (r : (Point → Prop) → Prop) P => r P ∧ r (move d P)) (fun P => P 0)

theorem corners_nil (P : Point → Prop) : Corners [] P = P 0 := rfl

theorem corners_cons (d : Point) (l : List Point) (P : Point → Prop) :
    Corners (d::l) P = (Corners l P ∧ Corners l (move d P)) := rfl

theorem Corners.imp {P Q : Point → Prop} (h : Corners l P) (k : ∀ p, P p → Q p) :
    Corners l Q := by
  induction l generalizing P Q with
  | nil => exact k _ h
  | cons d l ih =>
    rw [corners_cons] at *
    exact ⟨ih h.1 k,ih h.2 (fun _ => k _)⟩

theorem Corners.pair {P Q : Point → Prop} (h : Corners l P) (k : Corners l Q) :
    Corners l (fun p => P p ∧ Q p) := by
  induction l generalizing P Q with
  | nil => exact ⟨h,k⟩
  | cons d l ih =>
    rw [corners_cons] at h k ⊢
    exact ⟨ih h.1 k.1,ih h.2 k.2⟩

def Smooth (μ : ℝ) (l : List Point) : (Point → Mat L) → ℝ → Prop :=
  l.foldr (fun d (r : (Point → Mat L) → ℝ → Prop) f c =>
    r f c ∧ r (move d f) c ∧ r (diff d f) (weight d*c)) (fun f c => Thin μ (f 0) c)

theorem smooth_nil (μ : ℝ) (f : Point → Mat L) (c : ℝ) :
    Smooth μ [] f c = Thin μ (f 0) c := rfl

theorem smooth_cons (μ : ℝ) (d : Point) (l : List Point) (f : Point → Mat L) (c : ℝ) :
    Smooth μ (d::l) f c =
      (Smooth μ l f c ∧ Smooth μ l (move d f) c ∧ Smooth μ l (diff d f) (weight d*c)) := rfl

theorem Smooth.nonneg (h : Smooth μ l f a) : 0 ≤ a := by
  induction l with
  | nil => exact Thin.nonneg h
  | cons d l ih => rw [smooth_cons] at h; exact ih h.1

theorem Smooth.mono (h : Smooth μ l f a) (he : a ≤ b) : Smooth μ l f b := by
  induction l generalizing f a b with
  | nil => exact Thin.mono h he
  | cons d l ih =>
    rw [smooth_cons] at h ⊢
    exact ⟨ih h.1 he,ih h.2.1 he,ih h.2.2 (mul_le_mul_of_nonneg_left he (wpos d))⟩

theorem Smooth.const {A : Mat L} (h : Thin μ A a) (l : List Point) :
    Smooth μ l (fun _ => A) a := by
  induction l generalizing A a with
  | nil => exact h
  | cons d l ih =>
    rw [smooth_cons]
    have eq : diff d (fun _ => A) = fun _ => 0 := funext fun _ => sub_self _
    rw [eq]
    exact ⟨ih h,ih h,ih (.zero _ _ (mul_nonneg (wpos d) h.nonneg))⟩

theorem Smooth.add (h : Smooth μ l f a) (k : Smooth μ l g b) :
    Smooth μ l (f+g) (a+b) := by
  induction l generalizing f g a b with
  | nil => exact Thin.add h k
  | cons d l ih =>
    rw [smooth_cons] at h k ⊢
    have e : diff d (f+g) = diff d f + diff d g := by
      change (move d f + move d g) - _ = _
      rw [add_sub_add_comm]; rfl
    rw [e,mul_add]
    exact ⟨ih h.1 k.1,ih h.2.1 k.2.1,ih h.2.2 k.2.2⟩

theorem Smooth.scale (h : Smooth μ l f a) (b : ℝ) : Smooth μ l (b • f) (|b| * a) := by
  induction l generalizing f a with
  | nil => exact Thin.scale h b
  | cons d l ih =>
    rw [smooth_cons] at h ⊢
    have e : diff d (b • f) = b • diff d f := by rw [diff,diff,smul_sub]; rfl
    rw [e,mul_left_comm (weight d)]
    exact ⟨ih h.1,ih h.2.1,ih h.2.2⟩

theorem Smooth.adjoint (h : Smooth μ l f a) : Smooth μ l (star f) a := by
  induction l generalizing f a with
  | nil => exact Thin.adjoint h
  | cons d l ih =>
    rw [smooth_cons] at h ⊢
    have e : diff d (star f) = star (diff d f) := by rw [diff,diff,star_sub]; rfl
    rw [e]
    exact ⟨ih h.1,ih h.2.1,ih h.2.2⟩

theorem Smooth.mul (h : Smooth μ l f a) (k : Smooth μ l g b) :
    Smooth μ l (f*g) (2^l.length*a*b) := by
  induction l generalizing f g a b with
  | nil => rw [List.length_nil,pow_zero,one_mul]; exact Thin.mul h k
  | cons d l ih =>
    have ha := h.nonneg
    have hb := k.nonneg
    rw [smooth_cons] at h k ⊢
    have e : diff d (f*g) = move d f * diff d g + diff d f * g := by
      change move d f * move d g - f*g = _
      rw [diff,diff,mul_sub,sub_mul]; abel
    rw [e,List.length_cons,pow_succ]
    have h₁ : (2:ℝ)^l.length*a*b ≤ 2^l.length*2*a*b := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by norm_num)
    exact ⟨(ih h.1 k.1).mono h₁,(ih h.2.1 k.2.1).mono h₁,
      ((ih h.2.1 k.2.2).add (ih h.2.2 k.1)).mono (le_of_eq (by ring))⟩

end Differences
namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

theorem Smooth.sum {ι : Type} {s : Finset ι} {F : ι → Point → Mat L} {A : ι → ℝ}
    (h : ∀ i ∈ s, Smooth μ l (F i) (A i)) :
    Smooth μ l (∑ i ∈ s, F i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact Smooth.const (Thin.zero _ _ le_rfl) _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Smooth.limit {F : ℕ → Point → Mat L}
    (h : ∀ n, Smooth μ l (F n) a)
    (ht : Corners l (fun p => Tendsto (fun n => F n p) atTop (𝓝 (f p)))) :
    Smooth μ l f a := by
  induction l generalizing f F a with
  | nil => exact Budget.of_tendsto h ht
  | cons d l ih =>
    rw [corners_cons] at ht
    simp only [smooth_cons] at h
    rw [smooth_cons]
    refine ⟨ih (fun n => (h n).1) ht.1,ih (F := fun n => move d (F n))
      (fun n => (h n).2.1) ht.2,?_⟩
    exact ih (F := fun n => diff d (F n)) (fun n => (h n).2.2)
      ((ht.2.pair ht.1).imp (fun _ e => e.1.sub e.2))

theorem move_pow (d : Point) (f : Point → Mat L) (n : ℕ) : move d (f^n) = (move d f)^n :=
  funext fun _ => rfl

theorem telescope {A : Type} [Ring A] (x y : A) (n : ℕ) :
    x^n - y^n = ∑ k ∈ Finset.range n, (x^k * (x-y)) * y^(n-1-k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,show n+1-1-n = 0 by omega,pow_zero,mul_one]
    have h : (∑ k ∈ Finset.range n, x^k*(x-y)*y^(n+1-1-k)) = (x^n-y^n)*y := by
      rw [ih,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [mul_assoc _ (y^_),← pow_succ,show n-1-k+1 = n+1-1-k by omega]
    rw [h,pow_succ,pow_succ,sub_mul,mul_sub]
    abel

theorem diff_pow (d : Point) (f : Point → Mat L) (n : ℕ) :
    diff d (f^n) = ∑ k ∈ Finset.range n,
      ((move d f)^k * diff d f) * f^(n-1-k) := by
  rw [diff,move_pow]
  exact telescope _ _ _

end Differences
namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

theorem conv_price (hr : 0 < r) (ht : r < t) (n : ℕ) :
    (∑ k ∈ Finset.range n, r^k*r^(n-1-k)) ≤ ((1-r/t)⁻¹/t)*t^n := by
  have hp := hr.trans ht
  have h := hasSum_geometric_of_lt_one (show 0 ≤ r/t by positivity)
    ((div_lt_one hp).mpr ht)
  have he : (∑ k ∈ Finset.range n, (r/t)^k) ≤ (1-r/t)⁻¹ :=
    h.tsum_eq ▸ h.summable.sum_le_tsum _ (fun _ _ => by positivity)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ t^n/t))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have := Finset.mem_range.mp hk
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht.le (n-1-k))
    (pow_nonneg hr.le k)).trans_eq
  rw [div_pow,div_mul_div_comm,eq_div_iff (by positivity),mul_assoc,← pow_succ,
    ← pow_add,show n-1-k+(k+1) = n by omega]

def factor (m : ℕ) (B C r t : ℝ) :=
  2^m*(2^m*C*B)*C*((1-r/t)⁻¹/t)

theorem Smooth.difference (h : ∀ n : ℕ, Smooth μ l (f^n) (C*r^n))
    (k : ∀ n : ℕ, Smooth μ l ((move d f)^n) (C*r^n))
    (u : Smooth μ l (diff d f) (weight d*B))
    (hr : 0 < r) (ht : r < t) (hb : 0 ≤ B) (hc : 0 ≤ C) (n : ℕ) :
    Smooth μ l (diff d (f^n)) (weight d*(factor l.length B C r t*t^n)) := by
  rw [diff_pow]
  let M := weight d * (2^l.length * (2^l.length*C*B)*C)
  have hp : 0 ≤ M := by have := wpos d; unfold M; positivity
  have he (i : ℕ) : Smooth μ l ((move d f)^i*diff d f * f^(n-1-i))
      (M * (r^i*r^(n-1-i))) :=
    (((k i).mul u).mul (h _)).mono (le_of_eq (by unfold M; ring))
  apply (Smooth.sum (s := Finset.range n) (fun i _ => he i)).mono
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (conv_price hr ht n) hp).trans_eq
  unfold M factor
  ring

theorem fast_smooth (hs : Speed μ C r) (hb : 0 ≤ B) (m : ℕ) :
    ∃ K t, Speed μ K t ∧ ∀ (L : ℕ) [NeZero L] (l : List Point)
      (f : Point → Mat L), l.length = m → Smooth μ l f B →
      Corners l (fun p => Fast μ C r (f p)) →
        ∀ n : ℕ, Smooth μ l (f^n) (K*t^n) := by
  induction m with
  | zero =>
    refine ⟨C,r,hs,?_⟩
    intro L _ l f hl _ hf n
    rw [List.length_eq_zero_iff.mp hl] at hf ⊢
    exact (show Fast μ C r (f 0) from hf) n
  | succ m ih =>
    obtain ⟨K,t,hk,h⟩ := ih
    obtain ⟨s,ht,hu⟩ := exists_between hk.right
    let M := max K (factor m B K t s)
    have he : K ≤ M := le_max_left _ _
    have ht' := hk.left
    have hm := hk.cpos
    refine ⟨M,s,⟨hk.pos,hk.bound.trans he,ht'.trans ht,hu⟩,?_⟩
    intro L _ l f hl hf hp n
    cases l with
    | nil => simp at hl
    | cons d l =>
      have hl' := Nat.succ.inj hl
      rw [smooth_cons] at hf ⊢
      rw [corners_cons] at hp
      have h₁ := h L l f hl' hf.1 hp.1
      have h₂ := h L l (move d f) hl' hf.2.1 hp.2
      have h₃ : K*t^n ≤ M*s^n := by gcongr
      rw [move_pow]
      refine ⟨(h₁ n).mono h₃,(h₂ n).mono h₃,
        (Smooth.difference h₁ h₂ hf.2.2 ht' ht hb hm.le n).mono ?_⟩
      rw [hl']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..)
        (pow_nonneg (ht'.trans ht).le _)) (wpos d)

end Differences

end Differences

section SmoothRoot

namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

def core (L : ℕ) (p : Point) := coupling L p.1 p.2

theorem smooth_linear (L : ℕ) [NeZero L] (hr : ρ < 1)
    (p : Point) (h : Corners l (fun q => weight (p+q) ≤ ρ)) (μ : ℝ) :
    Smooth μ l (move p (core L)) (boxCost 1 μ * 2) := by
  induction l generalizing p with
  | nil =>
    rw [corners_nil,add_zero] at h
    rw [smooth_nil,move,add_zero]
    exact coupling_thin L μ h hr
  | cons d l ih =>
    rw [corners_cons] at h
    rw [smooth_cons]
    have hm : move d (move p (core L)) = move (p+d) (core L) :=
      funext fun q => congrArg _ (add_assoc _ _ _).symm
    have hh : diff d (move p (core L)) = fun _ => core L d - 1 := by
      funext q
      simp only [diff,move,core,Pi.sub_apply,coupling,Prod.fst_add,Prod.snd_add,
        Complex.ofReal_add,add_smul]
      abel
    rw [hm,hh]
    refine ⟨ih p h.1,ih (p+d) (h.2.imp ?_),Smooth.const ?_ _⟩
    · intro q
      unfold move
      rw [add_assoc]
      exact id
    apply (((coupling_travel L d.1 d.2).sub (Travel.one L 1)).thin μ
      (show ‖core L d - 1‖ ≤ weight d from
        (pi_norm_le_iff_of_nonneg (wpos _)).mpr (fun _ => coupling_norm _ _ _))).mono
    rw [mul_comm (weight d),mul_assoc]
    have hp : 0 ≤ boxCost 1 μ := by unfold boxCost; positivity
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (wpos _) (by norm_num)) hp

def price (μ : ℝ) := boxCost 1 μ * 2
def kernel (L : ℕ) [NeZero L] (p : Point) := D L p.1 p.2
def gramPrice (μ : ℝ) (m : ℕ) := 2^m * price μ * price μ
def priceD (μ : ℝ) (m : ℕ) := 1 + |-(1/4:ℝ)| * gramPrice μ m

theorem priceD_pos (μ : ℝ) (m : ℕ) : 0 < priceD μ m := by
  unfold priceD gramPrice price boxCost; positivity

theorem smooth_core (L : ℕ) [NeZero L] (hr : ρ < 1)
    (h : Corners l (fun p => weight p ≤ ρ)) (μ : ℝ) : Smooth μ l (core L) (price μ) := by
  have he := smooth_linear L hr (l := l) 0 (by simpa) μ
  rw [show move 0 (core L) = core L by funext p; simp [move]] at he
  exact he

theorem smooth_kernel (L : ℕ) [NeZero L] (hr : ρ < 1)
    (h : Corners l (fun p => weight p ≤ ρ)) (μ : ℝ) :
    Smooth μ l (kernel L) (priceD μ l.length) := by
  have hc := smooth_core L hr h μ
  have he := (Smooth.const (Thin.one L μ) l).add ((hc.adjoint.mul hc).scale (-(1/4:ℝ)))
  rw [show kernel L = (fun _ => 1) + (-(1/4:ℝ)) • (star (core L) * core L) by
    funext p g
    rw [neg_smul]
    exact sub_eq_add_neg _ _]
  exact he

end Differences
namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

open Polar

def invArg (L : ℕ) [NeZero L] (p : Point) := R L p.1 p.2
def rad (L : ℕ) [NeZero L] (p : Point) := modulus L p.1 p.2

theorem smooth_inv (hs : Speed μ C r) (h : ∀ n : ℕ, Smooth μ l ((kernel L)^n) (C*r^n))
    (hr : ρ < 1) (hc : Corners l (fun p => weight p ≤ ρ)) :
    Smooth μ l (invArg L) (C*(1-r)⁻¹) := by
  let F (n : ℕ) : Point → Mat L := ∑ k ∈ Finset.range n, (coeff k / 2) • (kernel L)^k
  have hh (n : ℕ) : Smooth μ l (F n) (C*(1-r)⁻¹) := by
    have hp := hs.cpos
    have hq := hs.left
    have he (k : ℕ) : Smooth μ l ((coeff k/2) • (kernel L)^k) (C*r^k) := by
      apply ((h k).scale _).mono
      exact mul_le_of_le_one_left (by positivity)
        (abs_le.mpr (by constructor <;> linarith [coeff_bound k]))
    apply (Smooth.sum (s := Finset.range n) (fun i _ => he i)).mono
    rw [← Finset.mul_sum]
    have hd := hasSum_geometric_of_lt_one hq.le hs.right
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact hd.tsum_eq ▸ hd.summable.sum_le_tsum _ (fun _ _ => by positivity)
  apply Smooth.limit hh
  apply hc.imp
  intro p ht
  have eq : (fun n => F n p) = invCut L p.1 p.2 := by
    funext n
    simp only [F,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,kernel,invCut]
  rw [eq]
  exact invCut_limit _ ht hr

theorem smooth_rad (h₀ : 0 ≤ ρ) (hr : ρ < 1) (m : ℕ) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : List Point), l.length = m →
      Corners l (fun p => weight p ≤ ρ) → Smooth μ l (rad L) C := by
  obtain ⟨μ,C,r,hs,hD⟩ := defect_fast h₀ hr
  obtain ⟨K,t,ht,hk⟩ := fast_smooth hs (priceD_pos μ m).le m
  let M := 2^m*gramPrice μ m*(K*(1-t)⁻¹)
  refine ⟨μ,M,hs.pos,?_,?_⟩
  · have := ht.cpos
    have := sub_pos.mpr ht.right
    unfold M gramPrice price boxCost
    positivity
  intro L _ l hl hc
  have hd := smooth_kernel L hr hc μ
  rw [hl] at hd
  have he := hk L l _ hl hd (hc.imp (fun p h => hD L _ _ h))
  have hi := smooth_inv ht he hr hc
  have hm := smooth_core L hr hc μ
  have hh := (hm.adjoint.mul hm).mul hi
  rw [hl] at hh
  exact Smooth.limit (F := fun _ : ℕ => star (core L) * core L * invArg L)
    (fun _ => hh) (hc.imp (by
      intro p hp
      have hb := (coupling_norm (L := L) · p.1 p.2)
      suffices (star (core L) * core L * invArg L) p = rad L p by
        rw [this]
        exact tendsto_const_nhds
      funext g
      change star (core L p g) * core L p g * invr (core L p g) = root (core L p g)
      rw [core,← root_gram,mul_assoc,mul_eq_one_comm.mp (invr_root ((hb g).trans hp) hr),mul_one]))

end Differences
namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

def stencil (x y : ℝ) : List Point := [(x,0),(-x,0),(0,y),(0,-y)]

theorem inside (h : |x|+|y| ≤ ρ) : Corners (stencil x y) (fun p => weight p ≤ ρ) := by
  simp [stencil,corners_cons,corners_nil,move,weight,abs_neg]
  repeat' constructor
  all_goals linarith [abs_nonneg x,abs_nonneg y]

def mixed {E : Type} [Sub E] (f : Point → E) (x y : ℝ) :=
  diff (0,-y) (diff (0,y) (diff (-x,0) (diff (x,0) f))) 0

def plane {E : Type} [AddCommGroup E] (f : Point → E) (x y : ℝ) :=
  f (x,y) + f (x,-y) + f (-x,y) + f (-x,-y)

theorem mixed_eq {E : Type} [AddCommGroup E] (f : Point → E) (x y : ℝ) :
    mixed f x y = plane f x y - plane f x 0 - plane f 0 y + plane f 0 0 := by
  simp [mixed,diff,move,plane]
  simp only [show f 0 = f (0,0) from rfl]
  abel

theorem mixed_map {E V : Type} [AddCommGroup E] [AddCommGroup V] (f : Point → E)
    (T : E →+ V) (x y : ℝ) :
    T (mixed f x y) = mixed (fun p => T (f p)) x y := by
  simp only [mixed,diff,move,Pi.sub_apply,map_sub]

theorem smooth_mixed (h : Smooth μ (stencil x y) f C) :
    Thin μ (mixed f x y) (x^2*y^2*C) := by
  simp only [stencil,smooth_cons,smooth_nil] at h
  have he := h.2.2.2.2.2.2.2.2
  simpa only [mixed,weight,abs_zero,zero_add,add_zero,abs_neg,← mul_assoc,← sq,sq_abs,
    ← mul_pow,mul_comm y x] using he

theorem mixed_thin (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧ ∀ (L : ℕ) [NeZero L] (x y : ℝ),
      |x|+|y| ≤ ρ → Thin μ (mixed (rad L) x y) (x^2*y^2*C) := by
  obtain ⟨μ,C,hm,hc,h⟩ := smooth_rad h₀ hr 4
  exact ⟨μ,C,hm,hc,fun L _ x y ht => smooth_mixed (h L _ rfl (inside ht))⟩

end Differences

end SmoothRoot

section FluxTrace

namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

open Winding FluxBound Kitaev.Flow

theorem flat_x (h : |x| < 1) (g : Gauge L) : averaged x 0 g = baseline L x 0 := by
  have he := flat_exact (shift_unit false g) (Submonoid.one_mem (unitary _))
    (show |x|+|(0:ℝ)| < 1 by simpa) (Commute.one_right _)
  simpa [averaged,baseline,twistEnergy] using he

theorem flat_y (h : |y| < 1) (g : Gauge L) : averaged 0 y g = baseline L 0 y := by
  have he := flat_exact (Submonoid.one_mem (unitary _)) (shift_unit true g)
    (show |(0:ℝ)|+|y| < 1 by simpa) (Commute.one_left _)
  simpa [averaged,baseline,twistEnergy] using he

def energy (g : Gauge L) (p : Point) := actual p.1 p.2 g

theorem signs_bound (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) (hL : 6 ≤ L)
    {a b : ℝ} (ha : a = x ∨ a = -x) (hb : b = y ∨ b = -y) (g : Gauge L) :
    |actual a b g - averaged x y g| ≤ 8*volumeTail (exponent ρ) L := by
  obtain ⟨w,z,hw,hz,he⟩ : ∃ w z : ℂ, ‖w‖ = 1 ∧ ‖z‖ = 1 ∧
      twisted x y g w z = coupling L a b g := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ⟨1,1,by simp,by simp,by simp [twisted,coupling,Complex.coe_smul,add_right_comm]⟩
    · exact ⟨-1,1,by simp,by simp,by simp [twisted,coupling,Complex.coe_smul,add_right_comm]⟩
    · exact ⟨1,-1,by simp,by simp,by simp [twisted,coupling,Complex.coe_smul,add_right_comm]⟩
    exact ⟨-1,-1,by simp,by simp,by simp [twisted,coupling,Complex.coe_smul,add_right_comm]⟩
  have h₁ := twist_error ht hr (n := L/4) (by omega) g hw hz
  rw [he] at h₁
  have h₂ := averaged_error ht hr (n := L/4) (by omega) g
  apply (abs_sub_le _ (actual x y g) _).trans
  rw [abs_sub_comm (actual x y g)]
  apply (add_le_add h₁ h₂).trans
  have h₀ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht
  unfold volumeTail
  linarith only [mul_le_mul_of_nonneg_left (tail_exp h₀ hr L) (sq_nonneg (L:ℝ))]

theorem plane_energy (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) (hL : 6 ≤ L) (g : Gauge L) :
    |plane (energy g) x y - 4*averaged x y g| ≤ 32*volumeTail (exponent ρ) L := by
  have h₁ := abs_le.mp (signs_bound ht hr hL (.inl rfl) (.inl rfl) g)
  have h₂ := abs_le.mp (signs_bound ht hr hL (.inl rfl) (.inr rfl) g)
  have h₃ := abs_le.mp (signs_bound ht hr hL (.inr rfl) (.inl rfl) g)
  have h₄ := abs_le.mp (signs_bound ht hr hL (.inr rfl) (.inr rfl) g)
  simp only [plane,energy]
  rw [abs_le]
  constructor <;> linarith

end Differences
namespace Differences
open Paths Filter Topology
variable {L : ℕ} [NeZero L] {μ a b r t B C x y ρ : ℝ}
  {f g : (ℝ × ℝ) → Mat L} {l : List (ℝ × ℝ)} {d : ℝ × ℝ}

open Winding Kitaev.Flow

def offset (L : ℕ) [NeZero L] (x y : ℝ) :=
  baseline L x y - baseline L x 0 - baseline L 0 y + baseline L 0 0

theorem centered_energy (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) (hL : 6 ≤ L) (g : Gauge L) :
    |offset L x y + (-1/4:ℝ) * mixed (energy g) x y - (baseline L x y - averaged x y g)| ≤
      32*volumeTail (exponent ρ) L := by
  have hx : |x| ≤ ρ := by linarith [abs_nonneg y]
  have hy : |y| ≤ ρ := by linarith [abs_nonneg x]
  have h₁ := plane_energy ht hr hL g
  have h₂ := plane_energy (by simpa : |x|+|(0:ℝ)| ≤ ρ) hr hL g
  have h₃ := plane_energy (by simpa : |(0:ℝ)|+|y| ≤ ρ) hr hL g
  have h₄ := plane_energy (by rw [abs_zero]; linarith [abs_nonneg x] :
    |(0:ℝ)|+|(0:ℝ)| ≤ ρ) hr hL g
  rw [flat_x (hx.trans_lt hr)] at h₂
  rw [flat_y (hy.trans_lt hr)] at h₃
  rw [flat_x (by norm_num : |(0:ℝ)| < 1)] at h₄
  rw [mixed_eq,offset]
  rw [abs_le] at *
  constructor <;> linarith

theorem trace_mixed (L : ℕ) [NeZero L] (x y : ℝ) :
    trace (rep L (mixed (rad L) x y)) = potential L (fun g => mixed (energy g) x y) := by
  rw [rep_trace]
  change Z _ = Z _
  congr 1
  funext g
  simp only [mixed_eq,plane,Pi.sub_apply,Pi.add_apply,trace_sub,trace_add,rad,modulus,
    Polar.trace_root,energy,actual,Complex.ofReal_add,Complex.ofReal_sub]

def component (A : Obs L) := (-1/4:ℝ) • herm A

def compress (M : Mat L) := component (trace (rep L M))

theorem surface (ht : |x|+|y| ≤ ρ) (hr : ρ < 1) (hL : 6 ≤ L) :
    ‖offset L x y • (1 : Obs L) + compress (mixed (rad L) x y) - fluxTerm L x y‖ ≤
      32*volumeTail (exponent ρ) L := by
  rw [compress,component,trace_mixed,herm_eq (pot_herm _),← pot_const,
    ← map_smul,← map_add,fluxTerm,← map_sub]
  exact pot_norm (mul_nonneg (by norm_num) (volumeTail_pos ..)) (centered_energy ht hr hL)

end Differences

end FluxTrace

section CutPotential

namespace Flow
open Estimates Filter Topology
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {A B P Q : Op d} {S : Finset (Cell L)} {n : ℕ}
  {a b c u μ : ℝ}

theorem energy_le (P A : Op d) : |energy P A| ≤ ‖A‖ := by
  by_cases he : P = 0
  · simp [energy,he]
  have hp := norm_pos_iff.mpr he
  have hh : ‖reader P‖ = ‖P‖⁻¹ := by
    rw [reader,dite_eq_right he,norm_smul,
      (exists_dual_vector ℝ P (norm_ne_zero_iff.mpr he)).choose_spec.1,mul_one,
      Real.norm_of_nonneg (by positivity)]
  rw [← Real.norm_eq_abs]
  apply ((reader P).le_opNorm _).trans
  rw [hh,inv_mul_le_iff₀ hp,mul_comm]
  exact norm_mul_le _ _

def adjust (P A : Op d) := A - energy P A • (1 : Op d)

theorem adjust_add (P A B : Op d) : adjust P (A+B) = adjust P A + adjust P B := by
  rw [adjust,adjust,adjust,energy_add,add_smul,add_sub_add_comm]

theorem adjust_cont (P : Op d) : Continuous (adjust P) :=
  continuous_id.sub ((continuous_energy P).smul continuous_const)

theorem adjust_norm (P A : Op d) : ‖adjust P A‖ ≤ 2*‖A‖ := by
  rw [adjust,two_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (IsStarProjection.norm_le _ (.one _))).trans
    (energy_le ..)

theorem adjust_error {c : ℝ} (hp : P ≠ 0) (hz : B * P = 0)
    (he : ‖c • (1 : Op d) + A - B‖ ≤ a) : ‖adjust P A - B‖ ≤ 2*a := by
  have hh := (adjust_norm P _).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  have ht : energy P (c • 1 + A - B) = c + energy P A := by
    rw [energy,sub_mul,hz,sub_zero]
    change energy P (c • 1 + A) = _
    rw [energy_add,energy_apply (by rw [Matrix.smul_mul,one_mul]) hp]
  rw [adjust,ht,add_smul] at hh
  convert hh using 2
  rw [adjust]; abel

theorem Central.adjusted (h : Central F A) (ha : A.IsHermitian) (hs : Scalar F)
    (hl : F.low = true) (hm : A ∈ F.net.reg S) (hv : Size F.net.D S n)
    (hn : Short F n) : Potential F (adjust F.P A) := by
  have hc := h _ F.loop_P
  obtain ⟨z,hz⟩ := hs hl _ _ _ hv hn.wide hm
  rw [hc.symm.eq,mul_assoc,F.p_proj.isIdempotentElem.eq] at hz
  have he := energy_self hz ha
  refine ⟨fun X k => (h X k).sub_left ((Commute.one_left _).smul_left _),
    ha.sub (isHermitian_one.smul (star_trivial _)),?_,hl⟩
  exact ⟨by rw [adjust,sub_mul,Matrix.smul_mul,one_mul,he,sub_self],
    by rw [adjust,mul_sub,hc.symm.eq,Matrix.mul_smul,mul_one,he,sub_self]⟩

theorem diagonal_bounds (F : Tests L d) : Bounds (DiagonalCost F) := by
  apply list_bounds
  rintro S n X u ⟨hs,hx,h⟩ _ r hr
  exact ⟨hs,hx.scale hr,fun i => ⟨fun Y hy => ((h i).central Y hy).smul_left r,
    (h i).herm.smul (star_trivial r),⟨by rw [Pi.smul_apply,Matrix.smul_mul,
      (h i).vac.1,smul_zero],by rw [Pi.smul_apply,Matrix.mul_smul,(h i).vac.2,smul_zero]⟩,
    (h i).active⟩⟩

theorem DiagonalCost.herm (h : DiagonalCost F μ A a) : A.IsHermitian := by
  apply Budget.imply h (fun Y => star Y = Y) (star_zero _)
    (fun _ _ x y => by rw [star_add,x,y])
  · intro f A he ht
    exact tendsto_nhds_unique (ht.star.congr he) ht
  rintro _ _ ⟨_,_,_,_,_,_,⟨_,_,h⟩,_,rfl,_⟩
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).herm.star_eq

end Flow
namespace Flow
open Real

def factor (p : ℕ) (μ : ℝ) := p.factorial / μ^p * exp (2*μ)

theorem factor_pos (p : ℕ) {μ : ℝ} (h : 0 < μ) : 0 < factor p μ := by
  have := Nat.factorial_pos p
  unfold factor; positivity

theorem price_bound {μ u : ℝ} (p n : ℕ) (hm : 0 < μ) (hu : 0 ≤ u) :
    price p μ (n+1) u ≤ factor p μ * (exp (2*μ*n) * u) := by
  have h : ((n:ℝ)+1)^p ≤ p.factorial / μ^p * exp (μ*((n:ℝ)+1)) := by
    have h := pow_div_factorial_le_exp (μ*((n:ℝ)+1)) (by positivity) p
    have hh := Nat.factorial_pos p
    rw [mul_pow,div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rwa [mul_comm, mul_comm (p.factorial:ℝ)]
  rw [price,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (exp_pos _).le) hu).trans_eq
  rw [factor,mul_assoc _ (exp _) (exp _),← exp_add,
    ← mul_assoc _ (exp _) u,mul_assoc _ (exp _) (exp _),← exp_add]
  congr 3
  ring

variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {n : ℕ} {μ a c : ℝ}

theorem long_bound (ht : ¬ Short F (n+1)) (hm : 0 < μ)
    (ha : 0 ≤ a) (hc : exp (μ*n)*a ≤ c) :
    (L:ℝ)^2 * a ≤ exp μ * volumeTail (finalRate F.net.D μ) L * c := by
  have hd := F.net.pos
  have h : (L:ℝ) ≤ 100*(F.net.D:ℝ)*((n:ℝ)+1) := by
    exact_mod_cast (le_of_not_gt ht : L ≤ 100*F.net.D*(n+1))
  have he : finalRate F.net.D μ*L ≤ μ*((n:ℝ)+1) := by
    rw [finalRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h hm.le]
  unfold volumeTail
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity))
  have hp := one_le_exp (by linarith : 0 ≤ μ + -finalRate F.net.D μ * L + μ*n)
  rw [exp_add,exp_add] at hp
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ (L:ℝ)^2*a) hp).trans_eq (by ring)

end Flow
/-! ## Short central interactions with zero vacuum energy -/

namespace Flow
open Paths Estimates Real
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {f : Obs L →⋆ₐ[ℂ] Op d} {A : Op d} {M : Mat L}
  {S : Finset (Cell L)} {n : ℕ} {q : Cell L} {a x y ρ u μ γ : ℝ}

structure Placement (F : Tests L d) (f : Obs L →⋆ₐ[ℂ] Op d) : Prop where
  low : F.low = true
  scalar : Scalar F
  loop : ∀ j, f (loopCheck j) = F.loop j
  face : ∀ i, f (W i) = F.face i
  mem : ∀ {S A}, On S A → f A ∈ F.net.reg S
  nonzero : F.P ≠ 0

theorem _root_.Kitaev.map_real {d e : Type} [Fintype d] [Fintype e] [DecidableEq d]
    [DecidableEq e] (f : Op d →⋆ₐ[ℂ] Op e) (a : ℝ) (A : Op d) :
    f (a • A) = a • f A := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem _root_.Kitaev.map_herm {d e : Type} [Fintype d] [Fintype e] [DecidableEq d]
    [DecidableEq e] (f : Op d →⋆ₐ[ℂ] Op e) {A : Op d} (h : A.IsHermitian) :
    (f A).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (h.isSelfAdjoint.map f)

theorem _root_.Kitaev.map_stab {d e : Type} [Fintype d] [Fintype e] [DecidableEq d]
    [DecidableEq e] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Op d →⋆ₐ[ℂ] Op e) (X : ι → Op d) (v : (ι → Bool) → ℂ) :
    f (center X v) = center (f ∘ X) v := by
  simp only [center,joint,vacuum,word,map_sum,map_smul,map_list_prod,List.map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Function.comp_def,accept,signed]

theorem Placement.central (h : Placement F f) (v : Gauge L → ℂ) : Central F (f (Z v)) := by
  rw [Z,map_stab]
  exact fun X hx => (center_commute _ fun i => by
    rw [Function.comp_apply,h.loop]; exact (hx i).symm).symm

theorem Central.star (h : Central F A) : Central F (star A) := by
  intro X hx
  exact Commute.star_left (h _ fun i => Commute.star_right (by
    rw [(F.cycles.reflect i).herm.star_eq]; exact hx i))

theorem Central.adjust_mem (h : A ∈ F.net.reg S) :
    adjust F.P A ∈ F.net.reg S :=
  sub_mem h (mem_real _ (one_mem _) _)

def portion (F : Tests L d) (f : Obs L →⋆ₐ[ℂ] Op d) (M : Mat L) : Family L d :=
  fun i => adjust F.P (f (Differences.component (rep L M i i)))

theorem portion_norm (F : Tests L d) (f : Obs L →⋆ₐ[ℂ] Op d) (M : Mat L) :
    SmallNorm (portion F f M) ‖M‖ := by
  intro i
  apply (adjust_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le _ _)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Differences.component,norm_smul,Real.norm_eq_abs]
  norm_num
  linarith [herm_norm (rep L M i i),rep_entry M i i,norm_nonneg M]

theorem Placement.term (h : Placement F f) (ht : Strip M n S q) (hn : Short F (n+1)) :
    Supported F.net S (portion F f M) ∧ FluxList F S (n+1) (portion F f M) ‖M‖ := by
  have hs := Size.of_shape F.net.pos ht.shape ⟨0,ht.start⟩
  have hon (i : Cell L) : On (moveBy i S) (rep L M i i) := by
    by_cases he : q = 0
    · simpa [he] using ht.inside i
    rw [rep_apply,show (fun g => M g i i) = fun _ => 0 from funext
      (ht.off i i (by simpa using he)),block_const,zero_smul]
    exact On.zero _
  have hm (i : Cell L) : f (Differences.component (rep L M i i)) ∈ F.net.reg (moveBy i S) :=
    h.mem (((hon i).add (hon i).adjoint).smul _ |>.smul _)
  refine ⟨fun i => Central.adjust_mem (hm i),hn,portion_norm _ _ _,fun i => ?_⟩
  have hc : Central F (f (rep L M i i)) := by
    rw [rep_apply,block_diag]
    exact h.central _
  have hc' : Central F (f (Differences.component (rep L M i i))) := by
    rw [Differences.component,herm,map_real,map_real,map_add,map_star]
    exact fun X hx => (((hc X hx).add_left (hc.star X hx)).smul_left _).smul_left _
  exact hc'.adjusted (map_herm _ ((herm_star _).smul (star_trivial _))) h.scalar h.low
    (hm i) (hs.move i) hn

end Flow
namespace Flow
open Paths Estimates Real
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {f : Obs L →⋆ₐ[ℂ] Op d} {A : Op d} {M : Mat L}
  {S : Finset (Cell L)} {n : ℕ} {q : Cell L} {a x y ρ u μ γ : ℝ}

def readout (F : Tests L d) (f : Obs L →⋆ₐ[ℂ] Op d) (M : Mat L) :=
  adjust F.P (f (Differences.compress M))

theorem readout_sum (F : Tests L d) (f : Obs L →⋆ₐ[ℂ] Op d) (M : Mat L) :
    readout F f M = ∑ i, portion F f M i := by
  simp only [readout,portion,Differences.compress,Differences.component,herm,trace,diag_apply,
    star_sum,← Finset.sum_add_distrib,Finset.smul_sum,map_sum,adjust,energy,Finset.sum_mul,
    Finset.sum_smul,Finset.sum_sub_distrib]

def decode (F : Tests L d) (f : Obs L →⋆ₐ[ℂ] Op d) : Mat L →ₗ[ℝ] Op d where
  toFun := readout F f
  map_add' M N := by
    rw [readout,readout,readout,Differences.compress,Differences.compress,Differences.compress,
      map_add,trace_add,Differences.component,Differences.component,Differences.component,
      herm,herm,herm,star_add,add_add_add_comm,smul_add,smul_add,map_add,adjust_add]
  map_smul' r M := by
    have he : rep L (r • M) = (r:ℂ) • rep L M := by rw [← Complex.coe_smul,map_smul]
    have ht : trace (rep L (r • M)) = r • trace (rep L M) := by
      rw [he,trace_smul,Complex.coe_smul]
    rw [readout,readout,Differences.compress,Differences.compress,ht,Differences.component,
      Differences.component,herm,herm,star_smul,star_trivial,← smul_add,
      smul_comm (1/2:ℝ) r,smul_comm (-1/4:ℝ) r,map_real,adjust,adjust,energy,energy,
      Matrix.smul_mul,map_smul (reader F.P),smul_eq_mul,smul_sub,RingHom.id_apply,smul_smul r]

theorem Placement.cut (h : Placement F f) (hm : 0 < μ) (hc : Thin (2*μ) M a) :
    ∃ Y, DiagonalCost F μ Y (factor 2 μ*a) ∧
      ‖readout F f M - Y‖ ≤ exp (2*μ) * volumeTail (finalRate F.net.D (2*μ)) L * a := by
  have hp := factor_pos 2 hm
  let C := exp (2*μ) * volumeTail (finalRate F.net.D (2*μ)) L
  have hn : 0 ≤ C := mul_nonneg (exp_pos _).le (volumeTail_pos ..)
  have hk := (liftCone (normCone d) (show ControlledCost (fun X : Op d => fun u => ‖X‖ ≤ u)
    from ⟨1,zero_le_one,by simp⟩) ((diagonal_bounds F).cone μ)
    continuous_id (fun _ _ => rfl) hn hp.le).map
    (decode F f).continuous_of_finiteDimensional (map_add _) zero_le_one
  obtain ⟨E,he,hy⟩ := hk.of_atoms hc (by
    rintro A b ⟨n,S,q,hs,hc⟩ hb
    rw [one_mul]
    change ∃ E, ‖E‖ ≤ C*b ∧ DiagonalCost F μ (readout F f A - E) (factor 2 μ*b)
    rw [readout_sum]
    by_cases ht : Short F (n+1)
    · obtain ⟨hy,hp⟩ := h.term hs ht
      refine ⟨0,by rw [norm_zero]; positivity,?_⟩
      rw [sub_zero]
      exact Budget.mono (priced (Size.of_shape F.net.pos hs.shape ⟨0,hs.start⟩)
        hy hp (norm_nonneg _)) ((price_bound 2 n hm (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hc (factor_pos _ hm).le))
    exact ⟨_,(sum_estimate (portion_norm F f A)).trans
      (long_bound ht (by positivity) (norm_nonneg _) hc),
      by rw [sub_self]; exact Budget.zero_le (by positivity)⟩)
  rw [one_mul,id] at hy
  rw [one_mul] at he
  exact ⟨_,hy,by change ‖readout F f M - (readout F f M-E)‖ ≤ _; rwa [sub_sub_cancel]⟩

end Flow

end CutPotential

section FluxBounds

namespace Flow
open Paths Estimates Real
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {f : Obs L →⋆ₐ[ℂ] Op d} {A : Op d} {M : Mat L}
  {S : Finset (Cell L)} {n : ℕ} {q : Cell L} {a ρ u μ γ : ℝ}

open Winding
variable {K : Triple} {C α : ℝ}

theorem _root_.Kitaev.map_order {d e : Type} [Fintype d] [Fintype e] [DecidableEq d]
    [DecidableEq e] (f : Op d →⋆ₐ[ℂ] Op e) {A B : Op d} (h : A ≤ B) :
    f A ≤ f B := by
  rw [← sub_nonneg,← map_sub]
  obtain ⟨X,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
  rw [hx,map_mul,map_star]
  exact star_mul_self_nonneg _

theorem Placement.viol (h : Placement F f) : f (Kitaev.F L) = violations F := by
  simp only [Kitaev.F,violations,h.low,ite_true,map_sum,reject,accept,map_smul,
    map_add,map_neg,map_one,h.face]

theorem Placement.lower (h : Placement F f) (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) :
    tension (x K) (y K) • violations F ≤ f (fluxTerm L (x K) (y K)) := by
  rw [← h.viol,← map_real]
  exact map_order f (flux_lower hL (hk.2.2.trans_lt hr))

theorem Placement.vacuum (_h : Placement F f) (hcode : f (code L) * F.P = F.P)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) :
    f (fluxTerm L (x K) (y K)) * F.P = 0 := by
  rw [← hcode,← mul_assoc,← map_mul,flux_code hL (hk.2.2.trans_lt hr),map_zero,zero_mul]

theorem Placement.dominates (h : Placement F f) (hk : Region ρ K) (hr : ρ < 1)
    (hL : 2 ≤ L) (hh : A.IsHermitian)
    (hg : 2*γ*v K ≤ tension (x K) (y K))
    (he : ‖v K • A - f (fluxTerm L (x K) (y K))‖ ≤ γ*v K) : Dominates F γ A := by
  have hx := h.lower hk hr hL
  have hp : 0 ≤ violations F := by
    rw [violations,ite_eq_left h.low]
    exact Finset.sum_nonneg fun i _ => (F.ref.reflect i).defect.nonneg
  have ho := order_of_norm ((map_herm f (show (fluxTerm L (x K) (y K)).IsHermitian from pot_herm _)).sub (hh.smul (star_trivial (v K))))
    ((norm_sub_rev _ _).le.trans he)
  rw [sub_le_iff_le_add',mul_comm γ,← smul_smul,← smul_add] at ho
  have hh' := ((smul_le_smul_of_nonneg_right hg hp).trans hx).trans ho
  rw [mul_comm (2*γ),← smul_smul] at hh'
  exact le_of_smul_le_smul_left hh' hk.v_pos

theorem Placement.recover (h : Placement F f) (hcode : f (code L)*F.P = F.P)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) :
    ‖readout F f (Differences.mixed (Differences.rad L) (x K) (y K)) -
        f (fluxTerm L (x K) (y K))‖ ≤ 2*(32*volumeTail (exponent ρ) L) := by
  have ht := (NonUnitalStarAlgHom.norm_apply_le f _).trans
    (Differences.surface (L := L) hk.2.2 hr hL)
  rw [map_sub,map_add,map_real,map_one] at ht
  exact adjust_error h.nonzero (h.vacuum hcode hk hr (by omega)) ht

theorem Placement.short (h : Placement F f) (hcode : f (code L) * F.P = F.P)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L)
    (hm : 0 < μ) (hc : 0 < C)
    (ht : Thin (2*μ) (Differences.mixed (Differences.rad L) (x K) (y K))
      (x K^2*y K^2*C))
    (ha : α ≤ exponent ρ) (ha' : α ≤ finalRate F.net.D (2*μ)) :
    ∃ Y, DiagonalCost F μ Y (factor 2 μ*(8*C)) ∧
      ‖v K • Y - f (fluxTerm L (x K) (y K))‖ ≤ (exp (2*μ)*C+64)*volumeTail α L := by
  have hv := hk.v_pos
  obtain ⟨Y,hy,he⟩ := h.cut hm ht
  have he' : x K^2*y K^2*C = v K*(8*C) := by rw [v]; ring
  have hy' := (diagonal_bounds F).scale hy (inv_pos.mpr hv).le
  rw [he',mul_left_comm (factor _ _),← mul_assoc,inv_mul_cancel₀ hv.ne',one_mul] at hy'
  refine ⟨_,hy',?_⟩
  rw [smul_inv_smul₀ hv.ne']
  have hn := h.recover hcode hk hr hL
  rw [norm_sub_rev] at he
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply (add_le_add he hn).trans
  have hx : x K^2*y K^2*C ≤ C := by
    rw [he',← mul_assoc]
    exact mul_le_of_le_one_left hc.le (by linarith [Bridge.v_small hk hr])
  have hp := volumeTail_pos (finalRate F.net.D (2*μ)) L
  calc
    _ ≤ exp (2*μ)*volumeTail α L*C + 2*(32*volumeTail α L) := by
      have hs := volumeTail_le L ha'
      have hs' := volumeTail_le L ha
      have := volumeTail_pos α L
      gcongr
    _ = _ := by ring

end Flow

end FluxBounds

end Kitaev
