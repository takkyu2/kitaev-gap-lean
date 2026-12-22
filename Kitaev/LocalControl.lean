module

public import Kitaev.RotationBounds
public import Kitaev.Iteration

/-!
# Locality of the free rotation and of the vacuum projector

This module applies the sparse spin expansion to arbitrary fixed local observables and
shows that imposing a bounded neighborhood of checks around a cluster suffices to verify
the local vacuum condition.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section SpinSeries

/-! ## An exponential majorant for a commutator recursion -/

namespace Evolution
open Real

def weight (B : ℝ) (n : ℕ) := (n.factorial:ℝ)⁻¹ * B^n

theorem weight_sum (B : ℝ) : HasSum (weight B) (exp B) := by
  rw [exp_eq_exp_ℝ]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B

theorem weight_nonneg {B : ℝ} (hB : 0 ≤ B) (k : ℕ) : 0 ≤ weight B k := by
  unfold weight; positivity

theorem weight_scale (B : ℝ) (k : ℕ) : weight B k * 2^k = weight (2*B) k := by
  rw [weight,weight,mul_assoc,mul_comm (B^k),← mul_pow]

theorem weight_finite {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (∑ k ∈ Finset.range n, weight B k) ≤ exp B :=
  (weight_sum B).tsum_eq ▸ (weight_sum B).summable.sum_le_tsum _ (fun k _ => weight_nonneg hB k)

def major (T : ℝ) (n : ℕ) := (1+T) ^ min n ⌈T⌉₊

def cost (T : ℝ) (n : ℕ) := major T n * (1/2)^n

def total (T : ℝ) := 2 * (1+T)^⌈T⌉₊

theorem major_nonneg {T : ℝ} (ht : 0 ≤ T) (n : ℕ) : 0 ≤ major T n := by
  unfold major; positivity

theorem major_next {T : ℝ} (ht : 0 ≤ T) (n : ℕ) :
    T * major T n ≤ ((n:ℝ)+1) * major T (n+1) := by
  unfold major
  by_cases hn : n < ⌈T⌉₊
  · rw [min_eq_left hn.le, min_eq_left (show n+1 ≤ ⌈T⌉₊ from hn),pow_succ,mul_comm _ (1+T),
      ← mul_assoc]
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [min_eq_right (le_of_not_gt hn),min_eq_right (by omega : ⌈T⌉₊ ≤ n+1)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Nat.le_ceil T).trans (by exact_mod_cast (show ⌈T⌉₊ ≤ n+1 by omega))

theorem cost_series {T : ℝ} (ht : 0 ≤ T) :
    ∃ K : ℝ, HasSum (cost T) K ∧ K ≤ total T := by
  let B := (1+T)^⌈T⌉₊
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left B
  have he (n : ℕ) : cost T n ≤ B * (1/2)^n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1+T) (min_le_right _ _))
      (by positivity)
  have hp (n : ℕ) : 0 ≤ cost T n := mul_nonneg (major_nonneg ht _) (by positivity)
  have h := Summable.of_nonneg_of_le hp he hs.summable
  refine ⟨_,h.hasSum, (h.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq,total]
  unfold B
  exact le_of_eq (by ring)

theorem convolution {M D B T : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (he : T = 2*M*D*exp (2*B)) (n : ℕ) :
    ((n:ℝ)+1)⁻¹ * (∑ k ∈ Finset.range (n+1), M * (weight B k * D) * cost T (n-k)) ≤
      cost T (n+1) := by
  have ht : 0 ≤ T := by rw [he]; positivity
  let c := (1/2:ℝ)^(n+1)
  have hn := major_nonneg ht n
  have hc : 0 < c := by unfold c; positivity
  rw [inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), (2*M*D*major T n*c) * weight (2*B) k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hf : (1/2:ℝ)^(n-k) = 2*2^k * c := by
        rw [show c = (1/2:ℝ)^(n-k+k+1) by rw [Nat.sub_add_cancel hk'], pow_succ,pow_add,
          one_div,inv_pow,inv_pow]
        field_simp
      have hg : major T (n-k) ≤ major T n :=
        pow_le_pow_right₀ (by linarith : 1 ≤ 1+T) (min_le_min_right _ (Nat.sub_le _ _))
      rw [cost,hf,← weight_scale]
      have hw := weight_nonneg hb k
      calc
        _ ≤ M * (weight B k * D) * (major T n * (2*2^k*c)) := by gcongr
        _ = _ := by ring
    _ ≤ (2*M*D*major T n*c) * exp (2*B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_finite (by positivity) _) (by positivity)
    _ = (T * major T n) * c := by rw [he]; ring
    _ ≤ _ := by rw [cost,← mul_assoc]; exact mul_le_mul_of_nonneg_right (major_next ht n) hc.le

end Evolution

/-! ## Arbitrary-size quadratic rotations of a one-site spin

The cost M of each extra factor can be chosen arbitrarily before taking the
uniform bound. This permits a later expansion of each endpoint into modes.
-/
namespace Paths
open Evolution

section Chains
variable {L : ℕ} [NeZero L] {u : Cell L} {A B P : Obs L} {M a b μ : ℝ}

inductive Chain (u : Cell L) (P : Obs L) (μ M : ℝ) : Obs L → ℝ → Prop
  | base : Chain u P μ M P 1
  | scale {A : Obs L} {a : ℝ} (z : ℂ) (h : Chain u P μ M A a) : Chain u P μ M (z • A) (‖z‖*a)
  | step {A B : Obs L} {a b : ℝ} (h : arcCost u μ A a) (k : Chain u P μ M B b) :
      Chain u P μ M (A*B) (M*a*b)

theorem arc_nonneg (h : arcCost u μ A a) : 0 ≤ a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hh⟩ := h
  exact le_trans (by positivity) hh

theorem Chain.nonneg (h : Chain u P μ M A a) (hm : 0 ≤ M) : 0 ≤ a := by
  induction h with
  | base => exact zero_le_one
  | scale _ _ i => exact mul_nonneg (norm_nonneg _) i
  | step h _ i => exact mul_nonneg (mul_nonneg hm (arc_nonneg h)) i

theorem chain_mul (h : Budget (arcCost u μ) A a) (k : Budget (Chain u P μ M) B b)
    (hm : 0 ≤ M) : Budget (Chain u P μ M) (A*B) (M*a*b) :=
  h.bilinear k (· * ·) continuous_mul add_mul mul_add hm
    fun _ _ _ _ i j ha hb => .atom (.step i j) (mul_nonneg (mul_nonneg hm ha) hb)

theorem chain_scale (h : Budget (Chain u P μ M) A a) {v : ℝ} (hv : 0 ≤ v) :
    Budget (Chain u P μ M) (v • A) (v*a) := by
  have he := h.scale (v : ℂ) (fun _ _ hz _ => .scale _ hz)
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_of_nonneg hv] using he

theorem arc_smul (h : Budget (arcCost u μ) A a) {v : ℝ} (hv : 0 ≤ v) :
    Budget (arcCost u μ) (v • A) (v*a) := by
  rw [← Complex.coe_smul]
  have he : ‖(v:ℂ)‖ = v := by rw [Complex.norm_real,Real.norm_of_nonneg hv]
  refine (h.scale (v : ℂ) ?_).mono (by rw [he])
  rintro X c ⟨n,S,i,j,hS,hu,hi,hj,hx,ho,hc⟩ _
  refine ⟨_,_,_,_,hS,hu,hi,hj,hx.smul _,ho.smul _,?_⟩
  rw [norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

theorem arc_terms {V : Mat L} (hv : Thin μ V b) (h : Budget (arcCost u μ) A a) (n : ℕ) :
    Budget (arcCost u μ) (term (rotor L V) A n) (weight (8*b) n * a) := by
  have hp (n : ℕ) : Budget (arcCost u μ) ((ad (rotor L V) ^ n) A) ((8*b)^n * a) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [ad_succ,pow_succ',mul_assoc]
      exact hv.act ih
  rw [term,weight,mul_assoc]
  exact arc_smul (hp n) (by positivity)

theorem chain_terms {V : Mat L} (hv : Thin μ V b) (h : Budget (arcCost u μ) A a)
    (he : ⁅rotor L V,P⁆ = A*P) (hm : 0 ≤ M) (n : ℕ) :
    Budget (Chain u P μ M) (term (rotor L V) P n) (Evolution.cost (2*M*a*Real.exp (2*(8*b))) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [term,Nat.factorial_zero,pow_zero,one_apply_eq_self,Nat.cast_one,inv_one,
        one_smul,Evolution.cost,major,zero_min,mul_one]
      exact .atom .base zero_le_one
    | succ n =>
      rw [term_step he]
      refine Budget.mono ?_ (convolution hm h.nonneg
        (mul_nonneg (by norm_num) hv.nonneg) rfl n)
      apply chain_scale _ (by positivity)
      apply Budget.sum
      intro k _
      exact chain_mul (arc_terms hv h k) (ih (n-k) (by omega)) hm

end Chains
end Paths

namespace Paths
open Evolution
section SpinRotation
variable {L : ℕ} [NeZero L] {μ M C ρ x y : ℝ} {V : Mat L}

def rotCost (μ M C : ℝ) := total (2*M*(injCost μ*C)*Real.exp (2*(8*C)))

theorem rotCost_ge (hμ : 0 < μ) (hm : 0 ≤ M) (hc : 0 ≤ C) : 1 ≤ rotCost μ M C := by
  have hi := injCost_pos hμ
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀
    (le_add_of_nonneg_right (by positivity)))

theorem single_chain (hv : Thin (2*μ) V C) (hμ : 0 < μ) (hs : star V = -V)
    (hm : 0 ≤ M) (u : Site L) (p : Axis) :
    Budget (Chain u.1 (σ u p) μ M)
      (dress (NormedSpace.exp (rotor L V)) (σ u p)) (rotCost μ M C) := by
  have hd := hv.change hμ u p
  have he : ⁅rotor L V,σ u p⁆ = changeAt u p (rotor L V) * σ u p := by
    rw [Ring.lie_def,changeAt,sub_mul,mul_assoc _ (σ u p),σ_sq,mul_one]
  have hc := hd.nonneg
  obtain ⟨K,hK,hc'⟩ := cost_series (by positivity :
    0 ≤ 2*M*(injCost μ*C)*Real.exp (2*(8*C)))
  have hv' := hv.lower (by linarith : μ ≤ 2*μ)
  exact (Budget.tsum (chain_terms hv' hd he hm)
    (term_dress (rotor_skew hs) _) hK).mono hc'

theorem rotated_spins (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ C : ℝ, 0 < μ ∧ 1 ≤ C ∧
      ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ →
      ∀ M : ℝ, 0 ≤ M → ∀ u : Site L, ∀ p : Axis,
        Budget (Chain u.1 (σ u p) μ M) (dress (star (spinRot L ρ x y)) (σ u p)) (rotCost μ M C) := by
  obtain ⟨μ,C,hμ,hc,h⟩ := angle_thin h₀ hr
  refine ⟨μ/2,C,half_pos hμ,hc,?_⟩
  intro L _ x y ht M hm u p
  have hs := angle_skew L ht hr
  have hn : star (-angle L ρ x y) = -(-angle L ρ x y) := by rw [star_neg,hs]
  have hv : Thin (2*(μ/2)) (-angle L ρ x y) C := by rw [mul_div_cancel₀ _ (by norm_num)]; exact (h L x y ht).neg
  rw [spinRot,exp_star_skew (rotor_skew hs),← map_neg]
  exact single_chain hv (half_pos hμ) hn hm u p

end SpinRotation
end Paths

end SpinSeries

section FreeStability

/-! ## From a rooted expansion to local indistinguishability estimates -/
section LocalRadius
open Real
variable {L : ℕ} [NeZero L] {i j : Site L} {A B : Obs L} {μ a b : ℝ} {r s : ℕ}

def ballCost (i : Site L) (μ : ℝ) (A : Obs L) (c : ℝ) :=
  ∃ n, Local i n A ∧ exp (μ*n) * ‖A‖ ≤ c

theorem Local.inc (h : Local i r A) (he : r ≤ s) : Local i s A :=
  h.mono (by simpa)

theorem ballCost_nonneg (h : ballCost i μ A a) : 0 ≤ a := by
  obtain ⟨_,_,ha⟩ := h
  exact le_trans (by positivity) ha

theorem ballCost_mul (h : ballCost i μ A a) (k : ballCost i μ B b) : ballCost i μ (A*B) (a*b) := by
  have ha := ballCost_nonneg h
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨m,hm,k⟩ := k
  refine ⟨n+m,(hn.inc (Nat.le_add_right _ _)).mul (hm.inc (Nat.le_add_left _ _)),?_⟩
  rw [Nat.cast_add,mul_add,exp_add]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le A B) (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul h k (by positivity) ha

theorem ballCost_smul (h : ballCost i μ A a) (z : ℂ) : ballCost i μ (z • A) (‖z‖*a) := by
  obtain ⟨n,h,hc⟩ := h
  refine ⟨n,h.smul _,?_⟩
  rw [norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

theorem ball_mul (h : Budget (ballCost i μ) A a) (k : Budget (ballCost i μ) B b) :
    Budget (ballCost i μ) (A*B) (a*b) :=
  h.product k fun _ _ _ _ u v ha hb => .atom (ballCost_mul u v) (mul_nonneg ha hb)

theorem ball_shift (h : Budget (ballCost j μ) A a) (he : separation i j ≤ r) :
    Budget (ballCost i μ) A (exp (μ*r)*a) := by
  apply Budget.map h id continuous_id (fun _ _ => rfl) (exp_pos _).le
  rintro Z c ⟨n,hn,hc⟩ h₀
  rw [separation_symm] at he
  refine Budget.atom ⟨r+n,hn.mono (by omega),?_⟩ (by positivity)
  rw [Nat.cast_add,mul_add,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (exp_pos _).le

theorem Paths.Chain.to_ball {p : Axis} (h : Paths.Chain i.1 (σ i p) μ 1 A a) :
    ballCost i μ A a := by
  induction h with
  | base => exact ⟨0,local_spin _ _,by simp [norm_σ]⟩
  | scale z _ ih => exact ballCost_smul ih z
  | step h _ ih =>
    obtain ⟨n,S,j,k,hS,hi,_,_,_,ho,hc⟩ := h
    rw [one_mul]
    exact ballCost_mul ⟨n,ho.loc hi hS,hc⟩ ih

theorem spin_ball {p : Axis} (h : Budget (Paths.Chain i.1 (σ i p) μ 1) A a) :
    Budget (ballCost i μ) A a :=
  h.lift fun _ _ h hc => .atom h.to_ball hc

end LocalRadius

section LocalTruncation
open Real Filter Topology
variable {L : ℕ} [NeZero L] {i : Site L} {U A : Obs L} {μ a K : ℝ}

theorem ball_truncate (h : Budget (ballCost i μ) A a) (hμ : 0 ≤ μ) (n : ℕ) :
    ∀ t, a * exp (-μ*n) < t → ∃ B, Local i n B ∧ ‖A-B‖ ≤ t := by
  induction h with
  | @atom A c hx hc =>
    intro t ht
    obtain ⟨m,hm,he⟩ := hx
    by_cases hmn : m ≤ n
    · exact ⟨_,hm.inc hmn, by rw [sub_self,norm_zero]; exact le_trans (by positivity) ht.le⟩
    refine ⟨0,fun _ _ _ => Commute.zero_left _,?_⟩
    rw [sub_zero]
    apply le_trans _ ht.le
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
    exact le_trans (by gcongr; omega) he
  | zero =>
    intro t ht
    exact ⟨0,fun _ _ _ => Commute.zero_left _, by simpa using ht.le⟩
  | @add A B c d _ _ ih ik =>
    intro t ht
    let s := (t-(c+d)*exp (-μ*n))/2
    have hs : 0 < s := half_pos (sub_pos.mpr ht)
    obtain ⟨X,hX,hx⟩ := ih _ (lt_add_of_pos_right (c * exp (-μ*n)) hs)
    obtain ⟨Y,hY,hy⟩ := ik _ (lt_add_of_pos_right (d * exp (-μ*n)) hs)
    refine ⟨X+Y,hX.add hY,?_⟩
    rw [show A+B-(X+Y) = (A-X)+(B-Y) by abel]
    apply (norm_add_le _ _).trans
    unfold s at *
    linarith
  | mono _ he ih =>
    exact fun t ht => ih t ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_lt ht)
  | @limit f c A a _ hf hc ih =>
    intro t ht
    have he : Tendsto (fun k => ‖A - f k‖ + c k * exp (-μ*n)) atTop (𝓝 (a*exp (-μ*n))) := by
      simpa using (hf.const_sub A).norm.add (hc.mul_const (exp (-μ*n)))
    obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds ht)).exists
    obtain ⟨T,hT,hb⟩ := ih k (t - ‖A-f k‖) (by linarith)
    have ht' := dist_triangle A (f k) T
    simp only [dist_eq_norm] at ht'
    refine ⟨T,hT,ht'.trans ?_⟩
    linarith

def localPrice (μ K : ℝ) (r : ℕ) := (2 * (exp (μ*r) * K))^((2*r+1)^2*4)

theorem ball_dress (hu : U ∈ unitary (Obs L)) (hμ : 0 ≤ μ) (hk : 1 ≤ K)
    (h : ∀ (j : Site L) (p : Axis), Budget (ballCost j μ) (dress (star U) (σ j p)) K)
    {r : ℕ} (ho : Local i r A) :
    Budget (ballCost i μ) (dress (star U) A) (localPrice μ K r * ‖A‖) := by
  have hm : 1 ≤ exp (μ*r) * K :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) hk
  have hx := (On.local_iff.mpr ho).generate
    (fun B c => Budget (ballCost i μ) (dress (star U) B) c)
    _ hm (fun z => ?_) (fun X Y a b x y => ?_) (fun _ _ _ h hx => hx.mono h)
    (fun j hj p B c hb => ?_)
  · apply hx.mono
    unfold localPrice
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
      (Nat.mul_le_mul_right _ (hood_size _ _))) (norm_nonneg _)
  · rw [dress_smul,dress_one (star_unit hu)]
    exact .atom ⟨0, fun _ _ _ => (Commute.one_left _).smul_left _, by simp [norm_smul]⟩
      (norm_nonneg _)
  · rw [dress_add]; exact x.add y
  · rw [dress_mul (star_unit hu)]
    exact ball_mul (ball_shift (h j p) (mem_hood.mp hj)) hb

theorem balls_localize (hu : U ∈ unitary (Obs L)) (hμ : 0 ≤ μ) (hk : 1 ≤ K)
    (h : ∀ (j : Site L) (p : Axis), Budget (ballCost j μ) (dress (star U) (σ j p)) K) :
    Localizes U μ (fun r => localPrice μ K r + 1) := by
  intro r i A ho n
  by_cases he : A = 0
  · exact ⟨0,fun _ _ _ => Commute.zero_left _,by simp [dress,he]⟩
  apply ball_truncate (ball_dress hu hμ hk h ho) hμ n
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (lt_add_one _) (norm_pos_iff.mpr he)) (exp_pos _)

end LocalTruncation

/-! ## Uniform localization and stability without the perturbation -/

namespace Paths
open Real Winding

section FreeControl
variable {L : ℕ} [NeZero L] {K : Triple} {ρ g μ a : ℝ} {U : Obs L} {G : ℕ → ℝ}

theorem spinRot_local (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ μ K : ℝ, 0 < μ ∧ 1 ≤ K ∧
      ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ →
        Localizes (spinRot L ρ x y) μ (fun r => localPrice μ K r + 1) := by
  obtain ⟨μ,C,hμ,hc,h⟩ := rotated_spins h₀ hr
  have hk := rotCost_ge hμ zero_le_one (zero_le_one.trans hc)
  refine ⟨μ,_,hμ,hk,?_⟩
  intro L _ x y ht
  exact balls_localize (spinRot_unit L ht hr) hμ.le hk
    fun i p => spin_ball (h L x y ht 1 zero_le_one i p)

theorem _root_.Kitaev.Localizes.lower (h : Localizes U μ G) (hg : ∀ r, 0 < G r)
    (he : a ≤ μ) : Localizes U a G := by
  intro r i O ho n
  obtain ⟨B,hb,ht⟩ := h r i O ho n
  have := hg r
  exact ⟨B,hb,ht.trans (by gcongr)⟩

theorem free_control (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ (K : Triple), Region ρ K →
      ∀ g : ℝ, g < K 2 * gap ρ (x K) (y K) → Controlled K 0 0 a g := by
  obtain ⟨μ,B,hμ,hb,hu⟩ := spinRot_local h₀ hr
  let a := min μ (exponent ρ)
  have ha := lt_min hμ (exponent_pos h₀ hr)
  refine ⟨a,ha,?_⟩
  intro K hk g hg
  let G (r : ℕ) := localPrice μ B r + 1
  have hp (r : ℕ) : 0 < G r := by
    have := zero_lt_one.trans_le hb
    unfold G localPrice; positivity
  refine ⟨_,4*K 2,G,6,sub_pos.mpr hg,hp,?_⟩
  intro L _ hL h6 hl
  have hh := (bulk_isolated hL hl hk.2.2 hr hk.2.1).scaled hk.1
  rw [add_sub_cancel]
  have hc := hk.1
  refine ⟨_,_,_,spinRot_unit L hk.2.2 hr, (hu L _ _ hk.2.2).lower hp (min_le_left _ _),hh,
    (periodic_bulk hk hr h6).trans ?_⟩
  have he : a ≤ exponent ρ := min_le_right _ _
  gcongr

theorem unperturbed (h₀ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Triple), Region ρ K →
      ∀ g : ℝ, 0 < g → g < K 2 * gap ρ (x K) (y K) → Stable K 0 0 c 1 g := by
  obtain ⟨a,ha,h⟩ := free_control h₀ hr
  exact ⟨a/8,by positivity,fun K hk g hg h₁ => (h K hk g h₁).stable hk.1 ha hg⟩

end FreeControl
end Paths

end FreeStability

section Remote

section Remote
variable {L : ℕ} [NeZero L]

variable {A : Obs L}

def Remote (A : Obs L) (s t : Cell L) : Prop :=
  ∃ U ∈ unitary (Obs L), Commute A U ∧ (∀ r, Commute U (az r)) ∧
    ∀ r, Cross U (w r) (δ r s + δ r t)

theorem remote_refl (s : Cell L) : Remote A s s :=
  ⟨1, (unitary _).one_mem, Commute.one_right _, fun _ => Commute.one_left _, fun _ => by simp⟩

theorem remote_symm {s t : Cell L} (h : Remote A s t) : Remote A t s := by
  obtain ⟨U, hu, hc, ha, hw⟩ := h
  exact ⟨U, hu, hc, ha, fun r => by rw [add_comm]; exact hw r⟩

theorem remote_trans {s t u : Cell L} (hs : Remote A s t) (ht : Remote A t u) :
    Remote A s u := by
  obtain ⟨U, hu, hc, ha, hw⟩ := hs
  obtain ⟨V, hv, hd, hb, hx⟩ := ht
  refine ⟨U*V, (unitary _).mul_mem hu hv, hc.mul_right hd, fun r => (ha r).mul_left (hb r), fun r => ?_⟩
  have he := (hw r).mul_left (hx r)
  rwa [add_assoc, ← add_assoc (δ r t), bit_pair, zero_add] at he

variable {i : Site L} {k : ℕ}

theorem remote_diag (ha : Local i k A) (s : Cell L)
    (h : k < cd i.1 (s+diagStep)) : Remote A s (s+diagStep) := by
  refine ⟨ty (s+diagStep), (ty_reflect _).unit,
    (ha (_,false) h 1).mul_right (ha (_,true) h 0), fun r => (az_ty _ _).symm, fun r => ?_⟩
  have he := ty_w (s+diagStep) r
  rw [δ_shift, δ_symm (s+diagStep) r, δ_symm s r, add_comm (δ r (s+diagStep))] at he
  exact he

theorem remote_anti (ha : Local i k A) (s : Cell L)
    (h : k < cd i.1 (s+ex)) : Remote A s (s+antiStep) := by
  refine ⟨tz (s+ex), (tz_reflect _).unit, ha (_,false) h 2, fun r => (az_tz _ _).symm, fun r => ?_⟩
  have he := tz_w (s+ex) r
  rw [δ_shift, δ_symm s r, δ_symm (s+ex) (r+ey)] at he
  rw [← δ_shift r (s+antiStep) ey, antiStep, ← add_sub_assoc, sub_add_cancel]
  exact he

omit [NeZero L] in
theorem cd_ex (s : Cell L) : cd s (s+ex) ≤ 1 := by
  rw [cd_offset]
  exact Paths.step_size L false

omit [NeZero L] in
theorem cd_ey (s : Cell L) : cd s (s+ey) ≤ 1 := by
  rw [cd_offset]
  exact Paths.step_size L true

theorem cd_diag (s : Cell L) : cd s (s+diagStep) ≤ 2 := by
  rw [diagStep, ← add_assoc]
  exact (cd_tri _ _ _).trans (Nat.add_le_add (cd_ex _) (cd_ey _))

theorem remote_two (ha : Local i k A) {s : Cell L} (h : k+4 < cd i.1 s) :
    Remote A s (s+(ex+ex)) ∧ Remote A s (s+(ey+ey)) := by
  have lift {r t : Cell L} (b : cd r t ≤ 1) : cd i.1 r ≤ cd i.1 t + 1 :=
    (cd_tri _ _ _).trans (Nat.add_le_add_left (by rw [cd_symm]; exact b) _)
  have hd : cd i.1 s ≤ cd i.1 (s+diagStep) + 2 :=
    (cd_tri _ _ _).trans (Nat.add_le_add_left (by rw [cd_symm]; exact cd_diag _) _)
  have he := remote_diag ha s (by omega)
  constructor
  · have af := remote_anti ha (s+diagStep) (by have := lift (cd_ex (s+diagStep)); omega)
    rw [show s+diagStep+antiStep = s+(ex+ex) by unfold diagStep antiStep; abel] at af
    exact remote_trans he af
  have af := remote_anti ha (s+(ey+ey)) (by
    have := lift (cd_ex (s+(ey+ey)))
    have := lift (cd_ey s)
    have hh := lift (cd_ey (s+ey))
    rw [add_assoc] at hh
    omega)
  rw [show s+(ey+ey)+antiStep = s+diagStep by unfold diagStep antiStep; abel] at af
  exact remote_trans he (remote_symm af)

end Remote

section Routing
variable {L : ℕ} [NeZero L] {A : Obs L} {i : Site L} {k : ℕ} (hl : Even L)

theorem remote_horiz (ha : Local i k A) {x y z : ZMod L}
    (h : k+4 < ringDist i.1.2 y) (hc : colour hl (x,y) = colour hl (z,y)) :
    Remote A (x,y) (z,y) := by
  let d := (z-x).val
  have hd : (d : ZMod L) = z-x := ZMod.natCast_zmod_val _
  have hc' := colour_translate hl (x,y) d 0
  simp only [hd,Nat.cast_zero,Prod.mk_add_mk,add_zero,add_sub_cancel,← hc] at hc'
  obtain ⟨n,hn⟩ := (ZMod.natCast_eq_zero_iff d 2).mp (by simpa using hc'.symm)
  rw [hn] at hd
  rw [show z = x+(2*n:ℕ) by rw [hd,add_sub_cancel]]
  clear hd hn
  induction n with
  | zero => simpa using (remote_refl (A := A) (x,y))
  | succ n ih =>
    have hm : k+4 < cd i.1 (x+(2*n:ℕ),y) := lt_of_lt_of_le h (le_max_right _ _)
    have hm' := (remote_two ha hm).1
    refine remote_trans ih ?_
    simpa [ex,Nat.mul_succ,add_assoc,two_mul,add_left_comm,add_comm,one_add_one_eq_two] using hm'

theorem remote_vert (ha : Local i k A) {x y z : ZMod L}
    (h : k+4 < ringDist i.1.1 y) (hc : colour hl (y,x) = colour hl (y,z)) :
    Remote A (y,x) (y,z) := by
  let d := (z-x).val
  have hd : (d : ZMod L) = z-x := ZMod.natCast_zmod_val _
  have hc' := colour_translate hl (y,x) 0 d
  simp only [hd,Nat.cast_zero,Prod.mk_add_mk,add_zero,zero_add,add_sub_cancel,← hc] at hc'
  obtain ⟨n,hn⟩ := (ZMod.natCast_eq_zero_iff d 2).mp (by simpa using hc'.symm)
  rw [hn] at hd
  rw [show z = x+(2*n:ℕ) by rw [hd,add_sub_cancel]]
  clear hd hn
  induction n with
  | zero => simpa using (remote_refl (A := A) (y,x))
  | succ n ih =>
    have hm : k+4 < cd i.1 (y,x+(2*n:ℕ)) := lt_of_lt_of_le h (le_max_left _ _)
    have hm' := (remote_two ha hm).2
    refine remote_trans ih ?_
    simpa [ey,Nat.mul_succ,add_assoc,two_mul,add_left_comm,add_comm,one_add_one_eq_two] using hm'


omit [NeZero L] in
theorem two_choices {r s : Cell L} (h : colour hl r ≠ colour hl s) :
    colour hl r = colour hl (s+ex) := by
  rw [colour_add, colour_ex]
  exact (show ∀ a b : Bit, a ≠ b → a = b + 1 by decide) _ _ h

theorem remote_row (ha : Local i k A) (y : ZMod L) {s : Cell L}
    (h : k+5 < ringDist i.1.1 s.1) :
    ∃ x, Remote A s (x,y) ∧ colour hl s = colour hl (x,y) := by
  by_cases he : colour hl s = colour hl (s.1,y)
  · exact ⟨_,remote_vert hl ha (by omega) he,he⟩
  have hn : colour hl s = colour hl (s.1+1,y) := by
    simpa [ex] using two_choices hl he
  have hs : k+4 < ringDist i.1.1 (s.1+1) := by
    have := ringDist_triangle i.1.1 (s.1+1) s.1
    rw [ringDist_symm (s.1+1) s.1] at this
    have := ringDist_succ s.1
    omega
  have hd := remote_diag ha s (by
    have : k+5 < cd i.1 s := lt_of_lt_of_le h (le_max_left _ _)
    have h₁ := cd_tri i.1 (s+diagStep) s
    rw [cd_symm (s+diagStep) s] at h₁
    have := cd_diag s
    omega)
  refine ⟨(s+diagStep).1,remote_trans hd (remote_vert hl ha ?_ ?_),?_⟩
  · simpa [diagStep,ex,ey] using hs
  · change colour hl (s+diagStep) = _
    rw [colour_add, colour_diag,add_zero]
    simpa [diagStep,ex,ey] using hn
  simpa [diagStep,ex,ey] using hn

theorem remote_route (ha : Local i k A) (hL : 2*k+18 < L) (y : ZMod L)
    {s : Cell L} (h : k+5 < cd i.1 s) :
    ∃ x, Remote A s (x,y) ∧ colour hl s = colour hl (x,y) := by
  rcases lt_max_iff.mp h with hx | hy
  · exact remote_row hl ha y hx
  let x := i.1.1 + ((k+7:ℕ) : ZMod L)
  have H : ∃ z, k+5 < ringDist i.1.1 z ∧ colour hl s = colour hl (z,s.2) := by
    by_cases he : colour hl s = colour hl (x,s.2)
    · exact ⟨x,ringDist_gt _ (by omega) (by omega),he⟩
    have ht := two_choices hl he
    simp only [ex,Prod.mk_add_mk,add_zero] at ht
    exact ⟨x+1,by rw [show x+1 = i.1.1 + ((k+8:ℕ) : ZMod L) by norm_num [x,add_assoc]];
                    exact ringDist_gt _ (by omega) (by omega),ht⟩
  obtain ⟨z,hz,hc⟩ := H
  obtain ⟨t,ht,he⟩ := remote_row hl ha y (s := (z,s.2)) hz
  exact ⟨t,remote_trans (remote_horiz hl ha (by exact (Nat.lt_succ_self _).trans hy) hc)
    ht,hc.trans he⟩

theorem remote_colour (ha : Local i k A) (hL : 2*k+18 < L) {s t : Cell L}
    (hs : k+5 < cd i.1 s) (ht : k+5 < cd i.1 t)
    (hc : colour hl s = colour hl t) : Remote A s t := by
  let y := i.1.2 + ((k+7:ℕ) : ZMod L)
  have hy : k+4 < ringDist i.1.2 y := ringDist_gt _ (by omega) (by omega)
  obtain ⟨a,ha',he⟩ := remote_route hl ha hL y hs
  obtain ⟨b,hb',hf⟩ := remote_route hl ha hL y ht
  exact remote_trans ha' (remote_trans (remote_horiz hl ha hy
    (he.symm.trans (hc.trans hf))) (remote_symm hb'))

end Routing

end Remote

section LocalVacuum

/-! ## Maximizing the set of satisfied checks away from an observable -/

section Repair
variable {ι d : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {f : ι → Op d} {A X : Op d}

/-- If A sees X, there is a simultaneous sector still seen by A such that
no nonempty subset of its defects can be removed by a commuting unitary. -/
theorem Checks.max_fixed (hf : Checks f) (hne : A * X ≠ 0) :
    ∃ Y, A * Y ≠ 0 ∧ (∀ i, f i * X = X → f i * Y = Y) ∧
      ∀ i, f i * Y ≠ Y → ∀ U ∈ unitary (Op d), Commute A U →
        (∀ j, f j * Y = Y → Commute U (f j)) → Cross U (f i) 1 → False := by
  classical
  let Good := fun S : Finset ι => ∃ Z, A * Z ≠ 0 ∧
    (∀ i, f i * X = X → i ∈ S) ∧ ∀ i ∈ S, f i * Z = Z
  let T := Finset.univ.filter Good
  have ne : T.Nonempty := by
    refine ⟨Finset.univ.filter (fun i => f i * X = X), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,X,hne,?_,?_⟩⟩ <;> simp
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image T Finset.card ne
  obtain ⟨Z,hz,hx,hfS⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨g,hg⟩ : ∃ g, A * (joint f g * Z) ≠ 0 := by
    by_contra! h
    apply hz
    calc
      _ = A * ((∑ g, joint f g) * Z) := by rw [hf.joint_sum,one_mul]
      _ = 0 := by rw [Finset.sum_mul,Finset.mul_sum]; exact Finset.sum_eq_zero fun g _ => h g
  let Y := joint f g * Z
  have hY (i : ι) (hi : i ∈ S) : f i * Y = Y := by
    change f i * (joint f g * Z) = _
    rw [← mul_assoc,(joint_commute (hf.commute i)).eq,mul_assoc,hfS i hi]
  refine ⟨Y,hg,fun i hi => hY i (hx i hi),?_⟩
  intro i hi U hu hc hcomm hcross
  have hyi : f i * Y = -Y := by
    have he : f i * Y = FluxBound.sg (g i) • Y := by
      dsimp [Y]; rw [← mul_assoc,hf.joint_left,smul_mul_assoc]
    cases eq : g i <;> simp [eq,FluxBound.sg] at he
    · contradiction
    exact he
  have hs : Insert.insert i S ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,U * Y,?_,
      fun j hj => Finset.mem_insert_of_mem (hx j hj),?_⟩
    · intro he
      rw [← mul_assoc,hc.eq,mul_assoc] at he
      apply hg
      change A * Y = 0
      simpa [← mul_assoc,Unitary.star_mul_self_of_mem hu] using congrArg (star U * ·) he
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← mul_assoc,cross_one.mp hcross.symm,neg_mul,mul_assoc,hyi,mul_neg,neg_neg]
    rw [← mul_assoc,(hcomm j (hY j hj)).symm.eq,mul_assoc,hY j hj]
  exact (Finset.card_lt_card (Finset.ssubset_insert (fun h => hi (hY i h)))).not_ge
    (hmax _ hs)

end Repair

section LocalVacuum
variable {L : ℕ} [NeZero L] {X A : Obs L} {i : Site L} {k : ℕ}

theorem aligned_local (ha : Local i k A) (hz : A * aligned L = 0)
    (hx : ∀ r, cd i.1 r ≤ k → az r * X = X) : A * X = 0 := by
  by_contra hn
  obtain ⟨Y,hy,hp,hmax⟩ := (dimer_checks L).max_fixed hn
  have hf (r : Cell L) : az r * Y = Y := by
    by_contra h
    have hd : k < cd i.1 r := lt_of_not_ge fun he => h (hp r (hx r he))
    refine hmax r h (ax r) (ax_reflect r).unit (ha (r,true) hd 0) ?_ ?_
    · intro s hs
      have hn : r ≠ s := by rintro rfl; contradiction
      simpa [δ,hn] using ax_az r s
    simpa using ax_az r r
  exact hy (calc
    _ = A * (aligned L * Y) := by rw [aligned,vacuum_fixed (fun r _ => hf r)]
    _ = 0 := by rw [← mul_assoc,hz,zero_mul])

theorem face_partner (hl : Even L) {r : Cell L} (hr : w r * X ≠ X) :
    ∃ s, s ≠ r ∧ colour hl s = colour hl r ∧ w s * X ≠ X := by
  by_contra! h
  let l := faces hl (colour hl r)
  have hw : word (l.erase r) w * X = X := by
    apply word_fixed
    intro s hs
    obtain ⟨hn,hc⟩ := (faces_nodup hl (colour hl r)).mem_erase_iff.mp hs
    exact h s hn ((mem_faces hl).mp hc)
  have hpr : word l w = w r * word (l.erase r) w :=
    word_perm (List.perm_cons_erase ((mem_faces hl).mpr rfl)) (fun _ _ _ _ => w_w _ _)
  rw [show word l w = 1 from faces_product hl _] at hpr
  exact hr (calc
    _ = (w r * word (l.erase r) w) * X := by rw [mul_assoc,hw]
    _ = _ := by rw [← hpr, one_mul])

/-- Local annihilation on the spin code. Only a constant enlargement of the
ball is necessary to test the vacuum, independent of its radius. -/
theorem code_local (hl : Even L) (ha : Local i k A) (hL : 2*k+18 < L)
    (hz : A * code L = 0) (hx : ∀ r, cd i.1 r ≤ k+7 → az r * X = X ∧ W r * X = X) :
    A * X = 0 := by
  by_contra hn
  obtain ⟨Y,hy,hp,hmax⟩ := (effective_checks L).max_fixed hn
  have haY (r : Cell L) : az r * Y = Y := by
    by_contra h
    have hd : k < cd i.1 r := lt_of_not_ge fun he =>
      h (hp (r,false) (hx r (by omega)).1)
    refine hmax (r,false) h (ax r) (ax_reflect r).unit (ha (r,true) hd 0) ?_ ?_
    · rintro ⟨s,b⟩ hs
      cases b
      · have hn : r ≠ s := by rintro rfl; exact h hs
        simpa [check,δ,hn] using ax_az r s
      exact ax_w r s
    change Cross (ax r) (az r) 1
    simpa using ax_az r r
  have far {r : Cell L} (h : w r * Y ≠ Y) : k+5 < cd i.1 r := by
    apply lt_of_not_ge
    intro he
    apply h
    apply hp (r,true)
    have hex : cd i.1 (r+ex) ≤ k+7 := by
      have := cd_tri i.1 r (r+ex); have := cd_ex r; omega
    have hd : cd i.1 (r+diagStep) ≤ k+7 := by
      have := cd_tri i.1 r (r+diagStep); have := cd_diag r; omega
    have hf := (hx r (by omega)).2
    rw [W,mul_assoc,mul_assoc,(hx _ hd).1,(hx _ hex).1] at hf
    exact hf
  have hwY (r : Cell L) : w r * Y = Y := by
    by_contra h
    obtain ⟨s,hs,hc,hn⟩ := face_partner hl h
    obtain ⟨U,hu,hau,haz,hw⟩ := remote_colour hl ha hL (far h) (far hn) hc.symm
    refine hmax (r,true) h U hu hau ?_ ?_
    · rintro ⟨t,b⟩ ht
      cases b
      · exact haz _
      have h₁ : t ≠ r := by rintro rfl; exact h ht
      have h₂ : t ≠ s := by rintro rfl; exact hn ht
      simpa [check,δ,h₁,h₂] using hw t
    change Cross U (w r) 1
    simpa [δ,Ne.symm hs] using hw r
  have hY : code L * Y = Y := by
    rw [← effective_eq_physical]
    apply vacuum_fixed
    rintro ⟨r,b⟩ _
    cases b
    · exact haY _
    exact hwY _
  exact hy (calc
    _ = A * (code L * Y) := by rw [hY]
    _ = 0 := by rw [← mul_assoc,hz,zero_mul])

end LocalVacuum

end LocalVacuum

end Kitaev
