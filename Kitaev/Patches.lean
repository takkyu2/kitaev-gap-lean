module

public import Kitaev.Registers

/-!
# Local kinetic terms with a small remainder

This module constructs a normalized tent profile on translates of a finite box, estimates
the columns and commutation labels of the resulting hopping matrix, and selects all
length and energy scales uniformly across the prescribed coupling region.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Ideal

/-! ## The enlarged reference Hamiltonian and its reducing spin sector -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}

def free (o : α → Cell L) (χ : α → ℝ) (M : Mat L) :=
  (2 : ℝ) • ((∑ i : Cell L, ghost α i) + kinetic o χ M)

def ideal (o : α → Cell L) (χ : α → ℝ) (K : Triple) :=
  free o χ (modulus L (x K) (y K)) + copy α (fluxTerm L (x K) (y K))

def sector (L : ℕ) [NeZero L] (hn : Normal χ) (hk : Region ρ K) (hr : ρ < 1) :
    Sector (Space L) (World L α) :=
  (fixedSector (d := Space L) (blank L α)).transform
    (Unitary.star_mem (spinRot_unit L hk.2.2 hr)) (gates_reflect hn L).unit

theorem sector_act (hn : Normal χ) (hk : Region ρ K) (hr : ρ < 1) (A : Obs L) :
    (sector L hn hk hr).act A =
      dress (gates L χ) (copy α (dress (star (spinRot L ρ (x K) (y K))) A)) := rfl

theorem ideal_V (o : α → Cell L) (hn : Normal χ) (K : Triple) :
    ideal o χ K * V L χ =
      V L χ * copy α (matterTerm L (x K) (y K) + fluxTerm L (x K) (y K)) := by
  have h : Commute (copy α (fluxTerm L (x K) (y K))) (V L χ) :=
    copy_V _ fun i => (center_commute _ (az_loop i)).symm
  rw [ideal,free,add_mul,Matrix.smul_mul,add_mul,kinetic_V o hn,Finset.sum_mul,
    h.eq,map_add,mul_add,matterTerm,map_real,Matrix.mul_smul]
  simp only [ghost_V,Finset.sum_const_zero,zero_add]

theorem reduces (o : α → Cell L) (hn : Normal χ) (hk : Region ρ K) (hr : ρ < 1) :
    (sector L hn hk hr).Reduces (Bridge.original L ρ K) (ideal o χ K) := by
  apply Sector.transform_reduce
  change ideal o χ K * gates L χ * corner (blank L α) 1 =
    gates L χ * corner (blank L α) (dress (star (spinRot L ρ (x K) (y K))) _)
  rw [Bridge.original,dress_cancel' (spinRot_unit L hk.2.2 hr),← copy_pin,← copy_pin,map_one,
    one_mul,mul_assoc, (copy_omega _).eq,← mul_assoc (gates L χ)]
  exact ideal_V o hn K

theorem modulus_lower (L : ℕ) [NeZero L] (hk : Region ρ K) (hr : ρ < 1) (g : Gauge L) :
    (1-ρ) • (1 : Op (Cell L)) ≤ modulus L (x K) (y K) g :=
  (Polar.root_bounds ((coupling_norm g _ _).trans hk.2.2) hr).1

theorem free_lower (ho : Function.Injective o) (hn : Normal χ)
    (hk : Region ρ K) (hr : ρ < 1) :
    (2*(1-ρ)) • (∑ i, num o i) ≤ free o χ (modulus L (x K) (y K)) := by
  have hr' : 0 ≤ ρ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hk.2.2
  simp only [num,Finset.sum_add_distrib]
  rw [free,← kinetic_one ho hn,mul_smul,smul_add]
  apply smul_le_smul_of_nonneg_left _ (by norm_num)
  refine add_le_add ?_ (kinetic_bound o χ (modulus_lower L hk hr))
  exact smul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => (ghost_proj _ _).nonneg)
    (by linarith)

theorem reference_bound (ho : Function.Injective o) (hn : Normal χ)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) :
    (2*(1-ρ)) • (∑ i, num o i) + tension (x K) (y K) • copy α (F L) ≤ ideal o χ K := by
  rw [← map_real]
  exact add_le_add (free_lower ho hn hk hr)
    (map_order _ (flux_lower hL (hk.2.2.trans_lt hr)))

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}

theorem V_code (χ : α → ℝ) (L : ℕ) [NeZero L] :
    V L χ * corner (blank L α) (code L) = corner (blank L α) (code L) := by
  have he := omega_fixed.mpr (corner_empty ((code_proj L).map
    (corner (blank L α))).isIdempotentElem.eq)
  rw [V,mul_assoc,he]
  apply word_fixed
  intro i _
  have h : Qz α i * corner (blank L α) (code L) = 0 := by
    rw [Qz,copy,up_corner,reject_fixed (az_code _),map_zero]
  rw [gate,add_mul,sub_mul,mul_assoc,h,mul_zero,one_mul,sub_zero,add_zero]

theorem ideal_code (o : α → Cell L) (hn : Normal χ) (hk : Region ρ K)
    (hr : ρ < 1) (hL : 2 ≤ L) :
    ideal o χ K * corner (blank L α) (code L) = 0 := by
  rw [← V_code χ L,← mul_assoc,ideal_V o hn,mul_assoc,copy,up_corner,add_mul,matterTerm,
    Matrix.smul_mul,matter_code,flux_code hL (hk.2.2.trans_lt hr),
    smul_zero,add_zero,map_zero,mul_zero]

theorem pi_lower (hd : ∀ p, cd 0 (o p) ≤ R) :
    1 - corner (blank L α) (aligned L) ≤ ∑ i, num o i := by
  obtain ⟨_,P,hp,hz,hb,_⟩ := counted_sum (s := Finset.univ) (num_count o) (num_num o)
  have hn (i : Cell L) : num o i * P = 0 :=
    (sum_zero_iff (fun i => (num_count o i).1)).mp hz i (Finset.mem_univ _)
  exact (sub_le_sub_left (hp.le_of_mul_eq_right ((aligned_proj L).map _)
    ((pi_fixed hd).mpr hn)) _).trans hb

theorem copy_pos (h : 0 ≤ A) : 0 ≤ copy α A := by
  simpa only [map_zero] using map_order (copy α) h

theorem ideal_gap (ho : Function.Injective o) (hd : ∀ p, cd 0 (o p) ≤ R)
    (hn : Normal χ) (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) (hl : Even L) :
    gap ρ (x K) (y K) • (1 - corner (blank L α) (code L)) ≤ ideal o χ K := by
  have hc : Commute (corner (blank L α) (aligned L)) (copy α (flat L)) := by
    rw [← copy_pin]
    exact ((aligned_flat L).map _).mul_left (copy_omega _).symm
  have hu := product_union ((aligned_proj L).map (corner (blank L α)))
    ((flat_proj L).map (copy α)) hc
  rw [hc.eq,copy,up_corner,← (aligned_flat L).eq,← code_factor] at hu
  have ht := tension_pos hk.2.1
  have hg : 0 < gap ρ (x K) (y K) := lt_min (by linarith) (by positivity)
  apply (smul_le_smul_of_nonneg_left hu hg.le).trans
  rw [smul_add]
  apply le_trans _ (reference_bound ho hn hk hr hL)
  refine add_le_add ((smul_le_smul_of_nonneg_left (pi_lower hd) hg.le).trans
    (smul_le_smul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun i _ =>
      (num_count o i).1))) ?_
  have he := smul_le_smul_of_nonneg_left (map_order (copy α) (F_lower hl)) ht.le
  rw [map_real,map_sub,map_one,smul_smul,mul_comm _ (2:ℝ)] at he
  exact (smul_le_smul_of_nonneg_right (min_le_right _ _)
    ((flat_proj L).map (copy α)).one_sub.nonneg).trans he

theorem anchor (ho : Function.Injective o) (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hn : Normal χ) (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) (hl : Even L)
    (he : v K*m = 1) (hg : γ ≤ 2*(1-ρ)) (ht : γ*v K ≤ tension (x K) (y K)) :
    Anchor (tests hd hm hL) (ideal o χ K) (v K) γ (gap ρ (x K) (y K)) := by
  have hg' : 0 < gap ρ (x K) (y K) :=
    lt_min (by linarith) (by have := tension_pos hk.2.1; positivity)
  have hu := ideal_gap ho hd hn hk hr hL hl
  have hp := (tests hd hm hL).p_proj
  have hi : 0 ≤ ideal o χ K := (smul_nonneg hg'.le hp.one_sub.nonneg).trans hu
  refine ⟨hi.posSemidef.isHermitian,?_,ideal_code o hn hk hr hL,hg',?_,hu⟩
  · have h := proj_trace hp
    change (corner (blank L α) (code L)).trace = _ at h
    rw [corner_trace,proj_trace (code_proj _),code_rank hL hl] at h
    exact_mod_cast h.symm
  have h : total (tests hd hm hL) = m • (∑ i, num o i) + copy α (F L) := by
    rw [(placement hd hm hL hl).viol,total,violations,ite_eq_left (vac hd hm hL).low]
    simp only [charge,Finset.sum_add_distrib,← Finset.smul_sum]
    rfl
  rw [h,smul_add,smul_smul,mul_assoc,he,mul_one]
  apply le_trans _ (reference_bound ho hn hk hr hL)
  exact add_le_add (smul_le_smul_of_nonneg_right hg (Finset.sum_nonneg fun i _ =>
    (num_count o i).1)) (smul_le_smul_of_nonneg_right ht (copy_pos (F_nonneg L)))

end Patch

end Ideal

section Offsets

/-! ## Resolving the enlarged kinetic form by displacement -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}

def matchAt (o : α → Cell L) (a : Cell L) (p q : α) : ℝ :=
  if o p = a + o q then 1 else 0

def pair (X B Y : Op (World L α)) := star X * B * Y

def sumPair (B : Op (World L α)) (f g : α → Op (World L α)) (W : α → α → ℝ) :=
  ∑ p, ∑ q, W p q • pair (f p) B (g q)

def weighted (W : Cell L → α → α → ℝ) (M : Mat L) : Op (World L α) :=
  ∑ i, ∑ j, sumPair (copy α (rep L M i j)) (drop i) (drop j) (W (j-i))

theorem swap_sums {ι κ τ E : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    [AddCommMonoid E] (f : ι → κ → τ → E) :
    (∑ b, ∑ i, ∑ j, f b i j) = ∑ i, ∑ j, ∑ b, f b i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem pair_group (o : α → Cell L) (c : Cell L → α → Op (World L α))
    (B : Op (World L α)) (i j : Cell L) :
    (∑ b, pair (groupAt o c b i) B (groupAt o c b j)) =
      sumPair B (c i) (c j) (matchAt o (j-i)) := by
  simp only [pair,groupAt,pick,star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [swap_sums]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have he (b : Cell L) : o p = b-i ↔ b = o p+i := by rw [eq_sub_iff_add_eq,eq_comm]
  have hf : o q = o p+i-j ↔ o p = j-i + o q := by
    constructor
    · intro e; rw [e]; abel
    intro e; rw [e]; abel
  simp only [he,apply_ite star,star_zero,ite_mul,zero_mul,Fintype.sum_ite_eq',hf,matchAt]
  split <;> simp [pair]

theorem shared_pairs (o : α → Cell L) (c : Cell L → α → Op (World L α)) (M : Mat L) :
    shared o c M =
      ∑ i, ∑ j, sumPair (copy α (rep L M i j)) (c i) (c j) (matchAt o (j-i)) := by
  simp only [shared_eq,form_eq]
  rw [swap_sums]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pair_group _ _ _ _ _

theorem shared_weighted (o : α → Cell L) (M : Mat L) :
    shared o drop M = weighted (matchAt o) M := shared_pairs _ _ _

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}

def leftOut (χ : α → ℝ) (W : α → α → ℝ) (p q : α) :=
  W p q - χ p * (∑ l, W l q * χ l)

def rightOut (χ : α → ℝ) (W : α → α → ℝ) (p q : α) :=
  W p q - χ q * (∑ l, W p l * χ l)

theorem sum_left_out (B : Op (World L α)) (g : α → Op (World L α))
    (χ : α → ℝ) (W : α → α → ℝ) (i : Cell L) :
    sumPair B (residual χ i) g W = sumPair B (drop i) g (leftOut χ W) := by
  unfold sumPair
  rw [Finset.sum_comm,Finset.sum_comm (f := fun p q =>
    leftOut χ W p q • pair (drop i p) B (g q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [pair,residual,leftOut,star_sub,star_smul,star_trivial,sub_mul,
    smul_sub,sub_smul,Finset.sum_sub_distrib,Matrix.smul_mul,smul_smul]
  congr 1
  rw [← Finset.sum_smul,coherent,star_sum,Finset.sum_mul,Finset.sum_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [star_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,smul_smul,mul_comm]

theorem sum_right_out (B : Op (World L α)) (f : α → Op (World L α))
    (χ : α → ℝ) (W : α → α → ℝ) (j : Cell L) :
    sumPair B f (residual χ j) W = sumPair B f (drop j) (rightOut χ W) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [pair,residual,rightOut,mul_sub,Matrix.mul_smul,smul_sub,sub_smul,
    Finset.sum_sub_distrib,smul_smul]
  congr 1
  rw [← Finset.sum_smul,coherent,Finset.mul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_smul,smul_smul,mul_comm]

theorem pair_coherent (B : Op (World L α)) (χ : α → ℝ) (i j : Cell L) :
    pair (coherent χ i) B (coherent χ j) =
      sumPair B (drop i) (drop j) (fun p q => χ p * χ q) := by
  simp only [pair,sumPair,coherent,star_sum,Finset.sum_mul,star_smul,star_trivial,
    Matrix.smul_mul]
  simp only [Finset.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul]

def diff (o : α → Cell L) (χ : α → ℝ) (a : Cell L) (p q : α) :=
  χ p * χ q + rightOut χ (leftOut χ (matchAt o a)) p q - matchAt o a p q

theorem kinetic_diff (o : α → Cell L) (χ : α → ℝ) (M : Mat L) :
    kinetic o χ M - shared o drop M = weighted (diff o χ) M := by
  simp only [kinetic,LinearMap.add_apply,form_eq,shared_pairs,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,weighted]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sum_left_out,sum_right_out]
  change pair _ _ _ + _ - _ = _
  rw [pair_coherent]
  simp only [sumPair,diff,sub_smul,add_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

end Patch
/-! ## A normalized tent on a torus, extended by zero -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}

structure Profile (o : α → Cell L) (χ : α → ℝ) (k : ℕ) : Prop where
  pos : 1 ≤ k
  inj : Function.Injective o
  size : ∀ p, cd 0 (o p) ≤ 2*k
  norm : Normal χ
  height : ∀ p, |χ p| ≤ 2 / k
  slope : ∀ a p, |χ p - pick o χ (a + o p)| ≤ (cd 0 a : ℝ) / k^2

abbrev Modes (L : ℕ) [NeZero L] (k : ℕ) := ↥(box L (2*k))

def tent (k : ℕ) (i : Cell L) := max (2*(k:ℝ) - (cd 0 i : ℝ)) 0

def length (L : ℕ) [NeZero L] (k : ℕ) :=
  Real.sqrt (∑ p : Modes L k, tent k p.val ^ 2)

def wave (L : ℕ) [NeZero L] (k : ℕ) (p : Modes L k) :=
  tent k p.val / length L k

theorem box_lower (hl : k ≤ L) : k^2 ≤ (box L k).card := by
  have hb (i : Fin k) : ringDist 0 ((i.val : ℕ) : ZMod L) ≤ k := by
    rw [ringDist,sub_zero,ZMod.val_natCast_of_lt (i.isLt.trans_le hl)]
    exact (min_le_right ..).trans i.isLt.le
  let G : Fin k × Fin k → ↥(box L k) := fun v =>
    ⟨(v.1.val,v.2.val),mem_box.mpr (max_le (hb v.1) (hb v.2))⟩
  have h (i j : Fin k) (he : (i.val : ZMod L) = j.val) : i = j := by
    have := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hl),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hl)] at this
    exact Fin.ext this
  have hi : Function.Injective G := by
    intro x y e
    have t := congrArg Subtype.val e
    exact Prod.ext (h _ _ (congrArg Prod.fst t)) (h _ _ (congrArg Prod.snd t))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,sq] using Fintype.card_le_of_injective G hi

theorem length_lower (hl : k ≤ L) : (k:ℝ)^2 ≤ length L k := by
  apply Real.le_sqrt_of_sq_le
  rw [← Finset.sum_subtype (box L (2*k)) (fun _ => Iff.rfl) (fun i => tent k i ^ 2)]
  calc
    _ = (k:ℝ)^2 * (k:ℝ)^2 := sq _
    _ ≤ ∑ _ ∈ box L k, (k:ℝ)^2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast box_lower hl) (sq_nonneg _)
    _ ≤ ∑ i ∈ box L k, tent k i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h : (cd 0 i : ℝ) ≤ k := by exact_mod_cast mem_box.mp hi
      exact pow_le_pow_left₀ (by positivity) ((show (k:ℝ) ≤ 2*k - cd 0 i by
        linarith).trans (le_max_left _ _)) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi =>
      mem_box.mpr ((mem_box.mp hi).trans (by omega))) (fun i _ _ => sq_nonneg _)

theorem wave_pick (i : Cell L) :
    pick Subtype.val (wave L k) i = tent k i / length L k := by
  by_cases h : i ∈ box L (2*k)
  · exact pick_at Subtype.val_injective (wave L k) ⟨i,h⟩
  have hn : i ∉ Set.range (Subtype.val : Modes L k → Cell L) := by
    rintro ⟨p,rfl⟩
    exact h p.property
  have he : 2*(k:ℝ) ≤ (cd 0 i : ℝ) := by
    exact_mod_cast (lt_of_not_ge (mt mem_box.mpr h)).le
  rw [pick_off hn,tent,max_eq_right (sub_nonpos.mpr he),zero_div]

theorem tent_lipschitz (k : ℕ) (i j : Cell L) :
    |tent k i - tent k j| ≤ (cd i j : ℝ) := by
  have h₁ : (cd 0 i : ℝ) ≤ cd 0 j + (cd i j : ℝ) := by
    rw [cd_symm i j]; exact_mod_cast cd_tri 0 j i
  have h₂ : (cd 0 j : ℝ) ≤ cd 0 i + (cd i j : ℝ) := by exact_mod_cast cd_tri 0 i j
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem wave_profile (hk : 1 ≤ k) (hl : k ≤ L) :
    Profile Subtype.val (wave L k) k := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hc := length_lower hl
  have hn : 0 < length L k := lt_of_lt_of_le (by positivity) hc
  refine ⟨hk,Subtype.val_injective,fun p => mem_box.mp p.property,?_,?_,?_⟩
  · have he : length L k ^ 2 = ∑ p : Modes L k, tent k p.val ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [Normal,wave,div_pow,← Finset.sum_div,← he,div_self (by positivity :
      length L k ^ 2 ≠ 0)]
  · intro p
    rw [wave,abs_div,abs_of_pos hn,tent,abs_of_nonneg (le_max_right _ _)]
    apply (div_le_div₀ (show 0 ≤ 2*(k:ℝ) by positivity)
      (max_le (sub_le_self _ (by positivity)) (by positivity)) (by positivity) hc).trans_eq
    field_simp
  intro a p
  rw [wave_pick,wave,← sub_div,abs_div,abs_of_pos hn]
  have h := tent_lipschitz k p.val (a+p.val)
  rw [add_comm,cd_offset,add_comm p.val a] at h
  exact div_le_div₀ (by positivity) h (by positivity) hc

end Patch

end Offsets

section Columns

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}

omit [DecidableEq α]

theorem Profile.card (h : Profile o χ k) : Fintype.card α ≤ (2*(2*k)+1)^2 := by
  let f : α → Modes L k := fun p => ⟨o p,mem_box.mpr (h.size p)⟩
  have hf : Function.Injective f := fun _ _ e => h.inj (congrArg Subtype.val e)
  apply (Fintype.card_le_of_injective f hf).trans
  rw [Fintype.card_coe]
  exact box_size _ _

theorem Profile.cast_card (h : Profile o χ k) : (Fintype.card α : ℝ) ≤ 25*(k:ℝ)^2 := by
  have he : Fintype.card α ≤ 25*k^2 := h.card.trans (by
    have hk := h.pos
    nlinarith [Nat.pow_le_pow_left (show 2*(2*k)+1 ≤ 5*k by omega) 2])
  exact_mod_cast he

omit [NeZero L] in
theorem left_match (o : α → Cell L) (χ : α → ℝ) (a : Cell L) (q : α) :
    (∑ p, matchAt o a p q * χ p) = pick o χ (a+o q) := by
  simp only [matchAt,pick,ite_mul,one_mul,zero_mul]

omit [NeZero L] in
theorem right_match (o : α → Cell L) (χ : α → ℝ) (a : Cell L) (p : α) :
    (∑ q, matchAt o a p q * χ q) = pick o χ (-a+o p) := by
  have he (q : α) : o p = a + o q ↔ o q = -a + o p := by
    constructor <;> intro h <;> rw [h] <;> abel
  simp only [matchAt,pick,ite_mul,one_mul,zero_mul,he]

def slip (o : α → Cell L) (χ : α → ℝ) (a : Cell L) :=
  ∑ q, (χ q - pick o χ (a+o q)) * χ q

omit [NeZero L] in
theorem diff_eq (o : α → Cell L) (hn : Normal χ) (a : Cell L) (p q : α) :
    diff o χ a p q =
      χ p * (χ q - pick o χ (a + o q)) + χ q * (χ p - pick o χ (-a + o p))
      - χ q * χ p * slip o χ a := by
  simp only [diff,leftOut,rightOut,slip,left_match,sub_mul,Finset.sum_sub_distrib,
    right_match,mul_assoc,← Finset.mul_sum,← sq,show ∑ q, χ q ^ 2 = 1 from hn]
  ring

theorem Profile.slip (h : Profile o χ k) (a : Cell L) :
    |Patch.slip o χ a| ≤ 50 * (cd 0 a : ℝ) / k := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.pos
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : α, ((cd 0 a : ℝ)/k^2) * (2/k) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [abs_mul]
      exact mul_le_mul (h.slope a p) (h.height p) (abs_nonneg _) (by positivity)
    _ ≤ 25*(k:ℝ)^2 * (((cd 0 a : ℝ)/k^2) * (2/k)) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h.cast_card (by positivity)
    _ = _ := by field_simp; ring

theorem Profile.diff (h : Profile o χ k) (a : Cell L) (p q : α) :
    |Patch.diff o χ a p q| ≤ 204 * (cd 0 a : ℝ) / k^3 := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.pos
  have he := h.slope (-a) p
  rw [cd_neg] at he
  rw [diff_eq o h.norm]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul]
  apply (add_le_add (add_le_add
    (mul_le_mul (h.height _) (h.slope a _) (abs_nonneg _) (by positivity))
    (mul_le_mul (h.height _) he (abs_nonneg _) (by positivity)))
    (mul_le_mul (mul_le_mul (h.height _) (h.height _) (abs_nonneg _) (by positivity))
      (h.slip _) (abs_nonneg _) (by positivity))).trans_eq
  field_simp
  ring

end Patch
/-! ## Exact number changes of a translated hop -/

namespace Flow
variable {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
  {F : Tests L d} {p : Label L} {r : Cell L} {A B : Op d}

theorem Graded.add (h : Graded F p r A) (k : Graded F p r B) :
    Graded F p r (A+B) := by
  simpa only [sub_zero,zero_sub,sub_neg_eq_add] using h.sub ((Graded.zero F p r).sub k)

theorem Graded.sum {ι : Type} {s : Finset ι} {f : ι → Op d}
    (h : ∀ i ∈ s, Graded F p r (f i)) : Graded F p r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Graded.zero ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem Neutral.add (h : Neutral F A) (k : Neutral F B) : Neutral F (A+B) :=
  ((h.graded 0).add (k.graded _)).neutral

theorem Neutral.scale (h : Neutral F A) (r : ℝ) : Neutral F (r • A) :=
  ((h.graded 0).scale r).neutral

end Flow

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}

theorem drop_sign (b i : Cell L) (p : α) : Cross (sign α b) (drop i p) (δ i b) := by
  by_cases h : i = b
  · subst i
    rw [δ_self,cross_one,sign,sub_mul,add_mul,mul_sub,mul_add,empty_drop,drop_empty,
      one_mul,mul_one]
    abel
  rw [δ,ite_eq_right h,cross_zero]
  have hc : Commute (drop i p) (empty α b) := slot_comm h _ _ _ _
  exact ((hc.add_right hc).sub_right (Commute.one_right _)).symm

theorem tag_drop (b i : Cell L) (p : α) : Cross (tagged α b) (drop i p) (δ i b) :=
  Cross.comm_mul_left (copy_drop _ _ _) (drop_sign _ _ _)

theorem tag_pair (h : Arc i j A) (b : Cell L) (p q : α) :
    Commute (ghost α b) (pair (drop i p) (copy α A) (drop j q)) := by
  have hc : Cross (tagged α b) (copy α A) (δ i b + δ j b) := by
    apply Cross.mul_left_comm _ (copy_sign _ _).symm
    simpa only [Cross,map_mul,map_smul] using congrArg (copy α)
      (show az b * A = _ from (h.dimer b).symm)
  have he : δ i b + (δ i b + δ j b) + δ j b = 0 := by rw [← add_assoc,bit_pair,
    zero_add,bit_pair]
  have ht : Cross (tagged α b) (star (drop i p)) (δ i b) :=
    (tag_drop b i p).star_right (tagged_reflect α b).herm
  have hh := (ht.mul_right hc).mul_right (tag_drop b j q)
  rw [he,cross_zero] at hh
  exact (accept_commute hh.symm.neg_right).symm

theorem occ_drop (i j : Cell L) (p q : α) :
    ⁅occupied i p, drop j q⁆ = if p = q then (if i = j then -drop j q else 0) else 0 := by
  by_cases e : i = j
  · subst j
    by_cases he : p = q
    · subst q
      simp [Ring.lie_def,occupied,drop,slot_mul]
    simp [Ring.lie_def,occupied,drop,slot_mul,he,Ne.symm he]
  simp [e,Ring.lie_def,(show Commute (occupied i p) (drop j q) from slot_comm e _ _ _ _).eq]

def hit (i j : Cell L) : ℤ := if i = j then 1 else 0

theorem particle_drop (o : α → Cell L) (b i : Cell L) (p : α) :
    Change (particles o b) (drop i p) (-hit b (i+o p)) := by
  rw [Change,particles,Ring.lie_def,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [← Ring.lie_def,occ_drop,Fintype.sum_ite_eq',hit,sub_eq_iff_eq_add]
  split <;> simp

theorem particle_pair (o : α → Cell L) (b i j : Cell L) (p q : α) (A : Obs L) :
    Change (particles o b) (pair (drop i p) (copy α A) (drop j q))
      (hit b (i+o p) - hit b (j+o q)) := by
  have he : Change (particles o b) (copy α A) 0 :=
    change_zero.mpr (Commute.sum_left _ _ _ fun _ _ => (copy_occ _ _ _).symm)
  have hh := (particle_drop o b i p).adjoint (particle_count o b).1.posSemidef.isHermitian
  rw [neg_neg] at hh
  simpa only [pair,add_zero,sub_eq_add_neg] using (hh.mul he).mul (particle_drop o b j q)

theorem pair_change (o : α → Cell L) (b : Cell L) (p q : α) (h : Arc i j A) :
    Change (num o b) (pair (drop i p) (copy α A) (drop j q))
      (hit b (i+o p) - hit b (j+o q)) := by
  rw [num,Change,Ring.lie_def,add_mul,mul_add,(tag_pair h b p q).eq,add_sub_add_left_eq_sub]
  exact particle_pair o b _ _ _ _ _

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}

def lowerAt (o : α → Cell L) (b : Cell L) (p : α) := drop (b-o p) p

def column (o : α → Cell L) (b t : Cell L) (I : Finset (α × α)) (B : α × α → Obs L) :=
  ∑ z ∈ I, pair (lowerAt o t z.1) (copy α (B z)) (lowerAt o b z.2)

def Arcs (o : α → Cell L) (b t : Cell L) (I : Finset (α × α)) (B : α × α → Obs L) :=
  ∀ z ∈ I, Arc (t-o z.1) (b-o z.2) (B z)

theorem copy_star_drop (A : Obs L) (i : Cell L) (p : α) :
    Commute (copy α A) (star (drop i p)) :=
  Commute.star_right (by rw [← map_star]; exact copy_drop _ _ _)

theorem copy_pair {B : Obs L} (h : Commute B A) (i j : Cell L) (p q : α) :
    Commute (copy α B) (pair (drop i p) (copy α A) (drop j q)) :=
  ((copy_star_drop _ _ _).mul_right (h.map _)).mul_right (copy_drop _ _ _)

theorem column_grade (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) (h : Arcs o b (b+u) I B) :
    Graded (tests hd hm hL) (transfer u) b (column o b (b+u) I B) := by
  apply Graded.sum
  intro z hz
  have ha := h z hz
  constructor
  · intro i
    have hh := pair_change o i z.1 z.2 ha
    rw [sub_add_cancel,sub_add_cancel] at hh
    have e : i-b = u ↔ i = b+u := by rw [sub_eq_iff_eq_add,add_comm]
    simpa only [tests,transfer,sub_eq_zero,e,hit,lowerAt] using hh
  · intro i
    exact cross_zero.mpr (copy_pair (ha.flux hL i).symm _ _ _ _)
  intro s
  have hh := ha.path (loop_path s.1 s.2)
  rw [overlap,bit_pair,cross_zero] at hh
  exact cross_zero.mpr (copy_pair hh.symm _ _ _ _)

theorem lower_kill (h : num o b * X = 0) (p : α) : lowerAt o b p * X = 0 := by
  have he := ((num_zero _ _).mp h).2 p
  have hp : lowerAt o b p * occupied (b-o p) p = lowerAt o b p := by
    simp [lowerAt,drop,occupied,slot_mul]
  rw [← hp,mul_assoc,he,mul_zero]

theorem column_kill (h : num o b * X = 0) :
    column o b t I B * X = 0 := by
  simp only [column,pair,Finset.sum_mul,mul_assoc,lower_kill h,mul_zero,Finset.sum_const_zero]

theorem column_vac (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m) (hL : 2 ≤ L)
    (b t : Cell L) (I : Finset (α × α)) (B : α × α → Obs L) :
    Kills (tests hd hm hL).Pi (column o b t I B) := by
  have hz (j : Cell L) : num o j * (tests hd hm hL).Pi = 0 :=
    (tests hd hm hL).num_Pi j
  refine ⟨column_kill (hz _),?_⟩
  have hh (p : α) : (tests hd hm hL).Pi * star (lowerAt o t p) = 0 := by
    simpa only [star_mul,star_zero,(tests hd hm hL).pi_proj.isSelfAdjoint.star_eq] using
      congrArg star (lower_kill (hz t) p)
  simp only [column,pair,Finset.mul_sum,← mul_assoc,hh,zero_mul,Finset.sum_const_zero]

theorem drop_norm (i : Cell L) (p : α) : ‖drop i p‖ ≤ 1 := by
  have h := IsStarProjection.norm_le _ (occupied_proj i p)
  rw [← star_drop,CStarRing.norm_star_mul_self] at h
  exact le_of_sq_le_sq (by simpa only [sq,one_mul] using h) zero_le_one

theorem pair_norm (A : Obs L) (i j : Cell L) (p q : α) :
    ‖pair (drop i p) (copy α A) (drop j q)‖ ≤ ‖A‖ := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (drop_norm _ _)).trans
  apply (norm_mul_le _ _).trans
  rw [norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (drop_norm _ _)).trans
    (NonUnitalStarAlgHom.norm_apply_le (copy α) _)

theorem column_norm (o : α → Cell L) (b t : Cell L)
    (hv : 0 ≤ v) (h : ∀ z ∈ I, ‖B z‖ ≤ v) :
    ‖column o b t I B‖ ≤ (Fintype.card α : ℝ)^2 * v := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ v fun z hz =>
    (pair_norm _ _ _ _ _).trans (h z hz)).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hv
  have hh := Finset.card_le_univ I
  rw [Fintype.card_prod,← sq] at hh
  exact_mod_cast hh

end Patch

end Columns

section ColumnNorm

/-! ## A column estimate using injective row and column indices -/

namespace Patch
open scoped MatrixOrder
section Stack
variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

def stack (X : ι → Op D) : Matrix (ι × D) D ℂ :=
  Matrix.of fun i j => X i.1 i.2 j

omit [DecidableEq D] [DecidableEq ι] in
theorem stack_product (X Y : ι → Op D) :
    (stack X)ᴴ * stack Y = ∑ i, star (X i) * Y i := by
  ext a b
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.star_apply,stack,of_apply]

omit [DecidableEq ι] in
theorem stack_sq (X : ι → Op D) : ‖stack X‖ ^ 2 = ‖∑ i, star (X i) * X i‖ := by
  rw [← stack_product,Matrix.l2_opNorm_conjTranspose_mul_self,sq]

omit [DecidableEq ι] in
theorem stack_le {X : ι → Op D} {A : Op D} {c : ℝ}
    (hc : 0 ≤ c) (h : (∑ i, star (X i) * X i) ≤ c • (star A * A)) :
    ‖stack X‖ ^ 2 ≤ c * ‖A‖ ^ 2 := by
  rw [stack_sq]
  apply (CStarAlgebra.norm_le_norm_of_le_of_nonneg h
    (Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _)).trans_eq
  rw [norm_smul,Real.norm_of_nonneg hc,CStarRing.norm_star_mul_self,sq]

omit [Fintype ι] [DecidableEq ι] in
theorem weighted_square {X B : Op D} {v : ℝ} (h : ‖B‖ ≤ v) :
    star (B * X) * (B * X) ≤ v^2 • (star X * X) := by
  rw [star_mul,← mul_assoc,mul_assoc (star X) (star B)]
  apply (CStarAlgebra.star_left_conjugate_le_norm_smul X (star B * B)
    (by rw [IsSelfAdjoint,star_mul,star_star])).trans
  rw [CStarRing.norm_star_mul_self,← sq]
  exact smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (star_mul_self_nonneg X)

theorem column_cauchy {X Y B : ι → Op D} {A Z : Op D} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : ∀ i, ‖B i‖ ≤ v)
    (hX : (∑ i, star (X i) * X i) ≤ u • (star A * A))
    (hY : (∑ i, star (Y i) * Y i) ≤ u • (star Z * Z)) :
    ‖∑ i, star (X i) * (B i * Y i)‖ ≤ ‖A‖ * (v*u*‖Z‖) := by
  have hW : (∑ i, star (B i * Y i) * (B i * Y i)) ≤ (v^2*u) • (star Z * Z) := by
    rw [mul_smul]
    apply le_trans _ (smul_le_smul_of_nonneg_left hY (sq_nonneg _))
    rw [Finset.smul_sum]
    exact Finset.sum_le_sum fun i _ => weighted_square (hB i)
  rw [← stack_product X (fun i => B i * Y i)]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (mul_le_mul (stack_le hu hX) (stack_le (X := fun i => B i * Y i)
    (by positivity : 0 ≤ v^2*u) hW) (sq_nonneg _) (by positivity)).trans_eq
  ring

end Stack
end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}

theorem index_sum {ι : Type} [Fintype ι] {f : ι → α} (hf : Function.Injective f)
    (o : α → Cell L) (b : Cell L) :
    (∑ z, star (lowerAt o b (f z)) * lowerAt o b (f z)) ≤ num o b := by
  simp only [lowerAt,star_drop]
  apply le_trans _ (le_add_of_nonneg_left (ghost_proj α b).nonneg :
    particles o b ≤ num o b)
  rw [← Finset.sum_image (f := fun p => occupied (b-o p) p) hf.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => (occupied_proj _ _).nonneg

theorem index_sq {ι : Type} [Fintype ι] {f : ι → α} (hf : Function.Injective f)
    (h : num o b * X = r • X) (hle : r ≤ v) :
    (∑ z, star (lowerAt o b (f z) * X) * (lowerAt o b (f z) * X)) ≤ v • (star X * X) := by
  have he := star_left_conjugate_le_conjugate (index_sum hf o b) X
  rw [mul_assoc (star X) (num o b),h,Matrix.mul_smul] at he
  apply le_trans _ (he.trans (smul_le_smul_of_nonneg_right hle (star_mul_self_nonneg X)))
  simp only [star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc,le_refl]

theorem column_sector {a c : ℝ} (hv : 0 ≤ v) (hB : ∀ z ∈ I, ‖B z‖ ≤ v)
    (hf : Function.Injective (fun z : ↥I => z.val.1))
    (hg : Function.Injective (fun z : ↥I => z.val.2))
    (ha : num o t * (column o b t I B * X) = a • (column o b t I B * X))
    (hc : num o b * X = c • X) (hp : 0 ≤ r) (he : a ≤ r) (he' : c ≤ r) :
    ‖column o b t I B * X‖ ≤ v*r*‖X‖ := by
  let U := column o b t I B * X
  have hb (z : ↥I) : ‖copy α (B z.val)‖ ≤ v :=
    (NonUnitalStarAlgHom.norm_apply_le _ _).trans (hB _ z.property)
  have hw := column_cauchy hp hv hb (index_sq hf ha he) (index_sq hg hc he')
  have hu : star U * U =
      ∑ z : ↥I, star (lowerAt o t z.val.1 * U) * (copy α (B z.val) *
        (lowerAt o b z.val.2 * X)) := by
    conv_lhs => rhs; unfold U column
    rw [← Finset.sum_subtype I (fun _ => Iff.rfl) (fun z => star (lowerAt o t z.1 * U) *
      (copy α (B z) * (lowerAt o b z.2 * X)))]
    simp only [pair,Finset.mul_sum,Finset.sum_mul,star_mul,mul_assoc]
  change ‖∑ z : ↥I, star (lowerAt o t z.val.1 * U) * (copy α (B z.val) *
    (lowerAt o b z.val.2 * X))‖ ≤ ‖U‖ * (v*r*‖X‖) at hw
  rw [← hu,CStarRing.norm_star_mul_self] at hw
  by_cases h : U = 0
  · change ‖U‖ ≤ _
    rw [h,norm_zero]
    positivity
  exact le_of_mul_le_mul_left hw (norm_pos_iff.mpr h)

theorem shifted {D : Type} [Fintype D] {X A N : Op D} {a : ℝ} {k : ℤ}
    (hh : Change N A k) (hk : (k:ℝ) ≤ 1) (he : N * X = a • X) :
    ∃ a' : ℝ, a' ≤ a+1 ∧ N * (A * X) = a' • (A * X) := by
  refine ⟨a + (k:ℝ),add_le_add le_rfl hk,?_⟩
  have hh' := congrArg (· * X) (show ⁅N,A⁆ = (k:ℝ) • A from hh)
  rw [Ring.lie_def,sub_mul,mul_assoc,mul_assoc,he,Matrix.mul_smul,Matrix.smul_mul] at hh'
  rw [add_smul,add_comm (a • _)]
  exact sub_eq_iff_eq_add.mp hh'

omit [NeZero L] in
theorem transfer_le (u i : Cell L) : ((transfer u).k i : ℝ) ≤ 1 := by
  dsimp [transfer]
  split_ifs <;> norm_num

theorem change_target {a : ℝ} (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) (h : Arcs o b (b+u) I B) (he : num o (b+u) * X = a • X) :
    ∃ a' : ℝ, a' ≤ a+1 ∧ num o (b+u) * (column o b (b+u) I B * X) =
      a' • (column o b (b+u) I B * X) := by
  exact shifted ((column_grade hd hm hL h).particle (b+u)) (transfer_le _ _) he

theorem columns_small {a c : ℝ} (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) (h : Arcs o b (b+u) I B) (hv : 0 ≤ v) (hB : ∀ z ∈ I, ‖B z‖ ≤ v)
    (hf : Function.Injective (fun z : ↥I => z.val.1))
    (hg : Function.Injective (fun z : ↥I => z.val.2)) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : num o (b+u) * X = a • X) (hs : num o b * X = c • X) :
    ‖column o b (b+u) I B * X‖ ≤ v*(a+c+1)*‖X‖ := by
  obtain ⟨a',he,ht'⟩ := change_target hd hm hL h ht
  exact column_sector hv hB hf hg ht' hs (by positivity) (by linarith) (by linarith)

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}

theorem column_hop (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) {D : Cell L → α × α → Obs L}
    (h : ∀ b, Arcs o b (b+u) I (D b)) (hv : 0 ≤ v) (hB : ∀ b z, z ∈ I → ‖D b z‖ ≤ v)
    (hf : Function.Injective (fun z : ↥I => z.val.1))
    (hg : Function.Injective (fun z : ↥I => z.val.2)) :
    Hop (tests hd hm hL) u (fun b => m • column o b (b+u) I (D b)) v
      ((Fintype.card α : ℝ)^2*v) := by
  have hm' : 0 ≤ m := zero_le_one.trans hm
  refine ⟨hv,by positivity,fun b => (column_grade hd hm hL (h b)).scale _,?_,?_,?_,?_⟩
  · intro b
    rw [norm_smul,Real.norm_of_nonneg hm']
    exact mul_le_mul_of_nonneg_left (column_norm o _ _ hv (hB b)) hm'
  · intro b
    have hk := column_vac hd hm hL b (b+u) I (D b)
    exact ⟨by rw [Matrix.smul_mul,hk.1,smul_zero],by rw [Matrix.mul_smul,hk.2,smul_zero]⟩
  · intro b Z hz
    rw [Matrix.smul_mul,column_kill (show num o b * Z = 0 from hz),smul_zero]
  intro b Z a c ha hc ht hs
  rw [Matrix.smul_mul,norm_smul,Real.norm_of_nonneg hm',mul_assoc,mul_assoc]
  simpa only [tests,mul_assoc] using mul_le_mul_of_nonneg_left
    (columns_small hd hm hL (h b) hv (hB b) hf hg ha hc ht hs) hm'

theorem column_support (o : α → Cell L) (b t : Cell L)
    (h : ∀ z ∈ I, t-o z.1 ∈ S ∧ b-o z.2 ∈ S ∧ On S (B z)) :
    Here S (column o b t I B) := by
  refine here_sum fun z hz => ?_
  obtain ⟨hi,hj,hz⟩ := h z hz
  exact (((here_slot hi _ _).star).mul (here_up _ hz)).mul (here_slot hj _ _)

end Patch

end ColumnNorm

section Routes

/-! ## Decomposing one displacement into matchings -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}
  {W : Cell L → α → α → ℝ} {l : Cell L}

def routing (o : α → Cell L) (l : Cell L) : Finset (α × α) :=
  Finset.univ.filter fun z => o z.1 - o z.2 = l

omit [NeZero L] [DecidableEq α] in
@[simp] theorem mem_routing {z : α × α} :
    z ∈ routing o l ↔ o z.1 - o z.2 = l := by simp [routing]

omit [NeZero L] [DecidableEq α] in
theorem row_inj (ho : Function.Injective o) (l : Cell L) :
    Function.Injective (fun z : ↥(routing o l) => z.val.1) := by
  intro z w e
  have h := (mem_routing.mp z.property).trans (mem_routing.mp w.property).symm
  rw [show z.val.1 = w.val.1 from e] at h
  exact Subtype.ext (Prod.ext e (ho (sub_right_injective h)))

omit [NeZero L] [DecidableEq α] in
theorem col_inj (ho : Function.Injective o) (l : Cell L) :
    Function.Injective (fun z : ↥(routing o l) => z.val.2) := by
  intro z w e
  have h := (mem_routing.mp z.property).trans (mem_routing.mp w.property).symm
  rw [show z.val.2 = w.val.2 from e] at h
  exact Subtype.ext (Prod.ext (ho (sub_left_injective h)) e)

def entries (o : α → Cell L) (W : Cell L → α → α → ℝ) (M : Mat L)
    (a l b : Cell L) (z : α × α) :=
  (2 * W a z.1 z.2) • rep L M (b+(l-a)-o z.1) (b-o z.2)

def route (o : α → Cell L) (W : Cell L → α → α → ℝ) (M : Mat L)
    (m : ℝ) (a l : Cell L) : Family L (World L α) :=
  fun b => m • column o b (b+(l-a)) (routing o l) (entries o W M a l b)

theorem strips_weighted (W : Cell L → α → α → ℝ) (h : Strip M n S a) :
    weighted W M =
      ∑ z : α × α, ∑ i, W a z.1 z.2 •
        pair (drop i z.1) (copy α (rep L M i (i+a))) (drop (i+a) z.2) := by
  rw [weighted,Finset.sum_comm (s := Finset.univ (α := α × α))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (i+a),add_comm i a,add_sub_cancel_right,Fintype.sum_prod_type]
  · rw [add_comm a i]; rfl
  intro j hj
  rw [rep_zero (h.off i j hj)]
  simp [sumPair,pair]

theorem route_at (o : α → Cell L) (W : Cell L → α → α → ℝ) (M : Mat L)
    (m : ℝ) (a l : Cell L) :
    (∑ b, route o W M m a l b) = (m*2) •
      (∑ z ∈ routing o l, ∑ i, W a z.1 z.2 •
        pair (drop i z.1) (copy α (rep L M i (i+a))) (drop (i+a) z.2)) := by
  rw [mul_smul]
  simp only [route,column]
  rw [← Finset.smul_sum,Finset.sum_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.subRight (o z.2+a)) (fun _ => by simp) ?_
  intro b _
  change _ = (2:ℝ) • W a z.1 z.2 • pair (drop (b-(o z.2+a)) _)
    (copy α (rep L M (b-(o z.2+a)) (b-(o z.2+a)+a)))
    (drop (b-(o z.2+a)+a) _)
  have he : b+(l-a)-o z.1 = b-(o z.2+a) := by rw [← mem_routing.mp hz]; abel
  rw [entries,lowerAt,lowerAt,he,show b-(o z.2+a)+a = b-o z.2 by abel,
    map_real,pair,pair,Matrix.mul_smul,Matrix.smul_mul,mul_smul]

theorem route_sum (hd : ∀ p, cd 0 (o p) ≤ R) (W : Cell L → α → α → ℝ)
    (m : ℝ) (h : Strip M n S a) :
    (m*2) • weighted W M = ∑ l ∈ box L (2*R), ∑ b, route o W M m a l b := by
  simp only [route_at]
  rw [← Finset.smul_sum,strips_weighted W h]
  congr 1
  symm
  apply Finset.sum_fiberwise_of_maps_to (g := fun z : α × α => o z.1 - o z.2)
  intro z _
  rw [mem_box,cd_diff]
  have hu := cd_tri (o z.2) 0 (o z.1)
  rw [cd_symm _ 0] at hu
  exact hu.trans (by rw [two_mul]; exact Nat.add_le_add (hd _) (hd _))

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}
  {W : Cell L → α → α → ℝ} {l : Cell L}

theorem translated_halo (hp : cd 0 i ≤ R) (b : Cell L) (S : Finset (Cell L)) :
    moveBy (b-i) S ⊆ halo (2*R+2) (moveBy b S) := by
  intro j hj
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
  refine mem_halo.mpr ⟨b+s,Finset.mem_image_of_mem _ hs,?_⟩
  rw [show b-i+s = b+s+(-i) by abel,cd_offset,cd_neg]
  omega

theorem route_support (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) (h : Strip M n S a) (l : Cell L) (W : Cell L → α → α → ℝ) :
    Supported (tests hd hm hL).net (moveBy (l-a) S) (route o W M m a l) := by
  intro b
  rw [move_move]
  apply (chart hd hm hL).include_halo
  apply Here.real
  apply column_support
  intro z hz
  have he : b-o z.2 = b+(l-a)-o z.1 + a := by rw [← mem_routing.mp hz]; abel
  have ht := translated_halo (hd z.1) (b+(l-a)) S
  rw [entries,he]
  refine ⟨ht ?_,ht ?_,((h.inside _).mono ht).smul _⟩
  · simpa only [add_zero,moveBy] using Finset.mem_image_of_mem (b+(l-a)-o z.1 + ·) h.start
  exact Finset.mem_image_of_mem _ h.finish

theorem route_hop (ho : Function.Injective o) (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) (M : Mat L) (l : Cell L) (hv : 0 ≤ v) (h : ∀ p q, |W a p q| ≤ v) :
    Hop (tests hd hm hL) (l-a) (route o W M m a l) (2*v*‖M‖)
      ((Fintype.card α : ℝ)^2 * (2*v*‖M‖)) := by
  refine column_hop hd hm hL (D := entries o W M a l) ?_ (by positivity) ?_
    (row_inj ho _) (col_inj ho _)
  · intro b z _
    rw [entries,← Complex.coe_smul]
    exact (rep_arc M _ _).smul _
  intro b z _
  rw [entries,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h _ _) (by norm_num)) (rep_entry _ _ _)
    (norm_nonneg _) (by positivity)

theorem route_size (h : Strip M n S a) (l : Cell L) {D : ℕ} (hd : 0 < D) :
    Size D (moveBy (l-a) S) (n+1) :=
  Size.of_shape hd (h.shape.move _) (Finset.Nonempty.image ⟨_,h.start⟩ _)

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}
  {W : Cell L → α → α → ℝ} {l : Cell L}
  {μ δ s w C T : ℝ}
open Real

def tariff (μ δ : ℝ) := 2*factor 3 μ / δ

theorem tariff_pos (hμ : 0 < μ) (hδ : 0 < δ) : 0 < tariff μ δ := by
  have := factor_pos 3 hμ
  unfold tariff
  positivity

theorem route_price (hμ : 0 < μ) (hδ : 0 < δ) (hs : 0 ≤ s)
    (ht : exp (2*μ*n)*‖M‖ ≤ w) :
    price 2 μ (n+1) (2*(s*(n+1:ℕ))*‖M‖) ≤ δ*(tariff μ δ*s*w) := by
  calc
    _ = (2*s)*price 3 μ (n+1) ‖M‖ := by unfold price; ring
    _ ≤ (2*s)*(factor 3 μ*w) := mul_le_mul_of_nonneg_left
        ((price_bound 3 n hμ (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left ht (factor_pos _ hμ).le)) (by positivity)
    _ = _ := by unfold tariff; field_simp

theorem route_prices {d v z : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d)
    (he : price 2 μ (n+1) v ≤ δ*z) (hz : 0 ≤ z) (hc : d*δ ≤ C) :
    price 0 μ (n+1) v ≤ δ*z ∧ price 2 μ (n+1) (d*v) ≤ C*z := by
  constructor
  · apply le_trans _ he
    unfold price
    rw [pow_zero]
    gcongr
    exact one_le_pow₀ (by simp)
  rw [show price 2 μ (n+1) (d*v) = d*price 2 μ (n+1) v by unfold price; ring]
  exact (mul_le_mul_of_nonneg_left he hd).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hz)

theorem route_jump (ho : Function.Injective o) (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) (hμ : 0 < μ) (hδ : 0 < δ)
    (hc : (Fintype.card α : ℝ)^2 * δ ≤ C)
    (hs : 0 ≤ s) (hW : ∀ p q, |W a p q| ≤ s*(n+1:ℕ))
    (h : Strip M n S a) (ht : exp (2*μ*n)*‖M‖ ≤ w) (l : Cell L) :
    Budget (Jump (tests hd hm hL) μ δ C) (∑ b, route o W M m a l b)
      (tariff μ δ*s*w) := by
  have hw : 0 ≤ w := le_trans (by positivity) ht
  have hp := tariff_pos hμ hδ
  have he := route_prices (by positivity) (sq_nonneg _) (route_price hμ hδ hs ht)
    (by positivity) hc
  exact Budget.atom ⟨_,_,_,_,_,_,route_size h l (tests hd hm hL).net.pos,
    route_support hd hm hL h l W,route_hop ho hd hm hL M l (by positivity) hW,
    he.1,he.2,rfl⟩ (by positivity)

theorem multiplicity (L : ℕ) [NeZero L] (hk : 1 ≤ k) :
    ((box L (2*(2*k))).card : ℝ) ≤ 81*(k:ℝ)^2 := by
  have h : (box L (2*(2*k))).card ≤ 81*k^2 := (box_size _ _).trans (by
    nlinarith [Nat.pow_le_pow_left (show 2*(2*(2*k))+1 ≤ 9*k by omega) 2])
  exact_mod_cast h

theorem price_transfer (hp : Profile o χ k) (hm : 1 ≤ m) (hL : 2 ≤ L)
    (hμ : 0 < μ) (hδ : 0 < δ) (hc : (Fintype.card α : ℝ)^2 * δ ≤ C)
    (hs : 0 ≤ s) (hW : ∀ a p q, |W a p q| ≤ s*((cd 0 a:ℝ)+1))
    {U : Mat L →ₗ[ℝ] Op (World L α)} (hU : ∀ M, U M = weighted W M)
    (h : Thin (2*μ) M w) :
    Budget (Jump (tests hp.size hm hL) μ δ C) ((m*2) • U M)
      ((81*(k:ℝ)^2*(tariff μ δ*s))*w) := by
  have hz := tariff_pos hμ hδ
  apply Budget.map h (fun M => (m*2) • U M)
    ((continuous_const (y := m*2)).smul U.continuous_of_finiteDimensional)
    (by intros; rw [map_add,smul_add]) (by positivity)
  rintro A t ⟨n,S,a,ha,ht⟩ ht'
  have he (p q : α) : |W a p q| ≤ s*(n+1:ℕ) := by
    apply (hW a p q).trans
    apply mul_le_mul_of_nonneg_left _ hs
    exact_mod_cast Nat.add_le_add_right (ha.shape.diam _ ha.start _ ha.finish) 1
  rw [hU,route_sum hp.size W m ha]
  apply Budget.mono (Budget.finite_sum fun l _ =>
    route_jump hp.inj hp.size hm hL hμ hδ hc hs he ha ht l)
  rw [mul_assoc (81*_)]
  exact mul_le_mul_of_nonneg_right (multiplicity L hp.pos) (by positivity)

end Patch

end Routes

section ShortRange

/-! ## Splitting a positive matrix into a finite-range part and a thin tail -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}
  {W : Cell L → α → α → ℝ} {l : Cell L}
  {μ δ s w C T : ℝ}
open Real

open Filter Topology Estimates

def Close (R : ℕ) (M : Mat L) : Prop :=
  ∀ b i j, cd b i ≤ R → cd b j ≤ R → On (hood b (2*R+2)) (rep L M i j)

def entryMap (i j : Cell L) : Mat L →ₗ[ℂ] Obs L where
  toFun M := rep L M i j
  map_add' _ _ := by rw [map_add,Matrix.add_apply]
  map_smul' _ _ := by rw [map_smul,Matrix.smul_apply,RingHom.id_apply]

theorem closeCone (L : ℕ) [NeZero L] (R : ℕ) : Cone (fun M : Mat L => fun _ => Close R M) where
  zero := by intro b i j _ _; rw [map_zero,Matrix.zero_apply]; exact On.zero _
  add := by
    intro M N _ _ h g b i j hi hj
    rw [map_add,Matrix.add_apply]
    exact (h _ _ _ hi hj).add (g _ _ _ hi hj)
  mono h _ := h
  limit := by
    intro f c M _ h hf _ b i j hi hj r hr a
    have he : Tendsto (fun n => rep L (f n) i j) atTop (𝓝 (rep L M i j)) :=
      (entryMap i j).continuous_of_finiteDimensional.continuousAt.tendsto.comp hf
    exact tendsto_nhds_unique (he.mul_const (σ r a))
      ((he.const_mul (σ r a)).congr fun n => (h n b i j hi hj r hr a).symm.eq)

theorem close_strip (h : Strip M n S a) (hr : n ≤ R) : Close R M := by
  intro b i j hi _
  by_cases he : j = i+a
  · subst j
    refine (h.inside i).mono ?_
    intro u hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    apply mem_hood.mpr
    apply (cd_tri b i _).trans
    rw [cd_offset]
    have := h.shape.diam _ h.start _ hs
    omega
  rw [rep_zero (h.off i j he)]
  exact On.zero _

theorem Close.average (h : Close R M) : Close R ((1/2:ℝ) • (M+star M)) := by
  intro b i j hi hj
  rw [← Complex.coe_smul,map_smul,map_add,map_star,Matrix.smul_apply,Matrix.add_apply,
    Matrix.star_apply]
  exact ((h _ _ _ hi hj).add (h _ _ _ hj hi).adjoint).smul _

theorem split_matrix (R : ℕ) (hμ : 0 < μ) (h : Thin (3*μ) M w) :
    ∃ N, Thin (2*μ) N (exp (-μ*R)*w) ∧ Close R (M-N) := by
  have hc : ControlledCost (Thin (L := L) (2*μ)) :=
    ⟨1,zero_le_one,fun _ _ h => by rw [one_mul]; exact h.norm (by positivity)⟩
  have hx := liftCone (budgetCone (packet (2*μ))) hc (closeCone L R)
    continuous_id (fun _ _ => rfl) (exp_pos (-μ*R)).le zero_le_one
  apply hx.of_atoms h
  rintro A t ⟨n,S,a,ha,ht⟩ ht'
  by_cases he : n ≤ R
  · exact ⟨0,Thin.zero _ _ (by positivity),by
      rw [id,sub_zero]; exact close_strip ha he⟩
  refine ⟨A,Budget.atom ⟨_,_,_,ha,?_⟩ (by positivity),?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
    rw [← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ n by exact_mod_cast le_of_not_ge he) hμ.le]
  rw [id,sub_self]
  exact (closeCone L R).zero

theorem symmetric_split (R : ℕ) (hμ : 0 < μ) (h : Thin (3*μ) M w)
    (hM : star M = M) :
    ∃ N, star N = N ∧ Thin (2*μ) (M-N) (exp (-μ*R)*w) ∧ Close R N := by
  obtain ⟨E,he,hc⟩ := split_matrix R hμ h
  refine ⟨_,?_,?_,hc.average⟩
  · rw [star_smul,star_trivial,star_add,star_star,add_comm]
  rw [show M - (1/2:ℝ) • (M-E+star (M-E)) = (1/2:ℝ) • (E+star E) by
    rw [star_sub,hM]; module]
  exact ((he.add he.adjoint).scale _).mono (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith)

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}
  {W : Cell L → α → α → ℝ} {l : Cell L}
  {μ δ s w C T : ℝ}
open Real

structure Dimensions (k : ℕ) (ρ μ δ w : ℝ) : Prop where
  pos : 1 ≤ k
  tail : exp (-μ*(2*k:ℕ)) * w ≤ w / k^3
  room : w / (k:ℝ)^3 ≤ (1-ρ)/2
  budget : 81 * tariff μ δ * (205*w) ≤ k

theorem dimensions (hr : ρ < 1) (hμ : 0 < μ) (hw : 1 ≤ w) (δ : ℝ) :
    ∃ k, Dimensions k ρ μ δ w := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (max (24/μ^4)
    (max (2*w/(1-ρ)) (81*tariff μ δ*(205*w)))))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := show 1 ≤ (k:ℝ) ∧ 24/μ^4 ≤ k ∧
      2*w/(1-ρ) ≤ k ∧ 81*tariff μ δ*(205*w) ≤ k by simpa only [max_le_iff] using hk.le
  have hk' : (0:ℝ) < k := by linarith
  have he : (k:ℝ)^3 ≤ exp (μ*(2*k:ℕ)) := by
    apply le_trans _ (pow_div_factorial_le_exp (μ*(2*k:ℕ)) (by positivity) 4)
    norm_num
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp h₂)
      (show 0 ≤ (k:ℝ)^3 by positivity)
    linarith [show 0 ≤ μ^4 * (k:ℝ)^4 by positivity]
  refine ⟨k,by exact_mod_cast h₁,?_,?_,h₄⟩
  · rw [neg_mul,exp_neg,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) he
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hh := (div_le_iff₀ (by linarith)).mp h₃
  have hp : (k:ℝ) ≤ k^3 := le_self_pow₀ h₁ (by decide)
  linarith [mul_le_mul_of_nonneg_left hp (sub_pos.mpr hr).le]

def cap (k : ℕ) (w δ : ℝ) :=
  max ((25*(k:ℝ)^2)^2 * δ) (2*(1+(25*(k:ℝ)^2)^2*(w+1)))

structure LocalMatrix (R : ℕ) (N : Mat L) (γ w : ℝ) : Prop where
  inside : Close R N
  bound : ‖N‖ ≤ w + 1
  positive : ∀ g, γ • (1 : Op (Cell L)) ≤ N g

theorem Dimensions.cut (h : Dimensions k ρ μ δ w) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hg : γ ≤ (1-ρ)/2) (hM : star M = M) (hthin : Thin (3*μ) M w)
    (hlo : ∀ g, (1-ρ) • (1 : Op (Cell L)) ≤ M g) :
    ∃ N, LocalMatrix (2*k) N γ w ∧ Thin (2*μ) (M-N) (w/k^3) := by
  obtain ⟨N,he,ht,hc⟩ := symmetric_split (2*k) hμ hthin hM
  have hr := ht.mono h.tail
  have hn := hr.norm (by positivity)
  refine ⟨N,⟨hc,?_,?_⟩,hr⟩
  · rw [← sub_sub_cancel M N]
    exact (norm_sub_le _ _).trans (add_le_add (hthin.norm (by positivity)) (hn.trans
      (h.room.trans (by linarith))))
  intro g
  have hk : (M g - N g).IsHermitian := by
    change star (M-N) g = _
    rw [star_sub,hM,he,Pi.sub_apply]
  have hx := order_of_norm hk ((norm_le_pi_norm (M-N) g).trans hn)
  apply le_trans _ (sub_le_iff_le_add'.mp hx |> sub_le_iff_le_add.mpr)
  rw [le_sub_iff_add_le,← add_smul]
  exact (smul_le_smul_of_nonneg_right (by linarith [h.room] :
    γ + w / (k:ℝ)^3 ≤ 1-ρ) zero_le_one).trans (hlo g)

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}
  {W : Cell L → α → α → ℝ} {l : Cell L}
  {μ δ s w C T : ℝ}
open Real

def remainder (o : α → Cell L) (χ : α → ℝ) (m : ℝ) (M N : Mat L) :=
  (m*2) • (kinetic o χ M - shared o drop N)

omit [DecidableEq α] in
theorem Profile.allow (hp : Profile o χ k) (hδ : 0 ≤ δ) (hc : cap k w δ ≤ C) :
    (Fintype.card α : ℝ)^2 * δ ≤ C :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp.cast_card 2) hδ).trans
    ((le_max_left _ _).trans hc)

omit [DecidableEq α] in
theorem Profile.height_allow (hp : Profile o χ k) (hw : 1 ≤ w) (hc : cap k w δ ≤ C) :
    2*(1+(Fintype.card α : ℝ)^2*(w+1)) ≤ C := by
  apply le_trans _ ((le_max_right _ _).trans hc)
  gcongr
  exact hp.cast_card

theorem remainder_small (hp : Profile o χ k) (hm : 1 ≤ m) (hL : 2 ≤ L)
    (hμ : 0 < μ) (hδ : 0 < δ) (hc : cap k w δ ≤ C)
    (hb : Dimensions k ρ μ δ w) (h : Thin (3*μ) M w) (ht : Thin (2*μ) (M-N) (w/k^3)) :
    Hopping (tests hp.size hm hL) μ δ C (remainder o χ m M N) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast hp.pos
  have hg := hp.allow hδ.le hc
  have hw (a : Cell L) (p q : α) :
      |diff o χ a p q| ≤ 204/(k:ℝ)^3*((cd 0 a:ℝ)+1) := by
    apply (hp.diff a p q).trans
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  have h₁ := price_transfer hp hm hL hμ hδ hg (by positivity) hw
    (U := kinetic o χ - shared o drop) (kinetic_diff o χ) (h.lower (by linarith : 2*μ ≤ 3*μ))
  have hw' (a : Cell L) (p q : α) :
      |matchAt o a p q| ≤ 1*((cd 0 a:ℝ)+1) := by
    unfold matchAt; split <;> simp
    positivity
  have h₂ := price_transfer hp hm hL hμ hδ hg zero_le_one hw' (shared_weighted o) ht
  have hs := h₁.add h₂
  rw [LinearMap.sub_apply,map_sub,← smul_add,
    sub_add_sub_cancel] at hs
  apply Budget.mono hs
  calc
    _ = 81 * tariff μ δ * (205*w) / k := by field_simp; ring
    _ ≤ 1 := (div_le_one hk).mpr hb.budget

end Patch

end ShortRange

section Plan

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L} {v : ℝ}
  {W : Cell L → α → α → ℝ} {l : Cell L}
  {μ δ s w C T : ℝ}
open Real

def matrixAt (o : α → Cell L) (M : Mat L) (b : Cell L) (z : α × α) :=
  rep L M (b-o z.1) (b-o z.2)

def core (o : α → Cell L) (m : ℝ) (M : Mat L) : Family L (World L α) :=
  fun b => (m*2) • (ghost α b + form (groupAt o drop b) M)

theorem group_sum {E : Type} [AddCommMonoid E]
    (ho : Function.Injective o) (b : Cell L) (f : Cell L → Op (World L α) → E)
    (hz : ∀ i, f i 0 = 0) :
    (∑ i, f i (groupAt o drop b i)) = ∑ p, f (b-o p) (lowerAt o b p) := by
  unfold lowerAt
  rw [← pick_sum (b := b) o (fun i p => f i (drop i p))]
  exact Finset.sum_congr rfl fun i _ => pick_congr ho (drop i) (f i) (hz i) _

theorem group_eq (ho : Function.Injective o) (b : Cell L) (M : Mat L) :
    form (groupAt o drop b) M = column o b b Finset.univ (matrixAt o M b) := by
  rw [column,Fintype.sum_prod_type,form_eq,group_sum ho b
    (fun i X => ∑ j, star X * copy α (rep L M i j) * groupAt o drop b j) (by simp)]
  exact Finset.sum_congr rfl fun p _ => group_sum ho b
    (fun j X => star (lowerAt o b p) * copy α (rep L M (b-o p) j) * X) (by simp)

theorem local_neutral (ho : Function.Injective o) (hd : ∀ p, cd 0 (o p) ≤ R)
    (hm : 1 ≤ m) (hL : 2 ≤ L) (b : Cell L) (M : Mat L) :
    Neutral (tests hd hm hL) (form (groupAt o drop b) M) := by
  have h : Arcs o b (b+0) Finset.univ (matrixAt o M b) := by
    rw [add_zero]
    exact fun _ _ => rep_arc _ _ _
  have hg := column_grade hd hm hL h
  have he : transfer (0 : Cell L) = 0 := by
    unfold transfer
    simp only [sub_self]
    rfl
  rw [add_zero,he] at hg
  rw [group_eq ho]
  exact hg.neutral

theorem ghost_neutral (hd : ∀ p, cd 0 (o p) ≤ R) (hm : 1 ≤ m)
    (hL : 2 ≤ L) (b : Cell L) : Neutral (tests hd hm hL) (ghost α b) :=
  ⟨fun i => (ghost_ghost i b).add_left (Commute.sum_left _ _ _
    fun _ _ => (ghost_occ _ _ _).symm),
    fun i => ghost_copy (az_W _ i).symm,
    fun i => ghost_copy (az_loop _ i).symm⟩

theorem core_neutral (ho : Function.Injective o) (hd : ∀ p, cd 0 (o p) ≤ R)
    (hm : 1 ≤ m) (hL : 2 ≤ L) (b : Cell L) (M : Mat L) :
    Neutral (tests hd hm hL) (core o m M b) :=
  ((ghost_neutral hd hm hL b).add (local_neutral ho hd hm hL b M)).scale _

theorem core_kill (ho : Function.Injective o) (h : num o b * X = 0) (m : ℝ) (M : Mat L) :
    core o m M b * X = 0 := by
  rw [core,Matrix.smul_mul,add_mul,group_eq ho,column_kill h,add_zero,
    ghost,reject_zero.mpr ((num_zero _ _).mp h).1,smul_zero]

theorem core_here (ho : Function.Injective o) (hd : ∀ p, cd 0 (o p) ≤ R)
    (h : Close R M) (m : ℝ) (b : Cell L) :
    Here (hood b (2*R+2)) (core o m M b) := by
  have he (p : α) : cd b (b-o p) ≤ R := by
    rw [sub_eq_add_neg,cd_offset,cd_neg]
    exact hd p
  have hj (p : α) : b-o p ∈ hood b (2*R+2) := mem_hood.mpr ((he _).trans (by omega))
  rw [core,group_eq ho]
  exact ((ghost_support (mem_hood.mpr (by simp))).add (column_support _ _ _
    fun z _ => ⟨hj _,hj _,h _ _ _ (he _) (he _)⟩)).real _

theorem core_norm (ho : Function.Injective o) (hm : 1 ≤ m)
    (h : ‖M‖ ≤ w+1) (b : Cell L) :
    ‖core o m M b‖ ≤ m*(2*(1+(Fintype.card α : ℝ)^2*(w+1))) := by
  have hb (z : α × α) (_ : z ∈ Finset.univ) : ‖matrixAt o M b z‖ ≤ w+1 :=
    (rep_entry M _ _).trans h
  have hm' := zero_le_one.trans hm
  rw [core,group_eq ho,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ m*2),mul_assoc m]
  have he := (norm_add_le (ghost α b) _).trans (add_le_add
    (IsStarProjection.norm_le _ (ghost_proj _ _))
    (column_norm o b b ((norm_nonneg _).trans h) hb))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) hm'

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}
  {K : Triple} {ρ γ m : ℝ}
  {a u : Cell L} {n : ℕ}
  {k : ℕ}
  {I : Finset (α × α)} {B : α × α → Obs L} {t : Cell L}
  {W : Cell L → α → α → ℝ} {l : Cell L}
  {μ δ s w C T : ℝ}
open Real

theorem core_lower (ho : Function.Injective o) (hm : 1 ≤ m)
    (hg : γ ≤ 1) (h : LocalMatrix R N γ w) (b : Cell L) :
    (m*(2*γ)) • num o b ≤ core o m N b := by
  rw [← mul_assoc,mul_smul,core]
  apply smul_le_smul_of_nonneg_left _ (by have := zero_le_one.trans hm; positivity)
  rw [num,smul_add,← local_one ho]
  exact add_le_add (smul_le_of_le_one_left (ghost_proj _ _).nonneg hg)
    (form_bound _ h.positive)

theorem core_patches (hp : Profile o χ k) (hm : 1 ≤ m) (hL : 2 ≤ L)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hw : 1 ≤ w) (hc : cap k w δ ≤ C)
    (h : LocalMatrix (2*k) N γ w) :
    Patches (tests hp.size hm hL) (core o m N) γ C := by
  have hh := chart hp.size hm hL
  have hi (i : Cell L) := core_here hp.inj hp.size h.inside m i
  have he (i : Cell L) := core_neutral hp.inj hp.size hm hL i N
  have hb := core_lower hp.inj hm hg h
  refine ⟨?_,?_,?_,he,?_,hb,fun _ _ h => core_kill hp.inj h _ _⟩
  · intro i
    apply hh.include_halo
    apply (hi _).mono
    apply halo_hood (a := 0) _ (by omega)
    exact halo_self _ (by simp [mem_move])
  · intro i
    exact (core_norm hp.inj hm h.bound i).trans
      (mul_le_mul_of_nonneg_left (hp.height_allow hw hc) (zero_le_one.trans hm))
  · intro i X S hx hn
    exact hh.active hx hn (hi i) (he i)
  intro i
  have hh' := zero_le_one.trans hm
  have hd : 0 ≤ core o m N i := (smul_nonneg (by positivity) (num_count o i).1).trans (hb i)
  exact hd.posSemidef.isHermitian

theorem core_eq (o : α → Cell L) (χ : α → ℝ) (m : ℝ) (M N : Mat L) (Φ : Op (World L α)) :
    base (core o m N) Φ (remainder o χ m M N) = m • free o χ M + Φ := by
  simp only [base,remainder,free,core,← Finset.smul_sum,Finset.sum_add_distrib,← shared_eq]
  rw [← mul_smul,add_right_comm,← smul_add,add_assoc,add_sub_cancel]

theorem base_bound (o : α → Cell L) (χ : α → ℝ) (N : Mat L) (K : Triple)
    (Φ : Op (World L α)) (he : v K*m = 1) :
    v K • base (core o m N) Φ (remainder o χ m (modulus L (x K) (y K)) N) -
      ideal o χ K = v K • Φ - copy α (fluxTerm L (x K) (y K)) := by
  rw [core_eq,ideal,smul_add,smul_smul,he,one_smul,add_sub_add_left_eq_sub]

end Patch
/-! ## Choosing one set of scales for all volumes and all ratios -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow Winding Real
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {K : Triple} {ρ m : ℝ} {G : ℕ → ℝ}

structure Plan (ρ : ℝ) where
  k : ℕ
  μ : ℝ
  γ : ℝ
  δ : ℝ
  w : ℝ
  z : ℝ
  B : ℝ
  rate : ℝ
  η : ℝ
  t : ℝ
  a : ℝ
  openRegion : 0 < ρ
  subunit : ρ < 1
  size : Dimensions k ρ μ δ w
  rate_pos : 0 < rate
  rate_top : rate ≤ exponent ρ
  rate_short : rate ≤ finalRate (diameter (2*k)) (2*μ)
  rate_end : rate ≤ finalRate (diameter (2*k)) (μ/4)
  pos : 0 < μ
  allowance : 0 < γ
  particle : γ ≤ (1-ρ)/2
  flux : γ ≤ 1/1250
  moves : 0 < δ
  cap₁ : cap k w δ ≤ B
  cap₂ : factor 2 μ * (8*z) ≤ B
  fit : Fit (diameter (2*k)) γ B δ μ η t a
  hw : 1 ≤ w
  hz : 0 < z
  matter : ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ →
    Thin (3*μ) (modulus L x y) w
  mixed : ∀ (L : ℕ) [NeZero L] (x y : ℝ), |x|+|y| ≤ ρ →
    Thin (2*μ) (Differences.mixed (Differences.rad L) x y) (x^2*y^2*z)

theorem plan_exists (hr : 0 < ρ) (hr' : ρ < 1) {σ : ℝ} (hs : 0 < σ) :
    ∃ P : Plan ρ, P.μ ≤ σ := by
  obtain ⟨u,w,hu,hw,hM⟩ := modulus_thin hr.le hr'
  obtain ⟨v,z,hv,hz,hZ⟩ := Differences.mixed_thin hr.le hr'
  let μ := min (min (u/3) (v/2)) (min 1 σ)
  have hp : 0 < μ := by unfold μ; positivity
  have h₁ : 3*μ ≤ u := by
    linarith [show μ ≤ u/3 from (min_le_left _ _).trans (min_le_left _ _)]
  have h₂ : 2*μ ≤ v := by
    linarith [show μ ≤ v/2 from (min_le_left _ _).trans (min_le_right _ _)]
  have hm : μ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let γ := min ((1-ρ)/2) (1/1250)
  have hg : 0 < γ := lt_min (by linarith) (by norm_num)
  let δ := γ/12
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := dimensions hr' hp hw δ
  let B := max (cap k w δ) (factor 2 μ*(8*z))
  have hb : 0 ≤ B := le_trans (by have := factor_pos 2 hp; positivity) (le_max_right _ _)
  let D := diameter (2*k)
  have hD : 0 < D := by unfold D diameter; omega
  obtain ⟨η,t,a,hf⟩ := fit_exists D hg hb (by unfold δ; linarith : 3*δ ≤ γ/4) hp hm
  let r := min (exponent ρ) (min (finalRate D (2*μ)) (finalRate D (μ/4)))
  have h : 0 < r := by
    apply lt_min (exponent_pos hr.le hr')
    unfold finalRate
    positivity
  refine ⟨⟨k,μ,γ,δ,w,z,B,r,η,t,a,hr,hr',hk,h,min_le_left ..,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
    hp,hg,min_le_left ..,min_le_right ..,hd,le_max_left ..,le_max_right ..,hf,hw,hz,?_,?_⟩,
    (min_le_right _ _).trans (min_le_right _ _)⟩
  · exact fun L _ x y h => (hM L x y h).lower h₁
  exact fun L _ x y h => (hZ L x y h).lower h₂

def Plan.pref (P : Plan ρ) := exp (2*P.μ)*P.z + 64

theorem Plan.scale (P : Plan ρ) (hk : Region ρ K) : 1 ≤ (v K)⁻¹ :=
  (one_le_inv₀ hk.v_pos).mpr (by linarith [Bridge.v_small hk P.subunit])

theorem Plan.lower (P : Plan ρ) (hk : Region ρ K) :
    2*P.γ*v K ≤ tension (x K) (y K) := by
  have h := mul_le_mul_of_nonneg_right P.flux hk.v_pos.le
  have hv := hk.v_pos
  unfold tension
  split <;> unfold v at * <;> linarith

theorem Plan.cap_pos (P : Plan ρ) : 0 ≤ P.B := by
  have := factor_pos 2 P.pos
  have := P.hz
  exact le_trans (by positivity) P.cap₂

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow Winding Real
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {K : Triple} {ρ m : ℝ} {G : ℕ → ℝ}

theorem Plan.potential (P : Plan ρ) (hp : Profile o χ P.k) (hk : Region ρ K)
    (hm : 1 ≤ m) (hL : 2 ≤ L) (h6 : 6 ≤ L) (hl : Even L)
    (he : P.pref * volumeTail P.rate L ≤ P.γ * v K) :
    ∃ Φ, DiagonalCost (tests hp.size hm hL) P.μ Φ P.B ∧
      Dominates (tests hp.size hm hL) P.γ Φ ∧
      ‖v K • Φ - copy α (fluxTerm L (x K) (y K))‖ ≤ P.pref * volumeTail P.rate L := by
  have hf := placement hp.size hm hL hl
  have hc : copy α (code L) * (tests hp.size hm hL).P = (tests hp.size hm hL).P := by
    change up _ (code L) * corner (blank L α) (code L) = _
    rw [up_corner,(code_proj L).isIdempotentElem.eq]
    rfl
  obtain ⟨Φ,hΦ,hh⟩ := hf.short hc hk P.subunit h6 P.pos P.hz (P.mixed L _ _ hk.2.2)
    P.rate_top P.rate_short
  exact ⟨Φ,Budget.mono hΦ P.cap₂,hf.dominates hk P.subunit hL hΦ.herm (P.lower hk)
    (hh.trans he),hh⟩

theorem Plan.main (P : Plan ρ) (hp : Profile o χ P.k) (hk : Region ρ K)
    (hm : 1 ≤ m) (hL : 2 ≤ L) :
    ∃ N, Patches (tests hp.size hm hL) (core o m N) P.γ P.B ∧
      Hopping (tests hp.size hm hL) P.μ P.δ P.B
        (remainder o χ m (modulus L (x K) (y K)) N) := by
  have hh := P.matter L _ _ hk.2.2
  have hz : star (modulus L (x K) (y K)) = modulus L (x K) (y K) :=
    funext fun g => (Polar.root_pos (coupling L _ _ g)).posSemidef.isHermitian.star_eq
  obtain ⟨N,hn,ht⟩ := P.size.cut P.openRegion P.pos P.particle hz hh
    (modulus_lower L hk P.subunit)
  exact ⟨N,core_patches hp hm hL P.allowance (by linarith [P.flux]) P.hw P.cap₁ hn,
    remainder_small hp hm hL P.pos P.moves P.cap₁ P.size hh ht⟩

theorem Plan.data (P : Plan ρ) (hp : Profile o χ P.k) (hk : Region ρ K)
    (hm : 1 ≤ m) (hL : 2 ≤ L) (h6 : 6 ≤ L) (hl : Even L) (hv : v K*m = 1)
    (he : P.pref * volumeTail P.rate L ≤ P.γ * v K) (hg : ∀ i, 0 ≤ G i)
    (hobs : ∀ (r : ℕ) (i : Site L) (A : Obs L), Local i r A →
      Observable (tests hp.size hm hL).net i.1 P.μ
        ((sector L hp.norm hk P.subunit).act A) (G r * ‖A‖)) :
    ∃ H₀ Φ T, Bridge.Data (sector L hp.norm hk P.subunit) (tests hp.size hm hL)
      H₀ Φ T (ideal o χ K) (fun i n => Here (hood i.1 n))
      K ρ P.γ P.B P.δ P.μ P.rate (P.pref * volumeTail P.rate L)
      (fun r => 4*G r+exp P.μ) := by
  obtain ⟨Φ,hΦ,hd,herr⟩ := P.potential hp hk hm hL h6 hl he
  obtain ⟨N,hn,ht⟩ := P.main hp hk hm hL
  have hc := chart hp.size hm hL
  have hz := vac hp.size hm hL
  have ha := anchor hp.inj hp.size hm hp.norm hk P.subunit hL hl hv
    (by linarith [P.particle,P.subunit] : P.γ ≤ 2*(1-ρ))
    (by linarith [P.lower hk,mul_pos P.allowance hk.v_pos])
  refine ⟨_,Φ,_,⟨P.allowance,P.cap_pos,P.moves.le,hc.access,hc.scalar hl hz.code_eq,
    hc.localVacua hl hz,hn,hd,hΦ,ht⟩,rfl,units hp.size hm hL,hv,ha,?_,?_,
    hΦ.herm,reduces o hp.norm hk P.subunit,balls _ hl hL,?_⟩
  · rw [base_bound _ _ _ _ _ hv]
    exact herr
  · rw [core_eq]
    have hh : (free o χ (modulus L (x K) (y K))).IsHermitian := by
      have hu := ha.herm.sub (map_herm (copy α) (show (fluxTerm L (x K) (y K)).IsHermitian
        from pot_herm _))
      rwa [ideal,add_sub_cancel_right] at hu
    exact (hh.smul (star_trivial m)).add hΦ.herm
  exact fun _ hu hx => hc.acts hg hobs P.pos P.rate_end hu hx

end Patch

end Plan

end Kitaev
