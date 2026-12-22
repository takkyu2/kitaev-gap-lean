module

public import Kitaev.SpinBounds

/-!
# Anisotropic stability and the path of spin Hamiltonians

This module incorporates the full uniform magnetic field and Heisenberg exchange into the
local conjugation framework, fixes the perturbation threshold and decay rate prior to the
coupling ratios, and constructs the continuous finite-range gapped path from the commuting
reference model to the microscopic Hamiltonian.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section PhysicalFields

/-! ## Local observables of the physical spins in the enlarged system -/

namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

variable {U c s : ℝ} {i : Site L} {p : Axis}

open Real

def pointCost (μ U : ℝ) (n : ℕ) :=
  exp μ * (2 * (4 * (Flow.reach μ n * U)))^((2*n+1)^2 * 4)

theorem pointCost_nonneg (μ U : ℝ) (n : ℕ) : 0 ≤ pointCost μ U n := by
  unfold pointCost
  rw [pow_mul]
  apply mul_nonneg (exp_pos _).le
  exact Even.pow_nonneg (by decide : Even 4) _

theorem Spins.localize (h : Spins S F μ U) (hp : 0 < μ) (hu : 1 ≤ U)
    (n : ℕ) (i : Site L) (A : Obs L) (ha : Local i n A) :
    Observable F.net i.1 μ (S.act A) (pointCost μ U n * ‖A‖) := by
  have hr : 1 ≤ Flow.reach μ n := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (one_le_exp (by positivity))
  have hm : 1 ≤ 4 * (Flow.reach μ n * U) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hr hu)
  have he := (On.local_iff.mpr ha).generate
    (fun B c => Observable F.net i.1 μ (S.act B) (exp μ * c)) _ hm
    (fun z => ?_) (fun A B u v h k => ?_) (fun _ _ _ h k =>
      Budget.mono k (mul_le_mul_of_nonneg_left h (exp_pos _).le)) (fun j hj a B v hb => ?_)
  · refine Budget.mono he ?_
    rw [pointCost,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith) (Nat.mul_le_mul_right _ (hood_size _ _))) (exp_pos _).le) (norm_nonneg _)
  · rw [map_smul,map_one]
    have hx : ‖(1:Op D)‖ ≤ 1 := IsStarProjection.norm_le _ (IsStarProjection.one _)
    have k := point (N := F.net) (μ := μ) (Size.one _ i.1) (Finset.mem_singleton_self _)
      (one_mem _) hx
    simpa [price,mul_comm] using point_scale k z
  · rw [map_add,mul_add]; exact Budget.add h k
  · rw [map_mul,mul_left_comm]
    exact point_mul (point_shift ((h j.2 a).point j.1) (mem_hood.mp hj)) hb

end Bridge
/-! ## The physical perturbation, with signs and factors in the Pauli convention -/

namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

variable {U c s : ℝ} {i : Site L} {p : Axis}

def field (S : Sector (Space L) D) (p : Axis) (c : ℝ) :=
  c • ∑ i : Site L, S.act (σ i p)

def exchange (S : Sector (Space L) D) (c : ℝ) :=
  c • ∑ r : Cell L, ∑ a : Axis, ∑ p : Axis, S.act (pair (bond L r a) p)

theorem field_herm (S : Sector (Space L) D) (p : Axis) (c : ℝ) :
    (field S p c).IsHermitian := by
  have h (i : Site L) := (map_herm S.act (σ_hermitian i p)).eq
  simp only [field,IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_sum,h]

theorem exchange_herm (S : Sector (Space L) D) (c : ℝ) :
    (exchange S c).IsHermitian := by
  have h (r : Cell L) (a p : Axis) := (map_herm S.act (pair_hermitian (bond_ne L r a) p)).eq
  simp only [exchange,IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_sum,h]

theorem Spins.field_est (hx : Spins S F μ U) (p : Axis) (c : ℝ) (a : Bool) :
    Rooted F μ (Patch.spinParity p) (fun i => c • S.act (σ (i,a) p)) (|c| * U) := by
  have h := (hx a p).scale (c:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [Pi.smul_def,Complex.coe_smul] using h

theorem Spins.transverse (hx : Spins S F μ U) (hp : p ≠ 2) (c : ℝ) :
    Input F.high μ (field S p c) (2*(|c| * U)) := by
  have he (a : Bool) :
      ListCost F.high.net (Changing F.high) 2 μ (∑ i, c • S.act (σ (i,a) p)) (|c| * U) := by
    have h : Rooted F μ 1 (fun i => c • S.act (σ (i,a) p)) (|c| * U) := by
      simpa only [Patch.spinParity,hp,↓reduceIte] using hx.field_est p c a
    exact h.input
  have h := Budget.finite_sum (s := Finset.univ) fun a _ => he a
  rw [field,Fintype.sum_prod_type_right]
  simp only [Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat,Finset.smul_sum] at *
  exact h

theorem Spins.longitudinal (hx : Spins S F μ U) (c : ℝ) :
    Ham F.high μ (field S 2 c) (2*(|c| * U)) := by
  have h := Budget.finite_sum (s := Finset.univ) fun a _ => (hx.field_est 2 c a).ham
  rw [field,Fintype.sum_prod_type_right]
  simp only [Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat,Finset.smul_sum] at *
  exact h

def shift (L : ℕ) (p : Axis) : Cell L := ![(1,0),(0,1),(0,0)] p

omit [NeZero L] in
theorem shift_near (L : ℕ) (p : Axis) : cd 0 (shift L p) ≤ 1 := by
  fin_cases p
  · change cd (0 : Cell L) ex ≤ 1
    simpa only [zero_add] using cd_ex (0 : Cell L)
  · change cd (0 : Cell L) ey ≤ 1
    simpa only [zero_add] using cd_ey (0 : Cell L)
  exact (cd_self (0 : Cell L)).le.trans (Nat.zero_le _)

theorem Spins.bond (hx : Spins S F μ U) (a p : Axis) (c : ℝ) :
    Ham F.high μ (∑ i : Cell L, c • S.act (pair (Kitaev.bond L i a) p)) (|c| * (4*U*U)) := by
  have h := (hx false p).shift_mul (hx true p) ((shift_near L a).trans F.net.pos)
  have hh := (h.scale (c:ℂ)).ham
  simp only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs,Pi.smul_apply,← map_mul] at hh
  exact hh

theorem Spins.exchange (hx : Spins S F μ U) (c : ℝ) :
    Ham F.high μ (Bridge.exchange S c) (3*(3*(|c| * (4*U*U)))) := by
  have hh := Budget.finite_sum (s := Finset.univ) fun a _ =>
    Budget.finite_sum (s := Finset.univ) fun p _ => hx.bond a p c
  simp only [Axis,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
  rw [Bridge.exchange,Finset.sum_comm]
  simp only [Finset.smul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Cell L)))]
  exact hh

end Bridge
namespace Bridge
open Paths Winding Kitaev.Flow
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {K h : Triple} {J : ℝ} {ρ α a t η μ B γ δ ε r : ℝ}
  {S : Sector (Space L) D} {F : Tests L D} {H₀ : Family L D} {R Φ T V : Op D}
  {G : ℕ → ℝ} {ball : Site L → ℕ → Op D → Prop}

variable {U c s : ℝ} {i : Site L} {p : Axis}

def Xfield (S : Sector (Space L) D) (K h : Triple) (s : ℝ) :=
  field S 0 (-(s*h 0 / K 2)) + field S 1 (-(s*h 1 / K 2))

def Zterms (S : Sector (Space L) D) (K : Triple) (J : ℝ) (h : Triple) (s : ℝ) :=
  exchange S (s*J / K 2) + field S 2 (-(s*h 2 / K 2))

theorem physical_path (S : Sector (Space L) D) (hk : 0 < K 2) (J : ℝ) (h : Triple) (s : ℝ) :
    S.act (Sector.path K J h L s - H K 0 0 L) =
      K 2 • (Xfield S K h s + Zterms S K J h s) := by
  have he (x : ℝ) : K 2 * (x / K 2) = x := mul_div_cancel₀ _ hk.ne'
  rw [Sector.path,H,H,Xfield,Zterms,exchange,field,field,field]
  simp only [map_sub,map_add,map_neg,map_sum,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    Complex.coe_smul,map_real,zero_smul,Finset.sum_const_zero,add_zero,sub_zero,
    smul_add,smul_smul,smul_neg,he,neg_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Site L)))]
  simp only [Fin.sum_univ_three,← Finset.smul_sum]
  abel

def fieldCost (U : ℝ) := 36 * U^2

theorem fieldCost_ge (hu : 1 ≤ U) : 1 ≤ fieldCost U := by
  unfold fieldCost
  nlinarith

theorem fieldCost_linear (hu : 1 ≤ U) : 2*U ≤ fieldCost U := by
  unfold fieldCost
  nlinarith

theorem ratio_abs (hk : 0 < K 2) (hs : s ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    |s*x/K 2| ≤ |x|/K 2 := by
  rw [abs_div,abs_mul,abs_of_pos hk,abs_of_nonneg hs.1]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hs.2) hk.le

theorem Spins.xfield (hx : Spins S F μ U) (hu : 1 ≤ U) (hk : 0 < K 2)
    (h : Triple) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Input F.high μ (Xfield S K h s) (fieldCost U*u K h) := by
  have h₀ := hx.transverse (by decide : (0:Axis) ≠ 2) (-(s*h 0/K 2))
  have h₁ := hx.transverse (by decide : (1:Axis) ≠ 2) (-(s*h 1/K 2))
  rw [Input,ite_eq_right (by simp [Tests.high])] at h₀ h₁ ⊢
  apply Budget.mono (Budget.add h₀ h₁)
  rw [abs_neg,abs_neg,u]
  have hu' := zero_le_one.trans hu
  calc
    _ ≤ 2*(|h 0|/K 2 * U) + 2*(|h 1|/K 2 * U) := by
      gcongr <;> exact ratio_abs hk hs _
    _ = 2*U*((|h 0|+|h 1|)/K 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (fieldCost_linear hu) (by positivity)

theorem Spins.zterms (hx : Spins S F μ U) (hu : 1 ≤ U) (hk : 0 < K 2)
    (J : ℝ) (h : Triple) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Ham F.high μ (Zterms S K J h s) (fieldCost U*(|j K J|+|b K h|)) := by
  apply Budget.mono (Budget.add (hx.exchange (s*J / K 2))
    (hx.longitudinal (-(s*h 2 / K 2))))
  rw [abs_neg,j,b,mul_add,abs_div J,abs_div (h 2),abs_of_pos hk]
  have hu' := zero_le_one.trans hu
  apply add_le_add
  · calc
      _ ≤ 3*(3*(|J|/K 2*(4*U*U))) := by gcongr; exact ratio_abs hk hs _
      _ = _ := by unfold fieldCost; ring
  calc
    _ ≤ 2*(|h 2|/K 2*U) := by gcongr; exact ratio_abs hk hs _
    _ = 2*U*(|h 2|/K 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (fieldCost_linear hu) (by positivity)

theorem Spins.raw (hx : Spins S F μ U) (hu : 1 ≤ U) (hk : 0 < K 2)
    (J : ℝ) (h : Triple) : Raw S F K J h μ (fieldCost U) := by
  intro s hs
  exact ⟨_,_,(field_herm _ _ _).add (field_herm _ _ _),
    (exchange_herm _ _).add (field_herm _ _ _),hx.xfield hu hk h hs,hx.zterms hu hk J h hs,
    physical_path _ hk J h _⟩

end Bridge

end PhysicalFields

section Stability

/-! ## Uniform thresholds prior to couplings and the large-volume limit -/

namespace Patch
open Kitaev.Flow Bridge Real Filter

variable {L : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {o : α → Cell L} {χ : α → ℝ} {K h : Triple} {J ρ U g : ℝ} {P : Plan ρ}

def observed (μ U : ℝ) (n : ℕ) := 4*pointCost μ U n + exp μ

theorem observed_pos (μ U : ℝ) (n : ℕ) : 0 < observed μ U n :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (pointCost_nonneg μ U n)) (exp_pos _)

def Applies (P : Plan ρ) (U : ℝ) (K : Triple) (J : ℝ) (h : Triple) :=
  fieldCost U * u K h ≤ P.a ∧ (fieldCost U * u K h)^2 ≤ P.a * v K ∧
    fieldCost U * (|j K J|+|b K h|) ≤ P.a * v K

theorem ControlledPlan.realize (hc : ControlledPlan P U) (hu : 1 ≤ U)
    (hp : Profile o χ P.k) (hk : Region ρ K) (hs : Applies P U K J h)
    (hL : 2 ≤ L) (h6 : 6 ≤ L) (hl : Even L)
    (he : P.pref * volumeTail P.rate L ≤ P.γ * v K) :
    Realized ρ P.rate K J h P.pref (observed P.μ U) L := by
  have hx := hc L α hp hk hL
  obtain ⟨H₀,Φ,T,hd⟩ := P.data hp hk (P.scale hk) hL h6 hl
    (mul_inv_cancel₀ hk.v_pos.ne') he (pointCost_nonneg P.μ U) (hx.localize P.pos hu)
  exact ⟨World L α,inferInstance,inferInstance,inferInstance,_,_,H₀,Φ,T,_,_,_,_,_,_,
    P.η,P.t,P.a,_,hd,P.fit,(hx.raw hu hk.1 J h).small_field hs,P.rate_end,le_rfl⟩

theorem ControlledPlan.stable (hc : ControlledPlan P U) (hu : 1 ≤ U)
    (hk : Region ρ K) (hs : Applies P U K J h) (hg : 0 < g) (hm : g < margin ρ K) :
    Stable K J h (P.rate/8) 1 g := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((polynomial_exp_zero P.pref P.rate_pos).eventually (ge_mem_nhds (mul_pos P.allowance hk.v_pos)))
  apply conclusion (C := P.pref) (N := max N P.k) hk P.subunit P.rate_pos P.rate_top
    (observed_pos P.μ U) _ hg hm
  intro L _ h6 hn hl
  apply hc.realize hu (wave_profile P.size.pos (by omega : P.k ≤ L)) hk hs (by omega) h6 hl
  rw [volumeTail,← mul_assoc]
  exact hN L (by omega)

/-- A common threshold for each compact subregion.  The target gap may be chosen
anywhere strictly below the margin, after fixing the microscopic couplings. -/
theorem stability (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ K J h, Region ρ K → cost K J h ≤ ε * v K →
        ∀ g, 0 < g → g < margin ρ K → Stable K J h c 1 g := by
  obtain ⟨P,U,hu,hc⟩ := control_exists hr hr'
  obtain ⟨ε,he,h⟩ := choose_field P.fit.room.pos (fieldCost_ge hu)
  refine ⟨ε,P.rate/8,he,div_pos P.rate_pos (by norm_num),?_⟩
  intro K J B hk hb g hg hm
  exact hc.stable hu hk (h K J B (v_small hk hr') hb) hg hm

end Patch

end Stability

section Interpolation

namespace Interpolation
open Paths Winding Kitaev.Flow Patch Bridge
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {ρ s t a g c U : ℝ} {K h : Triple} {J : ℝ}

def tuned (K : Triple) (s : ℝ) : Triple := ![s*K 0,s*K 1,K 2]

theorem tuned_one (K : Triple) : tuned K 1 = K := by
  funext i
  fin_cases i <;> simp [tuned]

theorem tuning (K : Triple) (s : ℝ) :
    (tuned K s) 2 = K 2 ∧ x (tuned K s) = s*x K ∧ y (tuned K s) = s*y K :=
  ⟨rfl,by simp [x,tuned,mul_div_assoc],by simp [y,tuned,mul_div_assoc]⟩

theorem interpolate_cont (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] :
    Continuous (interpolate K J h L) := by
  have hc : Continuous (tuned K) := by
    apply continuous_pi
    intro p
    fin_cases p <;> simp [tuned] <;> fun_prop
  change Continuous (fun t => H (tuned K (min 1 (2*t))) (max 0 (2*t-1)*J)
    (max 0 (2*t-1) • h) L + ((1-min 1 (2*t))*K 2) • penalty L 0 (v K))
  unfold H
  simp only [Pi.smul_apply,smul_eq_mul]
  fun_prop

theorem interpolate_one (K : Triple) (J : ℝ) (h : Triple) (L : ℕ) [NeZero L] :
    interpolate K J h L 1 = H K J h L := by
  change H (tuned K (min 1 (2*1))) _ _ _ + _ = _
  norm_num [interpolate,tuned_one]

theorem two_Q (L : ℕ) [NeZero L] :
    (2:ℝ) • Q L = (L:ℝ)^2 • (1:Obs L) - ∑ i, az i := by
  rw [Q,Finset.smul_sum]
  simp only [two_smul,double_reject,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Cell,Fintype.card_prod,ZMod.card,sq,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul]

theorem diagonal (L : ℕ) [NeZero L] (K : Triple) :
    H (tuned K 0) 0 0 L = -(K 2 • ∑ i : Cell L, az i) := by
  have hh (i : Cell L) : pair (bond L i 2) 2 = az i := by
    change sa i 2 * sb (i+0) 2 = _
    rw [add_zero]; rfl
  simp [H,Fin.sum_univ_three,tuned,hh,← Finset.smul_sum,Complex.coe_smul]

theorem interpolate_zero (K : Triple) (J : ℝ) (h : Triple) (hL : 2 ≤ L) :
    interpolate K J h L 0 = K 2 • (penalty L 2 (v K) - (L:ℝ)^2 • 1) := by
  change H (tuned K (min 1 (2*0))) _ _ _ + _ = _
  norm_num [penalty_eq hL,diagonal,reference,two_Q,smul_sub,smul_add]
  abel

end Interpolation
namespace Interpolation
open Paths Winding Kitaev.Flow Patch Bridge
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {ρ s t a g c U : ℝ} {K h : Triple} {J : ℝ}

theorem tuning_le (K : Triple) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |x (tuned K s)| + |y (tuned K s)| ≤ |x K|+|y K| := by
  rw [(tuning K s).2.1,(tuning K s).2.2,abs_mul,abs_mul,abs_of_nonneg hs.1,← mul_add]
  exact mul_le_of_le_one_left (by positivity) hs.2

theorem tuning_tension (K : Triple) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    tension (x K) (y K) ≤ tension (x (tuned K s)) (y (tuned K s)) + (1-s)*v K := by
  have he : v (tuned K s) = s^4 * v K := by
    rw [v,v,(tuning K s).2.1,(tuning K s).2.2]; ring
  have hc : s^4 * tension (x K) (y K) ≤ tension (x (tuned K s)) (y (tuned K s)) := by
    have ht (V : Triple) : tension (x V) (y V) =
        if |x V|+|y V| ≤ 2/3 then 7*v V/40 else v V/625 := rfl
    rw [ht,ht,he]
    have hh : 0 ≤ s^4 * v K := by unfold v; positivity
    split
    · rw [ite_eq_left ((tuning_le K hs).trans ‹_›)]
      exact le_of_eq (by ring)
    split <;> linarith
  have hl : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have h₁ : 1-s^4 ≤ 4*(1-s) := by
    have h₂ : s^2 ≤ 1 := pow_le_one₀ hs.1 hs.2
    have h₃ : s^3 ≤ 1 := pow_le_one₀ hs.1 hs.2
    calc
      _ = (1-s)*(1+s+s^2+s^3) := by ring
      _ ≤ (1-s)*4 := by gcongr; linarith [hs.2]
      _ = _ := mul_comm ..
  have h₂ : 4*tension (x K) (y K) ≤ v K := by
    have hh : 0 ≤ (x K)^2*(y K)^2 := by positivity
    unfold tension v
    split <;> linarith
  have h₃ : 0 ≤ tension (x K) (y K) := by unfold tension; split <;> positivity
  linarith [mul_le_mul_of_nonneg_right h₁ h₃,mul_le_mul_of_nonneg_left h₂ hl]

theorem rotate_flux (hL : 2 ≤ L) (ht : |x K|+|y K| ≤ ρ) (hr : ρ < 1) :
    dress (star (spinRot L ρ (x K) (y K))) (F L) = F L := by
  have hc : Commute (spinRot L ρ (x K) (y K)) (F L) := by
    apply Commute.exp_left
    rw [rotor_eq]
    apply Commute.smul_left
    apply Commute.sum_left
    intro i _
    apply Commute.sum_left
    intro j _
    exact Commute.sum_right _ _ _ fun b _ =>
      accept_commute ((rep_arc _ i j).flux hL b).neg_right
  rw [dress,star_star,mul_assoc,hc.symm.eq,← mul_assoc,(spinRot_unit L ht hr).1,one_mul]

end Interpolation
namespace Interpolation
open Paths Winding Kitaev.Flow Patch Bridge
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {ρ s t a g c U : ℝ} {K h : Triple} {J : ℝ}

def withFlux (K : Triple) (s : ℝ) (L : ℕ) [NeZero L] :=
  bulk L (x (tuned K s)) (y (tuned K s)) + ((1-s)*v K) • F L

theorem withFlux_isolated (hk : Region ρ K) (hr : ρ < 1) (hL : 2 ≤ L) (hl : Even L)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Isolated (withFlux K s L) (code L)
      (-baseline L (x (tuned K s)) (y (tuned K s))) (gap ρ (x K) (y K)) := by
  have ht := (tuning_le K hs).trans hk.2.2
  have hg : 0 < gap ρ (x K) (y K) := lt_min (by linarith)
    (mul_pos (by norm_num) (tension_pos hk.2.1))
  have hz := (F_nonneg L).posSemidef.isHermitian
  refine ⟨?_,code_proj _,code_rank hL hl,hg,?_,?_⟩
  · have hm : 0 ≤ matterTerm L (x (tuned K s)) (y (tuned K s)) :=
      (smul_nonneg (show 0 ≤ 2 * (1-ρ) by linarith)
        (Q_nonneg L)).trans (matter_bound L ht hr)
    exact ((hm.posSemidef.isHermitian.add (pot_herm _)).sub
      (isHermitian_one.smul (by simp [IsSelfAdjoint]))).add (hz.smul (star_trivial _))
  · rw [withFlux,add_mul,Matrix.smul_mul,F_code,smul_zero,add_zero,bulk,sub_mul,
      add_mul,matterTerm,Matrix.smul_mul,matter_code,smul_zero,
      flux_code hL (ht.trans_lt hr),add_zero,zero_sub,neg_smul,Matrix.smul_mul,one_mul]
  · let d := tension (x (tuned K s)) (y (tuned K s))
    have h₁ : gap ρ (x K) (y K) ≤ 2*(d+(1-s)*v K) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (tuning_tension K hs) (by norm_num))
    have h₂ := reference_lower hl hg.le (min_le_left _ _) h₁
    rw [reference,add_smul,← add_assoc] at h₂
    rw [withFlux,bulk,neg_smul,sub_eq_add_neg (_+_),add_comm (_ + _) (-_),
      add_assoc (-_)]
    exact add_le_add_right (h₂.trans (add_le_add (charge_bound hL ht hr) le_rfl)) _

def segment (K : Triple) (s : ℝ) (L : ℕ) [NeZero L] :=
  H (tuned K s) 0 0 L + ((1-s)*K 2) • penalty L 0 (v K)

theorem segment_herm (K : Triple) (s : ℝ) (hL : 2 ≤ L) : (segment K s L).IsHermitian := by
  rw [segment,penalty_eq hL,reference,zero_smul,zero_add]
  exact (H_hermitian ..).add
    (((F_nonneg L).posSemidef.isHermitian.smul (star_trivial _)).smul (star_trivial _))

theorem segment_error (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖dress (star (spinRot L ρ (x (tuned K s)) (y (tuned K s)))) (segment K s L) -
      K 2 • withFlux K s L‖ ≤ 4 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L) := by
  have ht := (tuning_le K hs).trans hk.2.2
  have hL' : 2 ≤ L := by omega
  rw [segment,penalty_eq hL',reference,zero_smul,zero_add,dress_add,dress_smul,
    dress_smul,rotate_flux hL' ht hr,withFlux,smul_add,smul_smul,smul_smul,
    show (1-s)*K 2*v K = K 2*((1-s)*v K) by ring,add_sub_add_right_eq_sub]
  rw [← quad_H (tuned K s) hk.1,(tuning K s).1,Complex.coe_smul,dress_smul,
    ← smul_sub,norm_smul,Real.norm_of_nonneg hk.1.le]
  exact (mul_le_mul_of_nonneg_left (bulk_norm ht hr hL) hk.1.le).trans (le_of_eq (by ring))

theorem segment_gaps (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) (hl : Even L)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let r := 8 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L)
    let A := segment K s L
    E A 4 - E A 1 ≤ r ∧ K 2 * gap ρ (x K) (y K) - r ≤ E A 5 - E A 4 := by
  have hL' : 2 ≤ L := by omega
  have hu := spinRot_unit L ((tuning_le K hs).trans hk.2.2) hr
  have he := segment_error hk hr hL hs
  rw [← norm_dress hu,dress_sub,dress_cancel hu] at he
  have hg := ((withFlux_isolated hk hr hL' hl hs).scaled hk.1).dress_unitary hu
  have hd := hg.gaps (five_le_dim _ hL') (segment_herm K s hL') he
  rw [show (2:ℝ) * (4 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L)) =
    8 * K 2 * (L:ℝ)^2 * Real.exp (-exponent ρ * L) by ring] at hd
  exact hd

end Interpolation

end Interpolation

section GappedPath

/-! ## One bound along both parts of the interpolation -/

namespace Sector
variable {L : ℕ} [NeZero L] {D : Type} [Fintype D] [DecidableEq D]
  {S : Sector (Space L) D} {P : Op D} {a g r s : ℝ} {C : ℕ → ℝ}
  {K : Triple} {J : ℝ} {h : Triple} {X : ℝ → Op D}
  {ball : Site L → ℕ → Op D → Prop}

theorem Extension.shorten (w : Extension S K J h X P ball a g r C) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Extension S K (s*J) (s • h) (fun t => X (t*s)) P ball a g r C := by
  refine ⟨w.cont.comp (continuous_id.mul continuous_const),fun _ => w.herm _,?_,?_,w.balls,?_⟩
  · intro t
    simpa only [path,mul_assoc,mul_smul] using w.reduce (t*s)
  · rw [zero_mul]
    exact w.start
  intro t ht
  exact w.normal (t*s) ⟨mul_nonneg ht.1 hs.1,
    (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩

end Sector

namespace Interpolation
open Paths Winding Kitaev.Flow Patch Bridge
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {ρ s t a g c U : ℝ} {K h : Triple} {J : ℝ}

def Windows (A : Obs L) (g r : ℝ) :=
  A.IsHermitian ∧ E A 4 - E A 1 ≤ r ∧ g-r ≤ E A 5 - E A 4

theorem segment_windows (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L)
    (hl : Even L) (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c) (ha : a ≤ exponent ρ) :
    Windows (segment K s L) (margin ρ K) (2*(K 2*(5+2*c)*(L:ℝ)^2*Real.exp (-a*L))) := by
  have ht : 0 < gap ρ (x K) (y K) := lt_min (by linarith)
    (mul_pos (by norm_num) (tension_pos hk.2.1))
  have hm : margin ρ K ≤ K 2 * gap ρ (x K) (y K) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le (by norm_num)) hk.1.le
  have he : 8*K 2*(L:ℝ)^2*Real.exp (-exponent ρ*L) ≤
      2*(K 2*(5+2*c)*(L:ℝ)^2*Real.exp (-a*L)) := by
    have := hk.1
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul _ (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hh := segment_gaps hk hr hL hl hs
  exact ⟨segment_herm _ _ (by omega),hh.1.trans he,(sub_le_sub hm he).trans hh.2⟩

theorem field_windows {G : ℕ → ℝ} (w : Realized ρ a K J h c G L)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) (hl : Even L)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ exponent ρ)
    (he : 2*(K 2*(5+2*c)*(L:ℝ)^2*Real.exp (-a*L)) < margin ρ K) :
    Windows (Sector.path K J h L s) (margin ρ K) (2*(K 2*(5+2*c)*(L:ℝ)^2*Real.exp (-a*L))) := by
  obtain ⟨D,i₁,i₂,i₃,S,F,H₀,Φ,T,R,ball,γ,B,δ,μ,η,t,u,r,w,hf,hp,hα,hc⟩ := w
  have hw := (w.transfer hk hr hL hl hf hp).increase (extend_error hk ha hα hc)
  have hd := (hw.shorten hs).conclusion (five_le_dim _ (by omega)) he
  exact ⟨H_hermitian ..,hd.1,hd.2.1⟩

theorem path_windows {G : ℕ → ℝ} (w : Realized ρ a K J h c G L)
    (hk : Region ρ K) (hr : ρ < 1) (hL : 6 ≤ L) (hl : Even L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c) (ha : a ≤ exponent ρ)
    (he : 2*(K 2*(5+2*c)*(L:ℝ)^2*Real.exp (-a*L)) < margin ρ K) :
    Windows (interpolate K J h L t) (margin ρ K) (2*(K 2*(5+2*c)*(L:ℝ)^2*Real.exp (-a*L))) := by
  change Windows (H (tuned K (min 1 (2*t))) (max 0 (2*t-1)*J) (max 0 (2*t-1) • h) L +
    ((1-min 1 (2*t))*K 2) • penalty L 0 (v K)) _ _
  rcases le_total (2*t) 1 with h₁|h₁
  · rw [min_eq_right h₁,max_eq_left (by linarith),zero_mul,zero_smul]
    exact segment_windows hk hr hL hl ⟨by linarith [ht.1],h₁⟩ hc ha
  rw [min_eq_left h₁,max_eq_right (by linarith),tuned_one,sub_self,zero_mul,zero_smul,add_zero]
  exact field_windows w hk hr hL hl ⟨by linarith,by linarith [ht.2]⟩ ha he

end Interpolation
namespace Interpolation
open Paths Winding Kitaev.Flow Patch Bridge
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {ρ s t a g c U : ℝ} {K h : Triple} {J : ℝ}

open Filter

def target (ρ : ℝ) (K : Triple) :=
  if ρ ≤ 2/3 then K 2 * v K / 3 else K 2 * min ((1-ρ)/2) (v K/1200000)

theorem target_bounds (hk : Region ρ K) (hr : ρ < 1) :
    0 < target ρ K ∧ target ρ K < margin ρ K := by
  rw [target]
  split
  · have h' : Region (2/3) K := ⟨hk.1,hk.2.1,hk.2.2.trans ‹_›⟩
    exact ⟨div_pos (mul_pos hk.1 hk.v_pos) (by norm_num),
      (strong h').trans_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_min (by linarith) le_rfl) (by norm_num)) hk.1.le)⟩
  exact ⟨mul_pos hk.1 (lt_min (by linarith) (div_pos hk.v_pos (by norm_num))),general hk hr⟩

/-- Preserves the exponential finite-volume error uniformly along the entire path;
the onset size may depend on the strict slack between `g` and the margin. -/
theorem uniform {P : Plan ρ} (hc : ControlledPlan P U) (hu : 1 ≤ U)
    (hk : Region ρ K) (hs : Applies P U K J h) (hg : 0 < g) (hm : g < margin ρ K) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → N ≤ L → Even L →
      ∀ t ∈ Set.Icc (0:ℝ) 1, let A := interpolate K J h L t
        let r := K 2 * Real.exp (-(P.rate/8)*L)
        A.IsHermitian ∧ E A 4 - E A 1 ≤ r ∧ max g (margin ρ K - r) ≤ E A 5 - E A 4 := by
  let d := min (K 2) (margin ρ K - g)
  have hd : 0 < d := lt_min hk.1 (sub_pos.mpr hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((polynomial_exp_zero P.pref P.rate_pos).eventually (ge_mem_nhds (mul_pos P.allowance hk.v_pos)))
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (eventually_small (K 2*(5+2*P.pref)) P.rate_pos hd)
  refine ⟨max 6 (max P.k (max N M)),?_⟩
  intro L _ hL hlen hl t h
  have h6 : 6 ≤ L := by omega
  have he : P.pref * volumeTail P.rate L ≤ P.γ * v K := by
    rw [volumeTail,← mul_assoc]; exact hN L (by omega)
  have hw := hc.realize hu (wave_profile P.size.pos (by omega : P.k ≤ L)) hk hs hL h6 hl he
  have hc' := div_pos P.rate_pos (show (0:ℝ) < 8 by norm_num)
  have herr := (hM L (by omega)).trans (mul_le_mul_of_nonneg_left
    (show Real.exp (-(P.rate/8)*L)^2 ≤ Real.exp (-(P.rate/8)*L) by
      rw [sq]; exact mul_le_of_le_one_left (Real.exp_pos _).le (exp_le_one _ hc' L)) hd.le)
  have he₁ := herr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
  have he₂ := herr.trans ((mul_le_of_le_one_right hd.le (exp_le_one _ hc' L)).trans
    (min_le_right _ _))
  have hp : 0 ≤ P.pref := by have := P.hz; unfold Plan.pref; positivity
  have hb := path_windows hw hk P.subunit h6 hl h hp P.rate_top
    (he₂.trans_lt (sub_lt_self _ hg))
  exact ⟨hb.1,hb.2.1.trans he₁,(max_le (le_sub_comm.mpr he₂)
    (sub_le_sub_left he₁ _)).trans hb.2.2⟩

end Interpolation

end GappedPath

namespace Bridge
open Filter Paths
variable {ρ c m : ℝ} {K h : Triple} {J : ℝ}

/-- The two factors are the two-defect energy and the retained fraction. -/
theorem margin_eq (ρ : ℝ) (K : Triple) :
    margin ρ K = 99/50 * K 2 * min (1-ρ) (tension (x K) (y K)) := by
  rw [margin, gap, ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem rounded_strong (hk : Region (2/3) K) :
    0 < 173/500 * K 2 * v K ∧ 173/500 * K 2 * v K < margin (2/3) K := by
  have hv := hk.v_pos
  have hz := hk.1
  rw [margin_eq, tension, ite_eq_left hk.2.2]
  change _ ∧ _ < 99/50 * K 2 * min (1-2/3) (7 * v K / 40)
  rw [min_eq_right (by linarith [v_small hk (by norm_num)])]
  exact ⟨by positivity, by linarith only [mul_pos hz hv]⟩

theorem rounded_general (hk : Region ρ K) (hr : ρ < 1) :
    0 < K 2 * min (1-ρ) (v K/320) ∧ K 2 * min (1-ρ) (v K/320) < margin ρ K := by
  have hv := hk.v_pos
  refine ⟨mul_pos hk.1 (lt_min (sub_pos.mpr hr) (by positivity)), ?_⟩
  rw [margin_eq,mul_comm (99/50 : ℝ),mul_assoc,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 99/50)]
  apply mul_lt_mul_of_pos_left _ hk.1
  refine lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt ?_)
  change v K/320 < 99/50 * tension (x K) (y K)
  unfold tension
  split <;> unfold v at * <;> linarith

/-- Evaluates the lower limit in `EReal` so no implicit upper bound is assumed;
the sequence `2 * (n + 1)` exhausts all positive even torus periods. -/
theorem even_liminf (hm : 0 < m)
    (hs : ∀ g, 0 < g → g < m → Stable K J h c 1 g) :
    (m : EReal) ≤ liminf (fun n : ℕ =>
      let A := H K J h (2*(n+1))
      ((E A 5 - E A 4 : ℝ) : EReal)) atTop := by
  rw [Filter.le_liminf_iff]
  intro b hb
  obtain ⟨g,h₁,h₂⟩ := EReal.lt_iff_exists_real_btwn.mp
    (max_lt hb (EReal.coe_lt_coe hm))
  obtain ⟨hbg,hg⟩ := max_lt_iff.mp h₁
  obtain ⟨_,N,_,_,_,_,hN⟩ := hs g (EReal.coe_lt_coe_iff.mp hg) (EReal.coe_lt_coe_iff.mp h₂)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hbg.trans_le (EReal.coe_le_coe
    (hN (2*(n+1)) (by omega) (by omega) (even_two_mul _)).2.1)

end Bridge

end Kitaev
