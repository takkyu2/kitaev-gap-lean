module

public import Kitaev.FluxBounds

/-!
# The finite auxiliary register and its vacuum

This module implements spatial supports and all particle and flux checks on the enlarged
tensor-product space, and constructs the product of on-site unitaries that embeds the
physical spin sector and produces the enlarged kinetic form on its image.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section LocalRegisters

/-! ## Finite support after adding the auxiliary variables -/

namespace Registers
open Tensor
variable {L : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {S T : Finset (Cell L)} {X Y : Op (Space L × (Cell L → α))}
  {A : Obs L} {s t : Cell L → α} {i : Cell L} {a b : α}

def Here (S : Finset (Cell L)) (X : Op (Space L × (Cell L → α))) :=
  Silent Sᶜ X ∧ (∀ i : Site L, i.1 ∉ S → ∀ p, Commute X (up _ (σ i p)))

def localAlg (α : Type) [Fintype α] [DecidableEq α] (S : Finset (Cell L)) :
    StarSubalgebra ℂ (Op (Space L × (Cell L → α))) where
  carrier := {X | Here S X}
  zero_mem' := ⟨fun _ _ _ _ => Commute.zero_left _,fun _ _ _ => Commute.zero_left _⟩
  one_mem' := ⟨fun _ _ _ _ => Commute.one_left _,fun _ _ _ => Commute.one_left _⟩
  add_mem' := by
    rintro X Y ⟨h,k⟩ ⟨u,v⟩
    exact ⟨fun i hi a b => (h i hi a b).add_left (u i hi a b),
      fun i hi a => (k i hi a).add_left (v i hi a)⟩
  mul_mem' := by
    rintro X Y ⟨h,k⟩ ⟨u,v⟩
    exact ⟨fun i hi a b => (h i hi a b).mul_left (u i hi a b),
      fun i hi a => (k i hi a).mul_left (v i hi a)⟩
  algebraMap_mem' z := ⟨fun _ _ _ _ => Algebra.commutes _ _,fun _ _ _ => Algebra.commutes _ _⟩
  star_mem' := by
    rintro X ⟨h,k⟩
    exact ⟨fun i hi a b => Commute.star_left (by rw [slot_star]; exact h i hi _ _),
      fun i hi a => Commute.star_left (by
        rw [← map_star,(σ_hermitian _ _).star_eq]; exact k i hi a)⟩

theorem Here.mem (h : Here S X) : X ∈ localAlg α S := h

theorem Here.mono (h : Here S X) (ht : S ⊆ T) : Here T X :=
  ⟨h.1.mono (compl_le_compl ht),fun i hi => h.2 i (fun e => hi (ht e))⟩

theorem Here.on (h : Here S X) (s t : Cell L → α) : On S (entry s t X) := by
  intro i hi p
  have e := congrArg (entry s t) (h.2 i hi p).eq
  rw [entry_up_left,entry_up_right] at e
  exact e

theorem Here.comm (h : Here S X) (k : Here T Y) (hd : Disjoint S T) : Commute X Y :=
  h.1.comm (k.1.mono (fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hi)))
    fun _ _ _ _ => (h.on _ _).comm (k.on _ _) hd

theorem Here.entry_pair (h : Here S X) (k : Here T Y) (hd : Disjoint S T) (s : Cell L → α) :
    entry s s (X*Y) = entry s s X * entry s s Y := by
  have he := h.1.product (k.1.mono
    (fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hi))) s s
  rwa [Finset.piecewise_same] at he

theorem here_up (α : Type) [Fintype α] [DecidableEq α] (h : On S A) :
    Here S (up (Cell L → α) A) :=
  ⟨fun _ _ _ _ => up_slot _ _ _ _,fun i hi p => (h i hi p).map _⟩

theorem here_slot (hi : i ∈ S) (a b : α) : Here S (slot (Space L) i a b) :=
  ⟨fun j hj _ _ => slot_comm (by rintro rfl; exact Finset.mem_compl.mp hj hi) _ _ _ _,
    fun _ _ _ => (up_slot _ _ _ _).symm⟩

theorem Here.add (h : Here S X) (k : Here S Y) : Here S (X+Y) := add_mem h.mem k.mem

theorem Here.sub (h : Here S X) (k : Here S Y) : Here S (X-Y) := sub_mem h.mem k.mem

theorem Here.mul (h : Here S X) (k : Here S Y) : Here S (X*Y) := mul_mem h.mem k.mem

theorem Here.star (h : Here S X) : Here S (star X) := star_mem h.mem

theorem Here.real (h : Here S X) (r : ℝ) : Here S (r • X) := Flow.mem_real _ h.mem _

theorem Here.scale (h : Here S X) (z : ℂ) : Here S (z • X) :=
  (localAlg _ S).smul_mem h.mem z

theorem Here.one (α : Type) [Fintype α] [DecidableEq α] (S : Finset (Cell L)) :
    Here S (1 : Op (Space L × (Cell L → α))) := one_mem (localAlg _ _)

theorem Here.zero (α : Type) [Fintype α] [DecidableEq α] (S : Finset (Cell L)) :
    Here S (0 : Op (Space L × (Cell L → α))) := zero_mem (localAlg _ _)

theorem here_sum {ι : Type} {f : ι → Op (Space L × (Cell L → α))} {l : Finset ι}
    (h : ∀ j ∈ l, Here S (f j)) : Here S (∑ j ∈ l, f j) := sum_mem fun _ hi => (h _ hi).mem

end Registers
namespace Registers
open Tensor
variable {L : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {S T : Finset (Cell L)} {X Y : Op (Space L × (Cell L → α))}
  {A : Obs L} {s t : Cell L → α} {i : Cell L} {a b : α}

theorem entry_corner (s t : Cell L → α) (X : Op (Space L × (Cell L → α))) (A : Obs L) :
    entry t s (X * corner s A) = entry t s X * A := by
  rw [← up_pin,← mul_assoc,entry_down_right]
  simp [Tensor.pin,single_apply,ite_smul,entry_up_right]

omit [NeZero L] [Fintype α] [DecidableEq α] in
theorem entry_zero (s t : Cell L → α) :
    entry t s (0 : Op (Space L × (Cell L → α))) = 0 := by ext; rfl

theorem entry_kill (h : X * corner s A = 0) (t : Cell L → α) : entry t s X * A = 0 := by
  rw [← entry_corner,h,entry_zero]

theorem entry_fixed (h : up _ A * X = X) (s t : Cell L → α) :
    A * entry s t X = entry s t X := by rw [← entry_up_left,h]

theorem Here.kill (h : Here S X) (hv : ∀ i ∈ S, slot _ i (s i) (s i) * Y = Y)
    (hz : ∀ w u v, entry w s X * entry u v Y = 0) : X * Y = 0 := by
  apply Tensor.ext
  intro p t
  rw [entry_mul,entry_zero]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases he : entry p u X = 0
  · rw [he,zero_mul]
  by_cases hf : entry u t Y = 0
  · rw [hf,mul_zero]
  have h₁ : ∀ i ∈ S, u i = s i := by
    intro i hi
    have k := congrArg (entry u t) (hv i hi)
    rw [slot_entry_left] at k
    by_contra hn
    rw [ite_eq_right hn] at k
    exact hf k.symm
  have h₂ : ∀ i ∈ Sᶜ, p i = u i := fun i hi => h.1.eq hi he
  have h₃ : Sᶜ.piecewise s u = s := by
    funext i
    by_cases hi : i ∈ S
    · rw [Finset.piecewise_compl,Finset.piecewise_eq_of_mem _ _ _ hi,h₁ i hi]
    rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr hi)]
  rw [← h.1.fill h₂ s,h₃]
  exact hz _ _ _

variable {r : ℕ} {u : Site L}

theorem Here.high_vac (h : Here (hood u.1 r) X) (hx : X * corner s (aligned L) = 0)
    (hv : ∀ i ∈ hood u.1 r, slot _ i (s i) (s i) * Y = Y)
    (ha : ∀ i ∈ hood u.1 r, up _ (az i) * Y = Y) : X*Y = 0 := by
  apply h.kill hv
  exact fun w i j => aligned_local (i := u) (On.local_iff.mp (h.on w s)) (entry_kill hx w)
    fun k hk => entry_fixed (ha _ (mem_hood.mpr hk)) i j

theorem Here.full_vac (h : Here (hood u.1 r) X) (hl : Even L) (hL : 2*r+18 < L)
    (hx : X * corner s (code L) = 0) (hv : ∀ i ∈ hood u.1 r, slot _ i (s i) (s i) * Y = Y)
    (ha : ∀ i ∈ hood u.1 (r+7), up _ (az i) * Y = Y ∧ up _ (W i) * Y = Y) :
    X*Y = 0 := by
  apply h.kill hv
  exact fun w i j => code_local (i := u) hl (On.local_iff.mp (h.on w s)) hL (entry_kill hx w)
    fun k hk => ⟨entry_fixed (ha _ (mem_hood.mpr hk)).1 i j,
      entry_fixed (ha _ (mem_hood.mpr hk)).2 i j⟩

theorem balls (s : Cell L → α) (hl : Even L) (hL : 2 ≤ L) :
    Sector.Balls (corner s (code L)) (fun i n => Here (hood i.1 n)) := by
  refine ⟨fun _ _ => Here.zero ..,?_,?_⟩
  · intro i n X hn hx
    obtain ⟨z,hz⟩ := code_scalar hl hL (i := i) hn (On.local_iff.mp (hx.on s s))
    exact ⟨z,by rw [corner_sandwich,hz,map_smul]⟩
  intro i j n X Y z w hd hx hy hz hw
  rw [corner_sandwich,← map_smul] at hz hw
  have hdis : Disjoint (hood i.1 n) (hood j.1 n) := by
    apply Finset.disjoint_left.mpr
    intro k hk he
    have hh := cd_tri i.1 k j.1
    rw [cd_symm k j.1] at hh
    change _ < cd i.1 j.1 at hd
    have := mem_hood.mp hk
    have := mem_hood.mp he
    omega
  have he := code_product (i := i) (j := j) hL (On.local_iff.mp (hx.on s s))
    (On.local_iff.mp (hy.on s s)) (by omega) (corner_inj s hz) (corner_inj s hw)
  rw [corner_sandwich,hx.entry_pair hy hdis,he,map_smul]

end Registers

end LocalRegisters

section PatchNet

/-! ## A local algebra closed under access to active patch Hamiltonians -/

namespace Registers
open Tensor Kitaev.Flow
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {S T : Finset (Cell L)} {X Y : Op (Space L × (Cell L → α))}
  {i j : Cell L} {s : Cell L → α}
  {F : Tests L (Space L × (Cell L → α))} {n : ℕ}

def diameter (R : ℕ) := 12*R+24
def reach (R : ℕ) := 3*R+6
def cover (R : ℕ) := 6*R+12

theorem halo_sub {a b : ℕ} (hab : a ≤ b) (h : S ⊆ T) : halo a S ⊆ halo b T := by
  intro i hi
  obtain ⟨j,hj,he⟩ := mem_halo.mp hi
  exact mem_halo.mpr ⟨j,h hj,he.trans hab⟩

theorem halo_self {a : ℕ} (S : Finset (Cell L)) : S ⊆ halo a S :=
  fun i hi => mem_halo.mpr ⟨i,hi,by simp⟩

theorem halo_hood {a b c : ℕ} (h : i ∈ halo a S) (he : a+b ≤ c) :
    hood i b ⊆ halo c S := by
  obtain ⟨j,hj,hk⟩ := mem_halo.mp h
  exact fun k hh => mem_halo.mpr ⟨j,hj,(cd_tri ..).trans
    ((Nat.add_le_add hk (mem_hood.mp hh)).trans he)⟩

theorem halo_apart {a b c : ℕ} (he : a+b ≤ c) (hn : ¬ Near c S T) :
    Disjoint (halo a S) (halo b T) := by
  refine Finset.disjoint_left.mpr fun k hs ht => hn ?_
  obtain ⟨i,hi,h₁⟩ := mem_halo.mp hs
  obtain ⟨j,hj,h₂⟩ := mem_halo.mp ht
  rw [cd_symm] at h₂
  exact ⟨i,hi,j,hj,(cd_tri ..).trans ((Nat.add_le_add h₁ h₂).trans he)⟩

theorem halo_far {a b c : ℕ} (he : a+b ≤ c) (hn : i ∉ halo c S) :
    Disjoint (halo a S) (hood i b) := by
  refine Finset.disjoint_left.mpr fun k hs ht => hn ?_
  obtain ⟨j,hj,h₁⟩ := mem_halo.mp hs
  have h₂ := mem_hood.mp ht
  rw [cd_symm] at h₂
  exact mem_halo.mpr ⟨j,hj,(cd_tri ..).trans ((Nat.add_le_add h₁ h₂).trans he)⟩

def remote (R : ℕ) (N W : Cell L → Op (Space L × (Cell L → α))) (S : Finset (Cell L)) :=
  {A | ∃ i ∉ halo (reach R) S, A = N i ∨ A = W i}

def patchNet (R : ℕ) (N W : Cell L → Op (Space L × (Cell L → α))) :
    Net L (Space L × (Cell L → α)) where
  D := diameter R
  pos := by unfold diameter; omega
  reg S := localAlg α (halo (cover R) S) ⊓ StarSubalgebra.centralizer ℂ (remote R N W S)
  mono := by
    intro S T h
    refine inf_le_inf (fun A ha => (show Here _ A from ha).mono (halo_sub le_rfl h))
      (StarSubalgebra.centralizer_le _ _ _ ?_)
    rintro A ⟨i,hi,ha⟩
    exact ⟨i,fun e => hi (halo_sub le_rfl h e),ha⟩
  apart := by
    intro S T X Y hx hy hd
    exact Here.comm (show Here _ X from hx.1) (show Here _ Y from hy.1)
      (halo_apart (by unfold cover diameter; omega) hd)

structure Chart (F : Tests L (Space L × (Cell L → α))) (R : ℕ) : Prop where
  eq : F.net = patchNet R F.num F.face
  particle : ∀ i, Here (hood i (R+2)) (F.num i)
  face : ∀ i, Here (hood i (R+2)) (F.face i)

theorem Chart.D (h : Chart F R) : F.net.D = diameter R := by rw [h.eq]; rfl

theorem Chart.mem (h : Chart F R) :
    X ∈ F.net.reg S ↔ Here (halo (cover R) S) X ∧ ∀ i ∉ halo (reach R) S,
      Commute (F.num i) X ∧ Commute (F.face i) X := by
  rw [h.eq]
  change X ∈ localAlg _ _ ⊓ StarSubalgebra.centralizer ℂ (remote R F.num F.face S) ↔ _
  rw [StarSubalgebra.mem_inf,StarSubalgebra.mem_centralizer_iff]
  refine and_congr_right fun _ => ⟨fun he i hi => ⟨(he _ ⟨i,hi,.inl rfl⟩).1,
    (he _ ⟨i,hi,.inr rfl⟩).1⟩,?_⟩
  rintro he A ⟨i,hi,rfl|rfl⟩
  · rw [(F.herm i).star_eq]
    exact ⟨(he i hi).1,(he i hi).1⟩
  rw [(F.ref.reflect i).herm.star_eq]
  exact ⟨(he i hi).2,(he i hi).2⟩

theorem Chart.include_halo (h : Chart F R) (hx : Here (halo (2*R+2) S) X) :
    X ∈ F.net.reg S := by
  apply h.mem.mpr
  refine ⟨hx.mono (halo_sub (by unfold cover; omega) le_rfl),fun i hi => ?_⟩
  have hd : Disjoint (halo (2*R+2) S) (hood i (R+2)) :=
    halo_far (by unfold reach; omega) hi
  exact ⟨(hx.comm (h.particle _) hd).symm,(hx.comm (h.face _) hd).symm⟩

theorem Chart.include_local (h : Chart F R) (hx : Here S X) : X ∈ F.net.reg S :=
  h.include_halo (hx.mono (halo_self _))

theorem Chart.active (h : Chart F R) (hx : X ∈ F.net.reg S)
    (hn : ¬ Commute (F.num i) X) (hy : Here (hood i (2*R+2)) Y)
    (hk : Neutral F Y) : Y ∈ F.net.reg S := by
  have hi : i ∈ halo (reach R) S := by_contra fun e => hn ((h.mem.mp hx).2 i e).1
  exact h.mem.mpr ⟨hy.mono (halo_hood hi (by unfold reach cover; omega)),
    fun j _ => ⟨hk.particle j,hk.face j⟩⟩

theorem Chart.access (h : Chart F R) : Access F := by
  constructor
  · intro S i A ha hn
    exact h.active ha hn ((h.particle _).mono (fun j hj =>
      mem_hood.mpr ((mem_hood.mp hj).trans (by omega)))) (F.num_neutral i)
  intro S i A ha hn
  have hi : i ∈ halo (reach R) S := by_contra fun e => hn ((h.mem.mp ha).2 i e).2
  exact h.mem.mpr ⟨(h.face i).mono (halo_hood hi (by unfold reach cover; omega)),
    fun j _ => ⟨F.N_W j i,F.ref.commute j i⟩⟩

end Registers
namespace Registers
open Tensor Kitaev.Flow
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {S T : Finset (Cell L)} {X Y : Op (Space L × (Cell L → α))}
  {i j : Cell L} {s : Cell L → α}
  {F : Tests L (Space L × (Cell L → α))} {n : ℕ}

theorem Chart.ball (h : Chart F R) (hs : Size F.net.D S n)
    (hx : X ∈ F.net.reg S) (hi : i ∈ S) : Here (hood i (F.net.D*n)) X := by
  apply (h.mem.mp hx).1.mono
  intro p hp
  obtain ⟨j,hj,he⟩ := mem_halo.mp hp
  exact mem_hood.mpr ((cd_tri _ j _).trans ((Nat.add_le_add le_rfl
    (he.trans (show cover R ≤ F.net.D by rw [h.D]; unfold cover diameter; omega))).trans
      (hs.diam _ hi _ hj)))

theorem Chart.long (h : Chart F R) (hs : Size F.net.D S n) :
    12*R+24 ≤ F.net.D*n :=
  (h.D.symm.le).trans (Nat.le_mul_of_pos_right _ hs.pos)

theorem Chart.scalar (h : Chart F R) (hl : Even L) (hp : F.P = corner s (code L)) :
    Flow.Scalar F := by
  intro _ S n X hs hn hx
  obtain ⟨i,hi⟩ := hs.ne
  have hX := h.ball hs hx hi
  have hlen := h.long hs
  rw [Wide,Nat.mul_assoc] at hn
  rw [hp]
  exact (balls s hl (by omega)).scalar (i := (i,false)) (n := F.net.D*n) (by omega) hX

structure Vacuum (F : Tests L (Space L × (Cell L → α))) (R : ℕ) (s : Cell L → α) : Prop where
  low : F.low = true
  code_eq : F.P = corner s (code L)
  empty_eq : F.Pi = corner s (aligned L)
  face : ∀ i, F.face i = up _ (W i)
  remove : ∀ i X, (∀ j ∈ hood i R, F.num j * X = 0) →
    slot _ i (s i) (s i) * X = X ∧ up _ (az i) * X = X

theorem Vacuum.around (hv : Vacuum F R s) (h : Chart F R) (hs : Size F.net.D S n)
    (hi : i ∈ S) (hc : ∀ j ∈ halo (2*F.net.D*n) S, F.num j * X = 0)
    (k : Cell L) (hk : k ∈ hood i (F.net.D*n+7)) :
    slot _ k (s k) (s k) * X = X ∧ up _ (az k) * X = X := by
  have hl := h.long hs
  have ht := mem_hood.mp hk
  apply hv.remove
  intro j hj
  apply hc
  apply mem_halo.mpr
  refine ⟨i,hi,(cd_tri i k j).trans ?_⟩
  have := mem_hood.mp hj
  rw [Nat.mul_assoc]
  omega

theorem Chart.localVacua (h : Chart F R) (hl : Even L) (hv : Vacuum F R s) :
    LocalVacua F := by
  constructor
  · intro S n X Y hs _ hx hz hy
    obtain ⟨i,hi⟩ := hs.ne
    have hk := hv.around h hs hi hy
    rw [hv.empty_eq] at hz
    exact (h.ball hs hx hi).high_vac (u := (i,false)) hz
      (fun j hj => (hk j (mem_hood.mpr (by have : cd i j ≤ F.net.D*n := mem_hood.mp hj; omega))).1)
      (fun j hj => (hk j (mem_hood.mpr (by have : cd i j ≤ F.net.D*n := mem_hood.mp hj; omega))).2)
  intro S n X Y hs hn hx hz hy hw
  obtain ⟨i,hi⟩ := hs.ne
  have hk := hv.around h hs hi hy
  have hlen := h.long hs
  rw [hv.code_eq] at hz
  rw [Short,Nat.mul_assoc] at hn
  refine (h.ball hs hx hi).full_vac (u := (i,false)) hl (by omega) hz (fun j hj =>
    (hk j (mem_hood.mpr (by have : cd i j ≤ F.net.D*n := mem_hood.mp hj; omega))).1) ?_
  intro j hj
  refine ⟨(hk j hj).2,?_⟩
  rw [← hv.face]
  apply hw hv.low
  apply mem_halo.mpr
  have he : cd i j ≤ F.net.D*n+7 := mem_hood.mp hj
  exact ⟨i,hi,by rw [Nat.mul_assoc]; omega⟩

end Registers
namespace Registers
open Tensor Kitaev.Flow
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {S T : Finset (Cell L)} {X Y : Op (Space L × (Cell L → α))}
  {i j : Cell L} {s : Cell L → α}
  {F : Tests L (Space L × (Cell L → α))} {n : ℕ}

open Real
variable {μ a : ℝ} {G : ℕ → ℝ}

theorem window_index {n D : ℕ} (hD : 0 < D) (hn : 2*D ≤ n) :
    ∃ m, D*m + D ≤ n ∧ n ≤ 4*D*m := by
  let m := n/(2*D)
  have he : 2*D*m ≤ n := Nat.mul_div_le _ _
  have h₁ : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have h₂ : D ≤ D*m := Nat.le_mul_of_pos_right D h₁
  have h₃ : n < (m+1)*(2*D) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self m)
  exact ⟨m,by nlinarith,by nlinarith⟩

theorem window_scale {n D m : ℕ} (hm : 0 < μ) (hD : 0 < D)
    (ha : a ≤ finalRate D (μ/4)) (he : n ≤ 4*D*m) : exp (-(μ/4)*m) ≤ exp (-a*n) := by
  have hn : (n:ℝ) ≤ 4*(D:ℝ)*m := by exact_mod_cast he
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans
  rw [finalRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hn hm.le,
    mul_nonneg (by positivity : 0 ≤ μ) (by positivity : 0 ≤ (D:ℝ)*m)]

theorem Chart.acts (h : Chart F R)
    {P : Sector (Space L) (Space L × (Cell L → α))}
    (hg : ∀ i, 0 ≤ G i)
    (hp : ∀ (r : ℕ) (i : Site L) (A : Obs L), Local i r A →
      Observable F.net i.1 μ (P.act A) (G r * ‖A‖))
    (hm : 0 < μ) (he : a ≤ finalRate F.net.D (μ/4)) (hu : X ∈ unitary _)
    (hx : LocalMove F.net X μ) :
    Sector.LocalAction P (star X) a (fun r => 4*G r+exp μ) (fun i n => Here (hood i.1 n)) := by
  intro r i A ha n
  have hD := F.net.pos
  have hG := hg r
  by_cases hn : 2*F.net.D ≤ n
  · obtain ⟨m,h₁,h₂⟩ := window_index hD hn
    obtain ⟨Y,hy,herr⟩ := point_truncate (hx _ _ _ (hp _ _ _ ha)) (by positivity) m
    refine ⟨Y,(h.mem.mp hy).1.mono ?_,?_⟩
    · intro j hj
      obtain ⟨k,hk,hc⟩ := mem_halo.mp hj
      have hh : cover R ≤ F.net.D := by rw [h.D]; unfold cover diameter; omega
      exact mem_hood.mpr ((cd_tri i.1 k j).trans
        ((Nat.add_le_add (mem_hood.mp hk) (hc.trans hh)).trans h₁))
    rw [star_star]
    apply herr.trans
    rw [mul_comm (exp _),← mul_assoc 4]
    have ht := window_scale hm hD he h₂
    gcongr
    exact le_add_of_nonneg_right (exp_pos _).le
  refine ⟨0,Here.zero ..,?_⟩
  rw [star_star,sub_zero,norm_dress hu,P.norm_act]
  have hn' : (n:ℝ) ≤ 2*(F.net.D:ℝ) := by exact_mod_cast (not_le.mp hn).le
  have hs : a*n ≤ μ := by
    apply (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
    rw [finalRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn' hm.le]
  rw [mul_comm (_+exp μ) _,mul_assoc]
  apply le_mul_of_one_le_right (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by positivity : 0 ≤ 4*G r)) (exp_pos _).le)
  rw [← exp_add]; exact one_le_exp (by linarith)

end Registers

end PatchNet

section Occupancy

/-! ## Unit excitation cost for sums of commuting particle counters -/

namespace Flow
open scoped MatrixOrder

section Cost
variable {d : Type} [Fintype d] [DecidableEq d] {A B X : Op d}

def Counted (A : Op d) := 0 ≤ A ∧ ∃ E, IsStarProjection E ∧ A*E = 0 ∧ 1-E ≤ A ∧
  ∀ X, Commute X A → Commute X E

theorem counted_of_projection (h : IsStarProjection A) : Counted A :=
  ⟨h.nonneg,1-A,h.one_sub,by rw [mul_sub,mul_one,h.isIdempotentElem.eq,sub_self],
    by rw [sub_sub_cancel],fun X h => (Commute.one_right X).sub_right h⟩

theorem Counted.add (h : Counted A) (k : Counted B) (hc : Commute A B) : Counted (A+B) := by
  obtain ⟨ha,P,hp,h₁,h₂,h₃⟩ := h
  obtain ⟨hb,Q,hq,h₄,h₅,h₆⟩ := k
  have he := (h₃ B hc.symm)
  have hf := h₆ P he.symm
  have hg := hp.mul hq hf
  have hx : 1-P*Q ≤ A+B := (product_union hp hq hf).trans (add_le_add h₂ h₅)
  have hz : (A+B)*(P*Q) = 0 := by
    rw [add_mul,← mul_assoc,h₁,zero_mul,zero_add,← mul_assoc,he.eq,mul_assoc,h₄,mul_zero]
  refine ⟨add_nonneg ha hb,_,hg,hz,hx,?_⟩
  intro X hX
  have hh (Y : Op d) (hy : Commute Y (A+B)) : P*Q*(Y*(P*Q)) = Y*(P*Q) := by
    have h := zero_of_squeeze hg.one_sub.nonneg hx
      (show (A+B)*(Y*(P*Q)) = 0 by rw [← mul_assoc,hy.symm.eq,mul_assoc,hz,mul_zero])
    rw [sub_mul,one_mul,sub_eq_zero] at h
    exact h.symm
  apply proj_commute hg.isSelfAdjoint (hh X hX)
  apply hh
  apply Commute.star_left
  rw [((add_nonneg ha hb).posSemidef.isHermitian).star_eq]
  exact hX

theorem counted_sum {ι : Type} {s : Finset ι} {f : ι → Op d}
    (h : ∀ i, Counted (f i)) (hc : ∀ i j, Commute (f i) (f j)) :
    Counted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact counted_of_projection ⟨zero_mul _,star_zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih (Commute.sum_right _ _ _ fun _ _ => hc _ _)

theorem sum_zero_iff {ι : Type} {s : Finset ι} {f : ι → Op d} (h : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, f i) * X = 0 ↔ ∀ i ∈ s, f i * X = 0 := by
  constructor
  · exact fun hz i hi => zero_of_squeeze (h i)
      (Finset.single_le_sum (fun j _ => h j) hi) hz
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero

end Cost

theorem units_of_counted {L : ℕ} [NeZero L] {d : Type} [Fintype d] [DecidableEq d]
    {F : Tests L d} (h : ∀ i, Counted (F.num i)) : Units F := by
  intro S
  obtain ⟨_,P,hp,hk,hh,hc⟩ := counted_sum (s := S) h F.N_N
  exact ⟨P,hp,(sum_zero_iff F.pos).mp hk,fun i =>
    (hc _ (Commute.sum_right _ _ _ fun j _ => (F.N_W j i).symm)).symm,hh⟩

end Flow
/-! ## One auxiliary register per cell, with mutually exclusive modes -/

theorem Reflection.map {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
    {A : Op d} (h : Reflection A) (f : Op d →⋆ₐ[ℂ] Op e) : Reflection (f A) :=
  ⟨map_herm f h.herm,by rw [← map_mul,h.sq,map_one]⟩

theorem Checks.map {d e ι : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
    {A : ι → Op d} (h : Checks A) (f : Op d →⋆ₐ[ℂ] Op e) : Checks (fun i => f (A i)) :=
  ⟨fun i => (h.reflect i).map f,fun i j => (h.commute i j).map f⟩

theorem reject_zero {d : Type} [Fintype d] [DecidableEq d] {A X : Op d} :
    reject A * X = 0 ↔ A * X = X := by
  refine ⟨fun h => ?_,reject_fixed⟩
  have e := congrArg (· * X) (double_reject A)
  rw [add_mul,sub_mul,h,one_mul,zero_add,eq_comm,sub_eq_zero] at e
  exact e.symm

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}

abbrev Config (L : ℕ) (α : Type) := Cell L → Option α
abbrev World (L : ℕ) (α : Type) := Space L × Config L α

def blank (L : ℕ) (α : Type) : Config L α := fun _ => none

abbrev copy (α : Type) [Fintype α] [DecidableEq α] : Obs L →⋆ₐ[ℂ] Op (World L α) :=
  up (Config L α)

def empty (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) : Op (World L α) :=
  slot (Space L) i none none

def occupied (i : Cell L) (p : α) : Op (World L α) :=
  slot (Space L) i (some p) (some p)

def drop (i : Cell L) (p : α) : Op (World L α) :=
  slot (Space L) i none (some p)

def sign (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :=
  empty α i + empty α i - 1

def tagged (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :=
  copy α (az i) * sign α i

def ghost (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :=
  reject (tagged α i)

def particles (o : α → Cell L) (b : Cell L) : Op (World L α) :=
  ∑ p, occupied (b-o p) p

def num (o : α → Cell L) (b : Cell L) := ghost α b + particles o b

theorem empty_proj (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :
    IsStarProjection (empty α i) := slot_proj _ _

theorem occupied_proj (i : Cell L) (p : α) : IsStarProjection (occupied i p) := slot_proj _ _

theorem star_drop (i : Cell L) (p : α) : star (drop i p) * drop i p = occupied i p := by
  simp [drop,occupied,slot_star,slot_mul]

theorem empty_sum (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :
    empty α i + ∑ p : α, occupied i p = 1 := by
  simpa only [Fintype.sum_option,empty,occupied] using
    slot_sum (d := Space L) (α := Option α) i

theorem slot_diag_comm {β : Type} [Fintype β] [DecidableEq β] (i j : Cell L) (a b : β) :
    Commute (slot (Space L) i a a) (slot (Space L) j b b) := by
  by_cases e : i = j
  · subst j
    by_cases h : a = b
    · subst b; exact Commute.refl _
    simp only [Commute,SemiconjBy,slot_mul,h,Ne.symm h,ite_false]
  exact slot_comm e _ _ _ _

theorem copy_empty (A : Obs L) (i : Cell L) :
    Commute (copy α A) (empty α i) := up_slot _ _ _ _

theorem copy_drop (A : Obs L) (i : Cell L) (p : α) :
    Commute (copy α A) (drop i p) := up_slot _ _ _ _

theorem copy_occ (A : Obs L) (i : Cell L) (p : α) :
    Commute (copy α A) (occupied i p) := up_slot _ _ _ _

theorem copy_sign (A : Obs L) (i : Cell L) :
    Commute (copy α A) (sign α i) :=
  ((copy_empty _ _).add_right (copy_empty _ _)).sub_right (Commute.one_right _)

theorem sign_reflect (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :
    Reflection (sign α i) := by
  have h := empty_proj α i
  refine ⟨(h.isSelfAdjoint.add h.isSelfAdjoint).sub (IsSelfAdjoint.one _),?_⟩
  unfold sign
  noncomm_ring [h.isIdempotentElem.eq]

theorem tagged_reflect (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :
    Reflection (tagged α i) :=
  ((az_reflect i).map _).mul (sign_reflect α i) (copy_sign _ _)

theorem ghost_proj (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :
    IsStarProjection (ghost α i) := (tagged_reflect α i).defect

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}

theorem on_tag (h : Commute X (copy α (az i))) (k : Commute X (empty α i)) :
    Commute X (tagged α i) :=
  h.mul_right ((k.add_right k).sub_right (Commute.one_right _))

theorem on_ghost (h : Commute X (copy α (az i))) (k : Commute X (empty α i)) :
    Commute X (ghost α i) := accept_commute (on_tag h k).neg_right

theorem ghost_copy (h : Commute A (az i)) : Commute (copy α A) (ghost α i) :=
  on_ghost (h.map _) (copy_empty _ _)

theorem ghost_occ (i j : Cell L) (p : α) : Commute (ghost α i) (occupied j p) :=
  (on_ghost (copy_occ _ _ _).symm (slot_diag_comm _ _ _ _)).symm

theorem ghost_ghost (i j : Cell L) : Commute (ghost α i) (ghost α j) :=
  on_ghost (ghost_copy (az_az j i)).symm
    (on_ghost (copy_empty _ _).symm (slot_diag_comm _ _ _ _)).symm

theorem occ_occ (i j : Cell L) (p q : α) : Commute (occupied i p) (occupied j q) :=
  slot_diag_comm _ _ _ _

theorem num_num (o : α → Cell L) (i j : Cell L) : Commute (num o i) (num o j) := by
  have a (i j : Cell L) : Commute (ghost α i) (particles o j) :=
    Commute.sum_right _ _ _ fun _ _ => ghost_occ _ _ _
  have k : Commute (particles o i) (particles o j) :=
    Commute.sum_right _ _ _ fun _ _ =>
      Commute.sum_left _ _ _ fun _ _ => occ_occ _ _ _ _
  exact ((ghost_ghost _ _).add_right (a i j)).add_left ((a j i).symm.add_right k)

theorem num_copy (h : Commute (az i) A) : Commute (num o i) (copy α A) :=
  (ghost_copy h.symm).symm.add_left
    (Commute.sum_left _ _ _ fun _ _ => (copy_occ _ _ _).symm)

theorem particle_count (o : α → Cell L) (i : Cell L) : Counted (particles o i) :=
  counted_sum (fun _ => counted_of_projection (occupied_proj _ _)) fun _ _ => occ_occ _ _ _ _

theorem num_count (o : α → Cell L) (i : Cell L) : Counted (num o i) :=
  (counted_of_projection (ghost_proj α i)).add (particle_count o i)
    (Commute.sum_right _ _ _ fun _ _ => ghost_occ _ _ _)

theorem num_zero (o : α → Cell L) (i : Cell L) :
    num o i * X = 0 ↔ tagged α i * X = X ∧ ∀ p, occupied (i-o p) p * X = 0 := by
  have he : particles o i * X = 0 ↔ ∀ p, occupied (i-o p) p * X = 0 := by
    simp only [particles,sum_zero_iff (fun p => (occupied_proj (i-o p) p).nonneg),
      Finset.mem_univ,forall_const]
  rw [← he,← reject_zero]
  have hu := (ghost_proj α i).nonneg
  have hv := (particle_count o i).1
  constructor
  · exact fun h => ⟨zero_of_squeeze hu (le_add_of_nonneg_right hv) h,
      zero_of_squeeze hv (le_add_of_nonneg_left hu) h⟩
  rintro ⟨h,k⟩
  rw [num,add_mul,k,ghost,h,zero_add]

theorem sign_of_empty (h : empty α i * X = X) : sign α i * X = X := by
  rw [sign,sub_mul,add_mul,one_mul,h,add_sub_cancel_right]

theorem occupied_kill (h : empty α i * X = X) (p : α) : occupied i p * X = 0 := by
  rw [← h,← mul_assoc,occupied,empty,slot_mul,ite_eq_right (by simp),zero_mul]

theorem remove (ho : ∀ p, cd 0 (o p) ≤ R)
    (h : ∀ j ∈ hood i R, num o j * X = 0) :
    empty α i * X = X ∧ copy α (az i) * X = X := by
  have hz (p : α) : occupied i p * X = 0 := by
    simpa using ((num_zero _ _).mp (h (i+o p)
      (mem_hood.mpr (by rw [cd_offset]; exact ho _)))).2 p
  have he := congrArg (· * X) (empty_sum α i)
  simp only [add_mul,Finset.sum_mul,hz,Finset.sum_const_zero,add_zero,one_mul] at he
  have ht := ((num_zero _ _).mp (h i (mem_hood.mpr (by simp)))).1
  rw [tagged,mul_assoc,sign_of_empty he] at ht
  exact ⟨he,ht⟩

theorem all_zero (ho : ∀ p, cd 0 (o p) ≤ R) :
    (∀ i, num o i * X = 0) ↔ (∀ i, empty α i * X = X) ∧ (∀ i, copy α (az i) * X = X) := by
  constructor
  · intro h
    have hf (i : Cell L) := remove (i := i) ho (X := X) fun j _ => h j
    exact ⟨fun i => (hf i).1,fun i => (hf i).2⟩
  rintro ⟨e,k⟩ i
  exact (num_zero _ _).mpr ⟨by rw [tagged,mul_assoc,sign_of_empty (e _),k],
    fun p => occupied_kill (e _) p⟩

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}

def omega (L : ℕ) [NeZero L] (α : Type) [Fintype α] [DecidableEq α] : Op (World L α) :=
  down (Space L) (Tensor.pin (blank L α))

theorem omega_proj (L : ℕ) [NeZero L] (α : Type) [Fintype α] [DecidableEq α] :
    IsStarProjection (omega L α) := (pin_proj _).map _

theorem copy_omega (A : Obs L) : Commute (copy α A) (omega L α) := Tensor.commute _ _

theorem empty_omega (i : Cell L) : empty α i * omega L α = omega L α := by
  rw [empty,slot,omega,← map_mul]
  congr 1
  ext s t
  rw [change_left]
  by_cases h : s i = none
  · rw [ite_eq_left h,← h,Function.update_eq_self]
  have hn : blank L α ≠ s := fun e => h (by rw [← e]; rfl)
  simp [Tensor.pin,h,hn]

theorem omega_fixed : omega L α * X = X ↔ ∀ i, empty α i * X = X := by
  constructor
  · intro h i
    rw [← h,← mul_assoc,empty_omega]
  intro h
  apply Tensor.ext
  intro s t
  rw [omega,entry_down_left]
  by_cases he : blank L α = s
  · subst s; simp [Tensor.pin,single_apply,ite_smul]
  have hz : ∃ i, s i ≠ none := by
    by_contra! hk; exact he (funext (fun i => (hk i).symm))
  obtain ⟨i,hi⟩ := hz
  have hx := congrArg (entry s t) (h i)
  rw [empty,slot_entry_left,ite_eq_right hi] at hx
  simp [Tensor.pin,he,hx.symm]

theorem vacuum_up {f : Cell L → Obs L} (h : ∀ i, copy α (f i) * X = X) :
    copy α (vacuum (cells L) f) * X = X := by
  apply Tensor.ext
  intro s t
  rw [copy,entry_up_left]
  apply vacuum_fixed
  exact fun i _ => entry_fixed (h i) _ _

theorem corner_fixed {B : Obs L} (h : A*B = B) (k : corner (blank L α) B * X = X) :
    copy α A * X = X := by
  rw [← k,← mul_assoc,copy,up_corner,h]

theorem copy_pin (A : Obs L) : copy α A * omega L α = corner (blank L α) A :=
  up_pin _ _

theorem corner_empty {B : Obs L} (h : corner (blank L α) B * X = X) :
    ∀ i, empty α i * X = X := by
  rw [← omega_fixed]
  rw [← copy_pin] at h
  rw [← h,← mul_assoc,← mul_assoc,(copy_omega B).symm.eq,
    mul_assoc (copy α B) (omega L α) (omega L α),
    (omega_proj L α).isIdempotentElem.eq]

theorem pi_fixed (ho : ∀ p, cd 0 (o p) ≤ R) :
    corner (blank L α) (aligned L) * X = X ↔ ∀ i, num o i * X = 0 := by
  rw [all_zero ho]
  refine ⟨fun h => ⟨corner_empty h,fun i => corner_fixed (az_aligned i) h⟩,?_⟩
  rintro ⟨a,b⟩
  rw [← copy_pin,mul_assoc,omega_fixed.mpr a]
  exact vacuum_up b

theorem code_fixed (ho : ∀ p, cd 0 (o p) ≤ R) :
    corner (blank L α) (code L) * X = X ↔
      (∀ i, num o i * X = 0) ∧ (∀ i, copy α (W i) * X = X) := by
  rw [← pi_fixed ho]
  refine ⟨fun h => ⟨?_,fun i => corner_fixed (W_code i) h⟩,?_⟩
  · rw [← h,← mul_assoc,← map_mul,aligned_code]
  rintro ⟨a,b⟩
  have ha := corner_empty a
  rw [← copy_pin,mul_assoc,omega_fixed.mpr ha,code_factor,map_mul,
    mul_assoc]
  exact (congrArg (copy α (aligned L) * ·) (vacuum_up b)).trans
    (corner_fixed (aligned_proj L).isIdempotentElem.eq a)

end Patch

end Occupancy

section RegisterTests

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}

theorem az_loop (i : Cell L) (j : Site L) : Commute (az i) (loopCheck j) := by
  have h := (loop_path j.1 j.2).dimer i
  rw [bit_pair,cross_zero] at h
  exact h.symm

def tests {M : ℝ} (ho : ∀ p, cd 0 (o p) ≤ R) (hM : 1 ≤ M) (hL : 2 ≤ L) :
    Tests L (World L α) where
  net := patchNet R (num o) (fun i => copy α (W i))
  num := num o
  face i := copy α (W i)
  loop i := copy α (loopCheck i)
  pos i := (num_count o i).1
  ref := (flux_checks L).map _
  cycles := (loop_checks L).map _
  N_N := num_num o
  N_W i j := num_copy (az_W i j)
  N_loop i j := num_copy (az_loop i j)
  W_loop i j := (path_W hL (loop_path j.1 j.2) i).symm.map _
  Pi := corner (blank L α) (aligned L)
  P := corner (blank L α) (code L)
  low := true
  pi_proj := (aligned_proj L).map _
  p_proj := (code_proj L).map _
  pi_vac _ := pi_fixed ho
  vac _ := by simp only [code_fixed ho,forall_const]
  M := M
  Mge := hM

theorem az_support (hi : i ∈ S) : On S (az i) :=
  (On.spin (i := (i,false)) hi _).mul (On.spin (i := (i,true)) hi _)

theorem W_support (i : Cell L) : On (hood i (R+2)) (W i) := by
  have he : i+ex ∈ hood i (R+2) := mem_hood.mpr ((cd_ex i).trans (by omega))
  have hy : i+ey ∈ hood i (R+2) := mem_hood.mpr ((cd_ey i).trans (by omega))
  have hd : i+diagStep ∈ hood i (R+2) := mem_hood.mpr ((cd_diag i).trans (by omega))
  have ht {s : Cell L} (h : s ∈ hood i (R+2)) : On (hood i (R+2)) (ty s) :=
    (On.spin (i := (s,false)) h _).mul (On.spin (i := (s,true)) h _)
  exact (((On.spin (i := (i,false)) (mem_hood.mpr (by simp)) _).mul
    (On.spin (i := (i+diagStep,false)) hd _)).mul ((ht he).mul (ht hy))).mul
    ((az_support he).mul (az_support hd))

theorem Here_reject (h : Here S X) : Here S (reject X) := by
  rw [reject,accept,← sub_eq_add_neg]
  exact ((Here.one _ _).sub h).scale _

theorem ghost_support (hi : i ∈ S) : Here S (ghost α i) := by
  have hh : Here S (empty α i) := here_slot hi _ _
  exact Here_reject ((here_up _ (az_support hi)).mul ((hh.add hh).sub (Here.one _ _)))

theorem num_support (ho : ∀ p, cd 0 (o p) ≤ R) (i : Cell L) :
    Here (hood i (R+2)) (num o i) := by
  apply (ghost_support (mem_hood.mpr (by simp))).add
  apply here_sum
  intro p _
  apply here_slot
  rw [mem_hood,sub_eq_add_neg,cd_offset,cd_neg]
  exact (ho p).trans (by omega)

variable {M : ℝ} (ho : ∀ p, cd 0 (o p) ≤ R) (hM : 1 ≤ M) (hL : 2 ≤ L)

theorem chart : Chart (tests ho hM hL) R :=
  ⟨rfl,num_support ho,fun i => here_up _ (W_support i)⟩

theorem vac : Vacuum (tests ho hM hL) R (blank L α) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,fun _ _ => remove ho⟩

theorem placement (hl : Even L) : Placement (tests ho hM hL) (copy α) where
  low := rfl
  scalar := (chart ho hM hL).scalar hl (vac ho hM hL).code_eq
  loop _ := rfl
  face _ := rfl
  mem h := (chart ho hM hL).include_local (here_up _ h)
  nonzero := by
    intro h
    apply code_ne hL hl
    apply corner_inj (blank L α)
    rw [map_zero]
    exact h

theorem units : Flow.Units (tests ho hM hL) :=
  units_of_counted fun i => num_count o i

end Patch
/-! ## The coherent auxiliary mode and a local exchange of two states -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}

def Normal (χ : α → ℝ) := ∑ p, χ p ^ 2 = 1

def coherent (χ : α → ℝ) (i : Cell L) : Op (World L α) :=
  ∑ p, χ p • drop i p

def select (χ : α → ℝ) (i : Cell L) := star (coherent χ i) * coherent χ i

def toggle (χ : α → ℝ) (i : Cell L) :=
  1 - star (empty α i - coherent χ i) * (empty α i - coherent χ i)

theorem drop_empty (i : Cell L) (p : α) : drop i p * empty α i = 0 := by
  simp [drop,empty,slot_mul]

theorem empty_drop (i : Cell L) (p : α) : empty α i * drop i p = drop i p := by
  simp [drop,empty,slot_mul]

theorem drop_star (i : Cell L) (p q : α) :
    drop i p * star (drop i q) = if p = q then empty α i else 0 := by
  simp [drop,empty,slot_star,slot_mul]

theorem empty_coherent (χ : α → ℝ) (i : Cell L) :
    empty α i * coherent χ i = coherent χ i := by
  simp only [coherent,Finset.mul_sum,Matrix.mul_smul,empty_drop]

theorem coherent_empty (χ : α → ℝ) (i : Cell L) :
    coherent χ i * empty α i = 0 := by
  simp only [coherent,Finset.sum_mul,Matrix.smul_mul,drop_empty,smul_zero,Finset.sum_const_zero]

theorem drop_coherent (χ : α → ℝ) (i : Cell L) (p : α) :
    drop i p * star (coherent χ i) = χ p • empty α i := by
  simp [coherent,star_sum,star_smul,Finset.mul_sum,drop_star,smul_ite]

theorem coherent_star (hn : Normal χ) (i : Cell L) :
    coherent χ i * star (coherent χ i) = empty α i := by
  calc
    _ = (∑ p, χ p ^ 2) • empty α i := by
      conv_lhs => lhs; unfold coherent
      simp only [Finset.sum_mul,Matrix.smul_mul,
        drop_coherent,smul_smul,Finset.sum_smul,sq]
    _ = _ := by rw [show ∑ p, χ p ^ 2 = 1 from hn,one_smul]

theorem empty_star (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :
    star (empty α i) = empty α i := (empty_proj _ _).isSelfAdjoint

theorem star_empty (χ : α → ℝ) (i : Cell L) :
    star (coherent χ i) * empty α i = star (coherent χ i) := by
  simpa only [star_mul,empty_star] using congrArg star (empty_coherent χ i)

theorem empty_star_coherent (χ : α → ℝ) (i : Cell L) :
    empty α i * star (coherent χ i) = 0 := by
  simpa only [star_mul,empty_star,star_zero] using congrArg star (coherent_empty χ i)

theorem toggle_reflect (hn : Normal χ) (i : Cell L) : Reflection (toggle χ i) := by
  let A := empty α i - coherent χ i
  have hp := (empty_proj α i).isIdempotentElem.eq
  have ha : A * star A = empty α i + empty α i := by
    rw [show A = empty α i - coherent χ i from rfl,star_sub,empty_star,
      sub_mul,mul_sub,mul_sub,hp,empty_star_coherent,coherent_empty,coherent_star hn]
    abel
  have hb : empty α i * A = A := by unfold A; rw [mul_sub,hp,empty_coherent]
  have hc : star A * A * (star A * A) = star A * A + star A * A := by
    rw [mul_assoc,← mul_assoc A,ha,add_mul,hb,mul_add]
  refine ⟨show IsSelfAdjoint (1 - star A * A) from by
    rw [IsSelfAdjoint,star_sub,star_one,star_mul,star_star],?_⟩
  change (1 - star A * A) * (1 - star A * A) = 1
  rw [sub_mul,one_mul,mul_sub (star A * A) 1,mul_one,hc]
  abel

theorem toggle_empty (χ : α → ℝ) (i : Cell L) :
    toggle χ i * empty α i = star (coherent χ i) := by
  rw [toggle,sub_mul,one_mul,mul_assoc,sub_mul,(empty_proj α i).isIdempotentElem.eq,
    coherent_empty,sub_zero,star_sub,empty_star,sub_mul,star_empty,
    (empty_proj α i).isIdempotentElem.eq,sub_sub_cancel]

theorem empty_toggle (χ : α → ℝ) (i : Cell L) : empty α i * toggle χ i = coherent χ i := by
  have he : star (toggle χ i) = toggle χ i := by
    rw [toggle,star_sub,star_one,star_mul,star_star]
  simpa only [star_mul,he,empty_star,star_star] using congrArg star (toggle_empty χ i)

theorem coherent_toggle (hn : Normal χ) (i : Cell L) :
    coherent χ i * toggle χ i = empty α i := by
  rw [← empty_toggle,mul_assoc,(toggle_reflect hn _).sq,mul_one]

theorem select_toggle (hn : Normal χ) (i : Cell L) :
    select χ i * toggle χ i = star (coherent χ i) := by
  rw [select,mul_assoc,coherent_toggle hn,star_empty]

theorem select_empty (χ : α → ℝ) (i : Cell L) : select χ i * empty α i = 0 := by
  rw [select,mul_assoc,coherent_empty,mul_zero]

end Patch

end RegisterTests

section Gates

/-! ## Rotating the physical sector into the coherent mode -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}

def Qz (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :=
  copy α (reject (az i))

def gate (χ : α → ℝ) (i : Cell L) :=
  (1-Qz α i) + toggle χ i * Qz α i

def gates (L : ℕ) [NeZero L] (χ : α → ℝ) :=
  word (cells L) (gate χ)

def V (L : ℕ) [NeZero L] (χ : α → ℝ) := gates L χ * omega L α

theorem Qz_proj (α : Type) [Fintype α] [DecidableEq α] (i : Cell L) :
    IsStarProjection (Qz α i) := (az_reflect _).defect.map _

theorem here_coherent (hi : i ∈ S) : Here S (coherent χ i) :=
  here_sum fun _ _ => (here_slot hi _ _).real _

theorem here_toggle (hi : i ∈ S) : Here S (toggle χ i) := by
  have h : Here S (empty α i - coherent χ i) := (here_slot hi _ _).sub (here_coherent hi)
  exact (Here.one _ _).sub (h.star.mul h)

theorem here_gate (hi : i ∈ S) : Here S (gate χ i) := by
  have h : Here S (Qz α i) := here_up _ (by
    rw [reject,accept,← sub_eq_add_neg]
    exact ((On.one _).sub (az_support hi)).smul _)
  exact ((Here.one _ _).sub h).add ((here_toggle hi).mul h)

theorem copy_coherent (χ : α → ℝ) (i : Cell L) (A : Obs L) :
    Commute (copy α A) (coherent χ i) :=
  Commute.sum_right _ _ _ fun _ _ => (copy_drop _ _ _).smul_right _

theorem copy_toggle (χ : α → ℝ) (i : Cell L) (A : Obs L) :
    Commute (copy α A) (toggle χ i) := by
  have h (B : Obs L) : Commute (copy α B) (empty α i - coherent χ i) :=
    (copy_empty _ _).sub_right (copy_coherent _ _ _)
  exact (Commute.one_right _).sub_right ((Commute.star_right (by
    rw [← map_star]; apply h)).mul_right (h A))

theorem gate_gate (χ : α → ℝ) (i j : Cell L) : Commute (gate χ i) (gate χ j) := by
  by_cases h : i = j
  · rw [h]
  exact (here_gate (Finset.mem_singleton_self _)).comm (here_gate (Finset.mem_singleton_self _))
    (Finset.disjoint_singleton.mpr h)

theorem toggle_toggle (χ : α → ℝ) (i j : Cell L) : Commute (toggle χ i) (toggle χ j) := by
  by_cases h : i = j
  · rw [h]
  exact (here_toggle (Finset.mem_singleton_self _)).comm
    (here_toggle (Finset.mem_singleton_self _)) (Finset.disjoint_singleton.mpr h)

theorem toggle_gate (χ : α → ℝ) (i j : Cell L) : Commute (toggle χ i) (gate χ j) := by
  have h : Commute (toggle χ i) (Qz α j) := (copy_toggle _ _ _).symm
  exact ((Commute.one_right _).sub_right h).add_right ((toggle_toggle _ _ _).mul_right h)

theorem copy_Qz (h : Commute A (az i)) : Commute (copy α A) (Qz α i) :=
  (accept_commute h.neg_right).map _

theorem copy_gate (χ : α → ℝ) (h : Commute A (az i)) : Commute (copy α A) (gate χ i) :=
  ((Commute.one_right _).sub_right (copy_Qz h)).add_right
    ((copy_toggle _ _ _).mul_right (copy_Qz h))

theorem copy_gates (χ : α → ℝ) (h : ∀ i, Commute A (az i)) :
    Commute (copy α A) (gates L χ) :=
  word_commute fun i _ => copy_gate χ (h i)

theorem copy_V (χ : α → ℝ) (h : ∀ i, Commute A (az i)) : Commute (copy α A) (V L χ) :=
  (copy_gates _ h).mul_right (copy_omega _)

theorem Qz_V (χ : α → ℝ) (i : Cell L) : Commute (Qz α i) (V L χ) :=
  copy_V χ fun _ => (accept_commute (az_az _ i).neg_right).symm

theorem gate_Qz (χ : α → ℝ) (i : Cell L) : gate χ i * Qz α i = toggle χ i * Qz α i := by
  rw [gate,add_mul,sub_mul,one_mul,mul_assoc,(Qz_proj α i).isIdempotentElem.eq,
    sub_self,zero_add]

theorem gate_reflect (hn : Normal χ) (i : Cell L) : Reflection (gate χ i) := by
  have hc : Commute (Qz α i) (toggle χ i) := copy_toggle _ _ _
  have ht := toggle_reflect hn i
  have hp := Qz_proj α i
  constructor
  · change star (gate χ i) = _
    rw [gate,star_add,star_sub,star_one,star_mul,hp.isSelfAdjoint.star_eq,
      ht.herm.isSelfAdjoint.star_eq,hc.eq]
  · calc
      gate χ i * gate χ i =
          gate χ i - gate χ i * Qz α i + toggle χ i * (gate χ i * Qz α i) := by
        conv_lhs => rhs; unfold gate
        rw [mul_add,mul_sub,mul_one,← mul_assoc,(toggle_gate χ i i).symm.eq,mul_assoc]
      _ = 1 := by
        rw [gate_Qz,← mul_assoc,ht.sq,one_mul,gate]
        abel

theorem gates_reflect (hn : Normal χ) (L : ℕ) [NeZero L] : Reflection (gates L χ) :=
  Checks.word_reflect ⟨gate_reflect hn,gate_gate χ⟩ _

theorem nodup (L : ℕ) [NeZero L] : (cells L).Nodup := Finset.nodup_toList _

theorem gates_split (χ : α → ℝ) (i : Cell L) :
    gates L χ = gate χ i * word ((cells L).erase i) (gate χ) :=
  word_perm (List.perm_cons_erase (mem_cells i)) fun _ _ _ _ => gate_gate _ _ _

theorem gate_rest (χ : α → ℝ) (i : Cell L) (hx : Here {i} X) :
    Commute X (word ((cells L).erase i) (gate χ)) := by
  apply word_commute
  intro j hj
  exact hx.comm (here_gate (Finset.mem_singleton_self _))
    (Finset.disjoint_singleton.mpr (((nodup L).mem_erase_iff.mp hj).1.symm))

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}

theorem split_V (χ : α → ℝ) (i : Cell L) :
    ∃ Y Z : Op (World L α), V L χ = Y + toggle χ i * Z ∧
      V L χ * Qz α i = toggle χ i * Z ∧ empty α i * Y = Y ∧ empty α i * Z = Z := by
  let D := word ((cells L).erase i) (gate χ) * omega L α
  have he : empty α i * D = D := by
    rw [show D = word ((cells L).erase i) (gate χ) * omega L α from rfl,
      (gate_rest χ i (show Here {i} (empty α i) from here_slot (by simp) _ _)).left_comm,
      empty_omega]
  have hv : V L χ = gate χ i * D := by rw [V,gates_split χ i,mul_assoc]
  have hc : Commute (Qz α i) (empty α i) := copy_empty _ _
  have hd : Commute (Qz α i) (gate χ i) :=
    copy_gate _ (accept_commute (az_az i i).neg_right).symm
  have hz : empty α i * (Qz α i * D) = Qz α i * D := by rw [hc.symm.left_comm,he]
  refine ⟨D - Qz α i * D,Qz α i * D,?_,?_,?_,hz⟩
  · rw [hv,gate,add_mul,sub_mul,one_mul,mul_assoc]
  · rw [← (Qz_V χ i).eq,hv,← mul_assoc,hd.eq,gate_Qz,mul_assoc]
  rw [mul_sub,he,hz]

theorem select_V (hn : Normal χ) (i : Cell L) :
    select χ i * V L χ = V L χ * Qz α i := by
  obtain ⟨Y,Z,hv,hq,hy,hz⟩ := split_V χ i
  have he : select χ i * Y = 0 := by rw [← hy,← mul_assoc,select_empty,zero_mul]
  rw [hq,hv,mul_add,he,zero_add,← mul_assoc,select_toggle hn,← toggle_empty,mul_assoc,hz]

theorem drop_V (hn : Normal χ) (i : Cell L) (p : α) :
    drop i p * V L χ = χ p • (toggle χ i * (V L χ * Qz α i)) := by
  obtain ⟨Y,Z,hv,hq,hy,hz⟩ := split_V χ i
  have he : drop i p * Y = 0 := by rw [← hy,← mul_assoc,drop_empty,zero_mul]
  have h : toggle χ i * Z = star (coherent χ i) * Z := by
    rw [← toggle_empty,mul_assoc,hz]
  rw [hq,← mul_assoc,(toggle_reflect hn _).sq,one_mul,hv,mul_add,he,zero_add,h,← mul_assoc,
    drop_coherent,Matrix.smul_mul,hz]

theorem empty_V (χ : α → ℝ) (i : Cell L) :
    empty α i * V L χ = V L χ - V L χ * Qz α i := by
  obtain ⟨Y,Z,hv,hq,hy,hz⟩ := split_V χ i
  have he : coherent χ i * Z = 0 := by rw [← hz,← mul_assoc,coherent_empty,zero_mul]
  rw [hq,hv,mul_add,hy,← mul_assoc,empty_toggle,he,add_zero,add_sub_cancel_right]

theorem ghost_V (χ : α → ℝ) (i : Cell L) : ghost α i * V L χ = 0 := by
  have h : sign α i * V L χ = copy α (az i) * V L χ := by
    have e : Qz α i + Qz α i = 1 - copy α (az i) := by
      rw [Qz,← map_add,double_reject,map_sub,map_one]
    have he := congrArg (· * V L χ) e
    rw [add_mul,(Qz_V _ _).eq,sub_mul,one_mul] at he
    rw [sign,sub_mul,add_mul,empty_V,one_mul]
    linear_combination (norm := abel) -he
  rw [ghost,reject_zero,tagged,mul_assoc,h,← mul_assoc,((az_reflect i).map (copy α)).sq,
    one_mul]

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}

theorem cross_Qz (h : Cross A (az i) 1) :
    copy α A * Qz α i = (1-Qz α i) * copy α A := by
  have he : A * reject (az i) = accept (az i) * A := by
    have e := cross_accept _ h
    rw [sign₂_one,neg_one_smul] at e
    change A * accept (az i) = reject (az i) * A at e
    rw [reject_eq,mul_sub,mul_one,e,reject_eq,sub_mul,one_mul,sub_sub_cancel]
  rw [Qz,← map_mul,he,map_mul,reject_eq,map_sub,map_one,sub_sub_cancel]

theorem cross_gate (hn : Normal χ) (h : Cross A (az i) 1) :
    copy α A * gate χ i = toggle χ i * (gate χ i * copy α A) := by
  have he : copy α A * (1-Qz α i) = Qz α i * copy α A := by
    rw [mul_sub,mul_one,cross_Qz h,sub_mul,one_mul,sub_sub_cancel]
  rw [gate,mul_add,he,(copy_toggle _ _ _).left_comm,cross_Qz h,add_mul,mul_add,
    ← mul_assoc (toggle χ i) (toggle χ i * Qz α i),← mul_assoc (toggle χ i) (toggle χ i),
    (toggle_reflect hn i).sq,one_mul,add_comm]

theorem arc_gates (hn : Normal χ) (h : Arc i j A) :
    copy α A * gates L χ = toggle χ i * (toggle χ j * (gates L χ * copy α A)) := by
  by_cases e : i = j
  · subst j
    rw [← mul_assoc,(toggle_reflect hn i).sq,one_mul]
    exact (copy_gates _ fun k => by simpa using h.dimer k).eq
  have hi : Cross A (az i) 1 := by simpa [δ,Ne.symm e] using h.dimer i
  have hj : Cross A (az j) 1 := by simpa [δ,e] using h.dimer j
  let l := ((cells L).erase i).erase j
  have hm : Commute (copy α A) (word l (gate χ)) := by
    apply word_commute
    intro k hk
    have hh := ((nodup L).erase i).mem_erase_iff.mp hk
    have hk' := (nodup L).mem_erase_iff.mp hh.2
    exact copy_gate _ (by simpa [δ,Ne.symm hh.1,Ne.symm hk'.1] using h.dimer k)
  have gs : gates L χ = gate χ i * (gate χ j * word l (gate χ)) := by
    rw [gates_split χ i]
    exact congrArg (gate χ i * ·) (word_perm
      (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm e)).mpr (mem_cells j)))
      (fun _ _ _ _ => gate_gate _ _ _))
  rw [gs,← mul_assoc,cross_gate hn hi,mul_assoc,mul_assoc,← mul_assoc (copy α A),
    cross_gate hn hj,mul_assoc,mul_assoc,hm.eq,(toggle_gate χ j i).symm.left_comm]
  simp only [mul_assoc]

theorem arc_V (hn : Normal χ) (h : Arc i j A) :
    copy α A * (toggle χ j * V L χ) = toggle χ i * (V L χ * copy α A) := by
  rw [(copy_toggle _ _ _).left_comm,V,← mul_assoc (copy α A),arc_gates hn h]
  simp only [mul_assoc]
  rw [(toggle_toggle χ j i).left_comm,← mul_assoc (toggle χ j),
    (toggle_reflect hn j).sq,one_mul,(copy_omega A).eq]

theorem coherent_V (hn : Normal χ) (h : Arc i j A) :
    star (coherent χ i) * copy α A * toggle χ j * (V L χ * Qz α j) =
      V L χ * copy α (reject (az i) * A * reject (az j)) := by
  rw [← mul_assoc,mul_assoc (star _ * _),mul_assoc (star _),arc_V hn h,
    ← mul_assoc (star _),← select_toggle hn, mul_assoc (select χ i) (toggle χ i),
    (toggle_reflect hn i).sq,mul_one,← mul_assoc,select_V hn]
  simp only [Qz,map_mul,mul_assoc]

end Patch

end Gates

section Kinetic

/-! ## Positive forms with operator-valued entries -/

namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}

def form (d : Cell L → Op (World L α)) : Mat L →ₗ[ℝ] Op (World L α) where
  toFun M := ∑ i, ∑ j, star (d i) * copy α (rep L M i j) * d j
  map_add' M N := by
    simp only [map_add,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' x M := by
    rw [← Complex.coe_smul]
    simp only [map_smul,Matrix.smul_apply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,
      RingHom.id_apply]
    simp only [Complex.coe_smul]

theorem form_eq (d : Cell L → Op (World L α)) (M : Mat L) :
    form d M = ∑ i, ∑ j, star (d i) * copy α (rep L M i j) * d j := rfl

theorem form_one (d : Cell L → Op (World L α)) :
    form d 1 = ∑ i, star (d i) * d i := by
  simp [form_eq,Matrix.one_apply,apply_ite (copy α),mul_ite,ite_mul]

theorem form_star (d : Cell L → Op (World L α)) (M : Mat L) :
    form d (star M) = star (form d M) := by
  simp only [form_eq,map_star,Matrix.star_apply,star_sum,star_mul,star_star,mul_assoc]
  exact Finset.sum_comm

theorem form_square (d : Cell L → Op (World L α)) (B : Mat L) :
    form d (star B * B) =
      ∑ k, star (∑ i, copy α (rep L B k i) * d i) * (∑ i, copy α (rep L B k i) * d i) := by
  simp only [form_eq,map_mul,map_star,Matrix.mul_apply,Matrix.star_apply,
    Finset.mul_sum,Finset.sum_mul,mul_assoc,star_sum,star_mul,map_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem form_nonneg (d : Cell L → Op (World L α)) (h : ∀ g, 0 ≤ M g) : 0 ≤ form d M := by
  choose B hB using fun g => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h g)
  rw [show M = star B * B from funext hB,form_square]
  exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

theorem form_bound (d : Cell L → Op (World L α))
    (h : ∀ g, r • (1 : Op (Cell L)) ≤ M g) : r • form d 1 ≤ form d M := by
  have hp : 0 ≤ form d (M - r • 1) := by
    apply form_nonneg
    intro g
    rw [Pi.sub_apply,Pi.smul_apply,Pi.one_apply]
    exact sub_nonneg.mpr (h g)
  rwa [map_sub,map_smul,sub_nonneg] at hp

theorem form_kill (h : ∀ i, d i * X = 0) (M : Mat L) : form d M * X = 0 := by
  simp only [form_eq,Finset.sum_mul,mul_assoc,h,mul_zero,Finset.sum_const_zero]

def residual (χ : α → ℝ) (i : Cell L) (p : α) := drop i p - χ p • coherent χ i

theorem coherent_V_right (hn : Normal χ) (i : Cell L) :
    coherent χ i * V L χ = toggle χ i * (V L χ * Qz α i) := by
  rw [coherent,Finset.sum_mul]
  simp only [Matrix.smul_mul,drop_V hn,smul_smul,← sq,← Finset.sum_smul]
  rw [show ∑ p, χ p ^ 2 = 1 from hn,one_smul]

theorem residual_V (hn : Normal χ) (i : Cell L) (p : α) :
    residual χ i p * V L χ = 0 := by
  rw [residual,sub_mul,Matrix.smul_mul,drop_V hn,coherent_V_right hn,sub_self]

theorem residual_sum (hn : Normal χ) (i : Cell L) :
    (∑ p, star (residual χ i p) * residual χ i p) =
      (∑ p : α, occupied i p) - select χ i := by
  have h (p : α) : star (residual χ i p) * residual χ i p =
      occupied i p - star (χ p • drop i p) * coherent χ i -
      star (coherent χ i) * (χ p • drop i p) + χ p ^ 2 • select χ i := by
    simp only [residual,star_sub,star_smul,star_trivial,sub_mul,mul_sub,star_drop,
      Matrix.mul_smul,Matrix.smul_mul,smul_smul,sq,select]
    abel
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,← star_sum,← Finset.sum_smul,show ∑ p, χ p ^ 2 = 1 from hn,
    one_smul,← show coherent χ i = ∑ p, χ p • drop i p from rfl,select]
  abel

theorem form_V (hn : Normal χ) (M : Mat L) :
    form (coherent χ) M * V L χ = V L χ * copy α (matter L M) := by
  simp only [form_eq,matter_eq,map_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,coherent_V_right hn,← mul_assoc,coherent_V hn (rep_arc M i j)]

end Patch
namespace Patch
open Tensor Registers Paths Kitaev.Flow
open scoped MatrixOrder
variable {L R : ℕ} [NeZero L] {α : Type} [Fintype α] [DecidableEq α]
  {i j b : Cell L} {p q : α} {o : α → Cell L} {A : Obs L}
  {X Y : Op (World L α)} {S : Finset (Cell L)}
  {χ ψ : α → ℝ}
  {M N : Mat L} {r : ℝ} {d : Cell L → Op (World L α)} {c : Cell L → α → Op (World L α)}

section Pick
variable {E : Type} [AddCommMonoid E]

def pick (o : α → Cell L) (f : α → E) (a : Cell L) :=
  ∑ p, if o p = a then f p else 0

omit [NeZero L] in
theorem pick_at (ho : Function.Injective o) (f : α → E) (p : α) : pick o f (o p) = f p := by
  simp [pick,ho.eq_iff]

omit [NeZero L] [DecidableEq α] in
theorem pick_off (ho : i ∉ Set.range o) (f : α → E) : pick o f i = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => ho ⟨_,h⟩)

omit [DecidableEq α] in
theorem pick_sum (o : α → Cell L) (f : Cell L → α → E) :
    (∑ i, pick o (f i) (b-i)) = ∑ p, f (b-o p) p := by
  unfold pick
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h (i : Cell L) : o p = b-i ↔ i = b-o p := by
    constructor <;> intro e <;> rw [e,sub_sub_cancel]
  simp only [h,Fintype.sum_ite_eq']

omit [NeZero L] in
theorem pick_congr {G : Type} [AddCommMonoid G] (ho : Function.Injective o)
    (f : α → E) (T : E → G) (ht : T 0 = 0) (i : Cell L) :
    T (pick o f i) = pick o (fun p => T (f p)) i := by
  by_cases h : i ∈ Set.range o
  · obtain ⟨p,rfl⟩ := h
    rw [pick_at ho,pick_at ho]
  rw [pick_off h,pick_off h,ht]

end Pick

def groupAt (o : α → Cell L) (c : Cell L → α → Op (World L α)) (b i : Cell L) :=
  pick o (c i) (b-i)

def shared (o : α → Cell L) (c : Cell L → α → Op (World L α)) :
    Mat L →ₗ[ℝ] Op (World L α) := ∑ b, form (groupAt o c b)

def kinetic (o : α → Cell L) (χ : α → ℝ) : Mat L →ₗ[ℝ] Op (World L α) :=
  form (coherent χ) + shared o (residual χ)

theorem shared_eq (o : α → Cell L) (c : Cell L → α → Op (World L α)) (M : Mat L) :
    shared o c M = ∑ b, form (groupAt o c b) M := by rw [shared,LinearMap.sum_apply]

theorem group_one (ho : Function.Injective o) (c : Cell L → α → Op (World L α)) (b : Cell L) :
    form (groupAt o c b) 1 = ∑ p, star (c (b-o p) p) * c (b-o p) p := by
  rw [form_one,← pick_sum (b := b) o (fun i p => star (c i p) * c i p)]
  exact Finset.sum_congr rfl fun i _ =>
    pick_congr ho (c i) (fun X => star X * X) (by simp) _

theorem local_one (ho : Function.Injective o) (b : Cell L) :
    form (groupAt o drop b) 1 = particles o b := by
  simp only [group_one ho,star_drop,particles]

omit [DecidableEq α] in
theorem torus_sum {E : Type} [AddCommMonoid E] (o : α → Cell L) (f : Cell L → α → E) :
    (∑ b, ∑ p, f (b-o p) p) = ∑ i, ∑ p, f i p := by
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Cell L))]
  exact Finset.sum_congr rfl fun p _ => Equiv.sum_comp (Equiv.subRight (o p)) (fun i => f i p)

theorem shared_one (ho : Function.Injective o) (c : Cell L → α → Op (World L α)) :
    shared o c 1 = ∑ i, ∑ p, star (c i p) * c i p := by
  simp only [shared_eq,group_one ho]
  exact torus_sum o (fun i p => star (c i p) * c i p)

theorem kinetic_one (ho : Function.Injective o) (hn : Normal χ) :
    kinetic o χ 1 = ∑ b, particles o b := by
  rw [kinetic,LinearMap.add_apply,form_one,shared_one ho,← Finset.sum_add_distrib]
  rw [show (∑ b, particles o b) = _ from torus_sum o occupied]
  exact Finset.sum_congr rfl fun i _ => by rw [residual_sum hn,select,add_sub_cancel]

theorem kinetic_bound (o : α → Cell L) (χ : α → ℝ)
    (h : ∀ g, r • (1 : Op (Cell L)) ≤ M g) :
    r • kinetic o χ 1 ≤ kinetic o χ M := by
  simp only [kinetic,LinearMap.add_apply,shared_eq,smul_add,Finset.smul_sum]
  exact add_le_add (form_bound _ h) (Finset.sum_le_sum fun _ _ => form_bound _ h)

theorem kinetic_V (o : α → Cell L) (hn : Normal χ) (M : Mat L) :
    kinetic o χ M * V L χ = V L χ * copy α (matter L M) := by
  have hz (b i : Cell L) : groupAt o (residual χ) b i * V L χ = 0 := by
    simp only [groupAt,pick,Finset.sum_mul,ite_mul,residual_V hn,zero_mul,ite_self,
      Finset.sum_const_zero]
  simp only [kinetic,LinearMap.add_apply,shared_eq,add_mul,form_V hn,Finset.sum_mul,
    form_kill (hz _),Finset.sum_const_zero,add_zero]

end Patch

end Kinetic

end Kitaev
