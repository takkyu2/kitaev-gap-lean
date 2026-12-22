module

public import Kitaev.Spin

/-!
# The four-dimensional commuting reference code

This module establishes the two global parity relations among face and dimer checks on an
even torus, proves that a pair of flux defects realizes the fifth energy level, and
constructs two pairs of logical Pauli string operators that can be positioned away from
any prescribed local ball.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Colour

/-! ## The two equivalence classes of diagonal steps -/

section Colours
variable {L : ℕ}

def colour (hl : Even L) (r : Cell L) : Bit := ZMod.castHom hl.two_dvd Bit (r.1 + r.2)

@[simp] theorem colour_zero (hl : Even L) : colour hl 0 = 0 := by simp [colour]
@[simp] theorem colour_ex (hl : Even L) : colour hl ex = 1 := by
  unfold colour ex; rw [add_zero, map_one]
@[simp] theorem colour_ey (hl : Even L) : colour hl ey = 1 := by
  unfold colour ey; rw [zero_add, map_one]

theorem colour_add (hl : Even L) (r s : Cell L) :
    colour hl (r+s) = colour hl r + colour hl s := by
  simp only [colour, Prod.fst_add, Prod.snd_add, map_add]
  abel

theorem colour_sub (hl : Even L) (r s : Cell L) :
    colour hl (r-s) = colour hl r - colour hl s := by
  simp only [colour, Prod.fst_sub, Prod.snd_sub, map_add, map_sub]
  abel

@[simp] theorem colour_diag (hl : Even L) : colour hl diagStep = 0 := by
  simp [diagStep, colour_add]

@[simp] theorem colour_anti (hl : Even L) : colour hl antiStep = 0 := by
  simp [antiStep, colour_sub]

theorem colour_translate (hl : Even L) (r : Cell L) (n m : ℕ) :
    colour hl (r + ((n : ZMod L),(m : ZMod L))) = colour hl r + (n + m : ℕ) := by
  rw [colour_add]
  simp only [colour, map_add, map_natCast, Nat.cast_add]

theorem diagonal_connected [NeZero L] (hl : Even L) {R : Cell L → Cell L → Prop}
    (he : Equivalence R) (hd : ∀ r, R r (r + diagStep)) (ha : ∀ r, R r (r + antiStep))
    {r s : Cell L} (h : colour hl r = colour hl s) : R r s := by
  let G : Cell L → Prop := fun t => ∀ u, R u (u+t)
  have hp {a b : Cell L} (h₁ : G a) (h₂ : G b) : G (a+b) := fun u => by
    rw [← add_assoc]; exact he.trans (h₁ _) (h₂ _)
  have hn {a : Cell L} (h₁ : G a) : G (-a) := fun u => by
    have e := h₁ (u + -a)
    rw [neg_add_cancel_right] at e
    exact he.symm e
  have hm (n : ℕ) {a : Cell L} (h₁ : G a) : G (n • a) := by
    induction n with
    | zero => simp [G, he.refl]
    | succ n ih => rw [succ_nsmul]; exact hp ih h₁
  let a := (s - r).1.val
  let b := (s - r).2.val
  have hab : ((a : ZMod L), (b : ZMod L)) = s - r := by
    exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
  have hc : ((a+b : ℕ) : Bit) = 0 := by
    have hc' := colour_translate hl 0 a b
    rw [zero_add, hab, colour_sub, h, sub_self, colour_zero, zero_add] at hc'
    exact hc'.symm
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (a+b) 2).mp hc
  have hg : G (t • diagStep + a • antiStep + -(t • antiStep)) :=
    hp (hp (hm t hd) (hm a ha)) (hn (hm t ha))
  have hx : (a : ZMod L) + b = 2 * (t : ZMod L) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod L) ht
  have hir : t • (diagStep : Cell L) + a • antiStep + -(t • antiStep) = s-r := by
    rw [← hab]
    ext <;> simp [diagStep, antiStep, ex, ey, nsmul_eq_mul]
    linear_combination -hx
  have e := hg r
  rwa [hir, add_sub_cancel] at e

end Colours

section Transport
variable {L : ℕ} [NeZero L]

def Transport (s t : Cell L) : Prop :=
  ∃ U ∈ unitary (Obs L), (∀ r, Commute U (az r)) ∧
    ∀ r, Cross U (w r) (δ r s + δ r t)

theorem transport_refl (s : Cell L) : Transport s s :=
  ⟨1, (unitary _).one_mem, fun _ => Commute.one_left _, fun _ => by simp⟩

theorem transport_symm {s t : Cell L} (h : Transport s t) : Transport t s := by
  obtain ⟨U, hu, ha, hw⟩ := h
  exact ⟨U, hu, ha, fun r => by rw [add_comm]; exact hw r⟩

theorem transport_trans {s t u : Cell L} (hs : Transport s t) (ht : Transport t u) :
    Transport s u := by
  obtain ⟨U, hu, ha, hw⟩ := hs
  obtain ⟨V, hv, hb, hx⟩ := ht
  refine ⟨U*V, (unitary _).mul_mem hu hv, fun r => (ha r).mul_left (hb r), fun r => ?_⟩
  have he := (hw r).mul_left (hx r)
  rwa [add_assoc, ← add_assoc (δ r t), bit_pair, zero_add] at he

theorem transport_diag (s : Cell L) : Transport s (s+diagStep) := by
  refine ⟨ty (s+diagStep), (ty_reflect _).unit, fun r => (az_ty _ _).symm, fun r => ?_⟩
  have he := ty_w (s+diagStep) r
  rw [δ_shift, δ_symm (s+diagStep) r, δ_symm s r, add_comm (δ r (s+diagStep))] at he
  exact he

theorem transport_anti (s : Cell L) : Transport s (s+antiStep) := by
  refine ⟨tz (s+ex), (tz_reflect _).unit, fun r => (az_tz _ _).symm, fun r => ?_⟩
  have he := tz_w (s+ex) r
  rw [δ_shift, δ_symm s r, δ_symm (s+ex) (r+ey)] at he
  rw [← δ_shift r (s+antiStep) ey, antiStep, ← add_sub_assoc, sub_add_cancel]
  exact he

theorem transport_colour (hl : Even L) {s t : Cell L} (h : colour hl s = colour hl t) :
    Transport s t :=
  diagonal_connected hl ⟨transport_refl, transport_symm, transport_trans⟩
    transport_diag transport_anti h

end Transport

section FaceRelation
variable {L : ℕ} [NeZero L] (hl : Even L)

def faces (hl : Even L) (c : Bit) : List (Cell L) :=
  (Finset.univ.filter (fun r => colour hl r = c)).toList

@[simp] theorem mem_faces {c : Bit} {r : Cell L} : r ∈ faces hl c ↔ colour hl r = c := by
  simp [faces]

theorem faces_nodup (c : Bit) : (faces hl c).Nodup := Finset.nodup_toList _

theorem faces_shift (c : Bit) (p : Cell L) :
    ((faces hl c).map (· + p)).Perm (faces hl (c + colour hl p)) := by
  apply (List.perm_ext_iff_of_nodup ((faces_nodup hl c).map (add_left_injective p))
    (faces_nodup _ _)).mpr
  intro t
  simp only [List.mem_map, mem_faces]
  constructor
  · rintro ⟨r,hr,rfl⟩
    rw [colour_add, hr]
  intro h
  exact ⟨t-p, by rw [colour_sub, h, add_sub_cancel_right], sub_add_cancel _ _⟩

theorem word_faces_shift (c : Bit) (p : Cell L) {f : Cell L → Obs L}
    (h : ∀ i j, Commute (f i) (f j)) :
    word (faces hl c) (fun i => f (i+p)) = word (faces hl (c + colour hl p)) f := by
  rw [← word_map]
  exact word_perm (faces_shift hl c p) (fun _ _ _ _ => h _ _)

theorem commutative_word_sq {α d : Type} [Fintype d] [DecidableEq d] (l : List α)
    {f : α → Op d} (h : Checks f) : word l f * word l f = 1 := by
  rw [← word_mul (f := f) (g := f) (l := l) (fun i _ j _ => h.commute i j)]
  simp only [word, fun i => (h.reflect i).sq, List.prod_map_one]

omit [NeZero L] in
theorem diff_colour {s r : Cell L} (h : colour hl r ≠ colour hl s) : δ r s = 0 := by
  have hn : r ≠ s := fun he => h (congrArg _ he)
  simp [δ, hn]

theorem tz_ty_colour {s r : Cell L} (h : colour hl r ≠ colour hl s) :
    Commute (tz r) (ty s) := by
  have he := tz_ty r s
  rw [diff_colour hl h, cross_zero] at he
  exact he

theorem faces_product (c : Bit) : word (faces hl c) w = 1 := by
  let zz := fun r : Cell L => tz r * tz (r+diagStep)
  let yy := fun r : Cell L => ty (r+ex) * ty (r+ey)
  have hc : ∀ i ∈ faces hl c, ∀ j ∈ faces hl c, Commute (yy i) (zz j) := by
    intro i hi j hj
    rw [mem_faces] at hi hj
    symm
    apply Commute.mul_left <;> apply Commute.mul_right <;>
      apply tz_ty_colour hl <;> simp [colour_add, hi, hj]
  have hz : word (faces hl c) zz = 1 := by
    unfold zz
    rw [word_mul (fun _ _ _ _ => tz_tz _ _), word_faces_shift hl c diagStep tz_tz,
      colour_diag, add_zero]
    exact commutative_word_sq _ ⟨tz_reflect, tz_tz⟩
  have hy : word (faces hl c) yy = 1 := by
    unfold yy
    rw [word_mul (fun _ _ _ _ => ty_ty _ _), word_faces_shift hl c ex ty_ty,
      word_faces_shift hl c ey ty_ty, colour_ex, colour_ey]
    exact commutative_word_sq _ ⟨ty_reflect, ty_ty⟩
  exact (word_mul hc).trans (by rw [hz, hy, one_mul])

theorem faces_physical (c : Bit) :
    word (faces hl c) W = word (Finset.univ : Finset (Cell L)).toList az := by
  let g := fun r : Cell L => az (r+ex) * az (r+diagStep)
  have hc : ∀ i ∈ faces hl c, ∀ j ∈ faces hl c, Commute (g i) (w j) :=
    fun i _ j _ => (az_w _ j).mul_left (az_w _ j)
  have hdis : ∀ i ∈ faces hl (c+1), ∀ j ∈ faces hl c, i ≠ j := by
    intro i hi j hj he
    subst j
    simp [mem_faces] at hi hj
    simp [hj] at hi
  have hp : (faces hl (c+1) ++ faces hl c).Perm Finset.univ.toList := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨faces_nodup _ _, faces_nodup _ _, hdis⟩)
      (Finset.nodup_toList _)).mpr
    intro i
    have he : ∀ a b : Bit, a = b+1 ∨ a = b := by decide
    simpa using he (colour hl i) c
  change word (faces hl c) (fun i => w i * g i) = _
  rw [word_mul hc, faces_product, one_mul]
  unfold g
  rw [word_mul (fun _ _ _ _ => az_az _ _), word_faces_shift hl c ex az_az,
    word_faces_shift hl c diagStep az_az, colour_diag, colour_ex, add_zero, ← word_append]
  exact word_perm hp (fun _ _ _ _ => az_az _ _)

end FaceRelation

end Colour

section Vacuum

/-! ## Vacuum on the physical spin space -/

section Basis
variable {L : ℕ} [NeZero L]

/-- The index uses the two sublattice labels for dimer and face tests. -/
def check (i : Site L) : Obs L := if i.2 then w i.1 else az i.1
def physicalCheck (i : Site L) : Obs L := if i.2 then W i.1 else az i.1

def independent (L : ℕ) [NeZero L] : Finset (Site L) :=
  Finset.univ \ {(0,true), (ex,true)}

def cells (L : ℕ) [NeZero L] : List (Cell L) := Finset.univ.toList
def sites (L : ℕ) [NeZero L] : List (Site L) := Finset.univ.toList

@[simp] theorem mem_cells (r : Cell L) : r ∈ cells L := by simp [cells]
@[simp] theorem mem_sites (i : Site L) : i ∈ sites L := by simp [sites]

def aligned (L : ℕ) [NeZero L] : Obs L := vacuum (cells L) az
def code (L : ℕ) [NeZero L] : Obs L := vacuum (sites L) physicalCheck

theorem dimer_checks (L : ℕ) [NeZero L] : Checks (az (L := L)) :=
  ⟨az_reflect, az_az⟩

theorem effective_checks (L : ℕ) [NeZero L] : Checks (check (L := L)) where
  reflect := by
    rintro ⟨r,a⟩
    cases a
    · exact az_reflect _
    · exact w_reflect _
  commute := by
    rintro ⟨r,a⟩ ⟨s,b⟩
    cases a <;> cases b
    · exact az_az _ _
    · exact az_w _ _
    · exact (az_w _ _).symm
    · exact w_w _ _

theorem physical_checks (L : ℕ) [NeZero L] : Checks (physicalCheck (L := L)) where
  reflect := by
    rintro ⟨r,a⟩
    cases a
    · exact az_reflect _
    · exact W_reflect _
  commute := by
    rintro ⟨r,a⟩ ⟨s,b⟩
    cases a <;> cases b
    · exact az_az _ _
    · exact az_W _ _
    · exact (az_W _ _).symm
    · exact W_W _ _

theorem aligned_herm (L : ℕ) [NeZero L] : (aligned L).IsHermitian :=
  (dimer_checks L).hermitian _

theorem aligned_sq (L : ℕ) [NeZero L] : aligned L * aligned L = aligned L :=
  (dimer_checks L).idempotent _

theorem code_herm (L : ℕ) [NeZero L] : (code L).IsHermitian :=
  (physical_checks L).hermitian _

theorem code_sq (L : ℕ) [NeZero L] : code L * code L = code L :=
  (physical_checks L).idempotent _

theorem az_aligned (r : Cell L) : az r * aligned L = aligned L :=
  (dimer_checks L).fixed (mem_cells _)

theorem az_code (r : Cell L) : az r * code L = code L :=
  (physical_checks L).fixed (mem_sites (r,false))

theorem W_code (r : Cell L) : W r * code L = code L :=
  (physical_checks L).fixed (mem_sites (r,true))

theorem aligned_code (L : ℕ) [NeZero L] : aligned L * code L = code L :=
  vacuum_fixed (fun _ _ => az_code _)

theorem W_eq_w {P : Obs L} (h : ∀ s, az s * P = P) (r : Cell L) :
    W r * P = w r * P := by rw [W, mul_assoc, mul_assoc, h, h]

theorem w_code (r : Cell L) : w r * code L = code L :=
  (W_eq_w az_code _).symm.trans (W_code r)

theorem effective_eq_physical (L : ℕ) [NeZero L] :
    vacuum (sites L) check = code L := by
  apply vacuum_ext (effective_checks _) (physical_checks _)
  · rintro ⟨r,a⟩ _
    cases a
    · exact az_code _
    · exact w_code _
  have hA (s : Cell L) : az s * vacuum (sites L) check = vacuum (sites L) check :=
    (effective_checks L).fixed (mem_sites (s,false))
  rintro ⟨r,a⟩ _
  cases a
  · exact hA r
  exact (W_eq_w hA _).trans ((effective_checks L).fixed (mem_sites (r,true)))

theorem independent_matter (r : Cell L) : (r,false) ∈ (independent L).toList := by
  simp [independent]

theorem independent_flux (r : Cell L) :
    (r,true) ∈ (independent L).toList ↔ r ≠ 0 ∧ r ≠ ex := by
  simp [independent]

omit [NeZero L] in
theorem omitted_unique (hl : Even L) {s r : Cell L}
    (hs : s = 0 ∨ s = ex) (hr : r = 0 ∨ r = ex)
    (hc : colour hl s = colour hl r) : s = r := by
  rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all

theorem independent_full (hl : Even L) : vacuum (independent L).toList check = code L := by
  rw [← effective_eq_physical]
  apply vacuum_ext (effective_checks _) (effective_checks _)
  · exact fun i _ => (effective_checks _).fixed (mem_sites i)
  rintro ⟨r,a⟩ _
  cases a
  · exact (effective_checks L).fixed (independent_matter r)
  by_cases hr : r ≠ 0 ∧ r ≠ ex
  · exact (effective_checks L).fixed ((independent_flux r).mpr hr)
  have hor : r = 0 ∨ r = ex := by tauto
  let l := faces hl (colour hl r)
  have hw : word (l.erase r) w * vacuum (independent L).toList check =
      vacuum (independent L).toList check := by
    apply word_fixed
    intro s hs
    obtain ⟨hn,hc⟩ := (faces_nodup hl (colour hl r)).mem_erase_iff.mp hs
    have ha : s ≠ 0 ∧ s ≠ ex := by
      have hn' : ¬(s = 0 ∨ s = ex) := fun h =>
        hn (omitted_unique hl h hor ((mem_faces hl).mp hc))
      tauto
    exact (effective_checks L).fixed ((independent_flux s).mpr ha)
  have hpr : word l w = w r * word (l.erase r) w :=
    word_perm (List.perm_cons_erase ((mem_faces hl).mpr rfl)) (fun _ _ _ _ => w_w _ _)
  rw [show word l w = 1 from faces_product hl _] at hpr
  change w r * vacuum (independent L).toList check = _
  calc
    _ = (w r * word (l.erase r) w) * vacuum (independent L).toList check := by
      rw [mul_assoc, hw]
    _ = _ := by rw [← hpr, one_mul]

end Basis

section Rank
variable {L : ℕ} [NeZero L]

theorem independent_card (hL : 2 ≤ L) :
    (independent L).card = 2*L^2 - 2 := by
  have hn : ((0,true) : Site L) ≠ (ex,true) := by simp [Ne.symm (ex_ne hL)]
  rw [independent, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hn,
    Finset.card_univ, card_sites]

omit [NeZero L] in
theorem one_omitted (hl : Even L) (r : Cell L) :
    ∃ s : Cell L, (s = 0 ∨ s = ex) ∧ colour hl r = colour hl s := by
  have he : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases he (colour hl r) with h | h
  · exact ⟨0, Or.inl rfl, by rw [h, colour_zero]⟩
  exact ⟨ex, Or.inr rfl, by rw [h, colour_ex]⟩

theorem independent_flip (hl : Even L) (i : Site L) (hi : i ∈ (independent L).toList) :
    ∃ U ∈ unitary (Obs L), Cross U (check i) 1 ∧
      ∀ k ∈ (independent L).toList, k ≠ i → Commute U (check k) := by
  obtain ⟨r, a⟩ := i
  cases a
  · have he := ax_az r r
    rw [δ_self] at he
    refine ⟨ax r, (ax_reflect _).unit, he, ?_⟩
    rintro ⟨s,b⟩ _ hn
    cases b
    · have h := ax_az r s
      have hne : r ≠ s := fun e => hn (by rw [e])
      rw [show δ r s = 0 by simp [δ,hne], cross_zero] at h
      exact h
    exact ax_w _ _
  obtain ⟨p,hp,hc⟩ := one_omitted hl r
  obtain ⟨U,hu,ha,hw⟩ := transport_colour hl hc
  have hn (t : Cell L) (ht : (t,true) ∈ (independent L).toList) : t ≠ p := by
    rw [independent_flux] at ht
    rcases hp with rfl | rfl
    · exact ht.1
    exact ht.2
  have hf := hw r
  rw [δ_self, show δ r p = 0 by simp [δ, hn r hi], add_zero] at hf
  refine ⟨U,hu,hf,?_⟩
  rintro ⟨s,b⟩ hs hne
  cases b
  · exact ha _
  have hns : s ≠ r := fun e => hne (by rw [e])
  have h := hw s
  rw [show δ s r = 0 by simp [δ, hns], show δ s p = 0 by simp [δ, hn s hs],
    add_zero, cross_zero] at h
  exact h

theorem code_trace (hL : 2 ≤ L) (hl : Even L) : (code L).trace = 4 := by
  have he := checks_trace check (Finset.nodup_toList _) (independent_flip hl)
  rw [independent_full hl, Finset.length_toList, independent_card hL, card_space,
    Nat.cast_pow, Nat.cast_ofNat] at he
  apply mul_left_cancel₀ (show (2 : ℂ)^(2*L^2-2) ≠ 0 by positivity)
  rw [he, show (4 : ℂ) = 2^2 by norm_num, ← pow_add,
    Nat.sub_add_cancel (show 2 ≤ 2*L^2 by nlinarith)]

theorem code_rank (hL : 2 ≤ L) (hl : Even L) : (code L).rank = 4 := by
  have he := trace_projector (code_herm L) (code_sq L)
  exact_mod_cast he.symm.trans (code_trace hL hl)

theorem aligned_trace (L : ℕ) [NeZero L] : (aligned L).trace = (2 : ℂ)^(L^2) := by
  have hw (i : Cell L) (_ : i ∈ cells L) :
      ∃ U ∈ unitary (Obs L), Cross U (az i) 1 ∧
        ∀ k ∈ cells L, k ≠ i → Commute U (az k) := by
    refine ⟨ax i, (ax_reflect _).unit, by simpa using ax_az i i, ?_⟩
    intro k _ h
    simpa [δ, h.symm] using ax_az i k
  have he := checks_trace az (l := cells L) (Finset.nodup_toList _) hw
  have hn : (cells L).length = L^2 := by simp [cells, Cell, ZMod.card, sq]
  rw [hn, card_space, Nat.cast_pow, Nat.cast_ofNat] at he
  unfold aligned
  apply mul_left_cancel₀ (show (2 : ℂ)^(L^2) ≠ 0 by positivity)
  rw [he, two_mul, pow_add]

theorem aligned_rank (L : ℕ) [NeZero L] : (aligned L).rank = 2^(L^2) := by
  have he := trace_projector (aligned_herm L) (aligned_sq L)
  exact_mod_cast he.symm.trans (aligned_trace L)

end Rank

end Vacuum

section Defects

/-! ## Operator inequalities for the number of violated commuting tests -/

open scoped MatrixOrder

section Costs
variable {α d : Type} [Fintype d] [DecidableEq d]
  {A B : Op d} {f : α → Op d}

theorem Checks.proj (hf : Checks f) (l : List α) : IsStarProjection (vacuum l f) :=
  ⟨hf.idempotent l, (hf.hermitian l).eq⟩

theorem Reflection.proj (ha : Reflection A) : IsStarProjection (accept A) :=
  ⟨accept_sq ha, (accept_hermitian ha.herm).eq⟩

theorem Reflection.defect (ha : Reflection A) : IsStarProjection (reject A) := ha.neg.proj

theorem Checks.word_reflect (hf : Checks f) (l : List α) : Reflection (word l f) := by
  induction l with
  | nil => exact ⟨isHermitian_one, one_mul _⟩
  | cons i l ih =>
    exact (hf.reflect i).mul ih (word_commute fun j _ => hf.commute i j)

theorem Checks.vacuum_le_accept (hf : Checks f) (l : List α) :
    vacuum l f ≤ accept (word l f) := by
  apply ((hf.proj l).le_iff_mul_eq_right (hf.word_reflect l).proj).mpr
  exact accept_fixed (word_fixed fun i hi => hf.fixed hi)

omit [Fintype d] in
theorem reject_eq (A : Op d) : reject A = 1 - accept A := by
  rw [eq_sub_iff_add_eq, add_comm, accept_add_reject]

omit [Fintype d] in
theorem double_accept (A : Op d) : accept A + accept A = 1 + A := by
  rw [← two_smul ℂ, accept, smul_inv_smul₀ (by norm_num)]

omit [Fintype d] in
theorem double_reject (A : Op d) : reject A + reject A = 1 - A := by
  rw [reject, double_accept, sub_eq_add_neg]

theorem reject_mul (A B : Op d) :
    reject (A*B) = reject B + reject A * B := by
  have h : reject (A*B) + reject (A*B) =
      (reject B + reject A * B) + (reject B + reject A * B) := by
    rw [double_reject, add_add_add_comm, double_reject, ← add_mul, double_reject, sub_mul, one_mul]
    abel
  rw [← two_smul ℂ, ← two_smul ℂ] at h
  have he := congrArg ((2 : ℂ)⁻¹ • ·) h
  simpa only [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] using he

theorem product_union (ha : IsStarProjection A) (hb : IsStarProjection B)
    (hc : Commute A B) : 1 - A*B ≤ (1-A)+(1-B) := by
  have hc' := (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)
  have h := (ha.one_sub.mul hb.one_sub hc').nonneg
  rw [← sub_nonneg]
  convert h using 1
  rw [sub_mul, one_mul, mul_sub, mul_one]
  abel

def count (l : List α) (f : α → Op d) := (l.map (fun i => reject (f i))).sum

theorem Checks.union_bound (hf : Checks f) (l : List α) :
    1 - vacuum l f ≤ count l f := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    change 1 - accept (f i) * vacuum l f ≤ reject (f i) + count l f
    have hc := accept_commute (vacuum_commute (l := l) (f := f)
      (fun j _ => hf.commute i j)).symm
    rw [reject_eq]
    exact (product_union (hf.reflect i).proj (hf.proj l) hc.symm).trans
      (add_le_add le_rfl ih)

theorem Checks.even_bound (hf : Checks f) (l : List α) :
    (1 - vacuum l f) + (1 - vacuum l f) ≤ count l f + reject (word l f) := by
  induction l with
  | nil =>
    have he : reject (1 : Op d) = 0 := by simp [reject, accept]
    simp [count, he]
  | cons i l ih =>
    let A := f i
    let P := vacuum l f
    let T := word l f
    have hp : Commute (reject A) P :=
      (accept_commute (vacuum_commute (l := l) (f := f)
        (fun j _ => hf.commute i j)).symm.neg_right).symm
    have ht : Commute (reject A) (accept T) := by
      have h : Commute A T := word_commute (fun _ _ => hf.commute i _)
      exact accept_commute (accept_commute h.symm.neg_right).symm
    have hn : 0 ≤ reject A * (accept T - P) :=
      (ht.sub_right hp).mul_nonneg (hf.reflect i).defect.nonneg
        (sub_nonneg.mpr (hf.vacuum_le_accept l))
    change 1 - accept A * P + (1 - accept A * P) ≤
      reject A + count l f + reject (A*T)
    rw [reject_mul]
    have he : 1 - accept A * P = 1-P + reject A * P := by
      rw [reject_eq, sub_mul, one_mul]; abel
    rw [he, add_add_add_comm (1-P)]
    refine (add_le_add ih (le_refl (reject A * P + reject A * P))).trans ?_
    have hz := add_nonneg hn hn
    rw [← mul_add, sub_add_sub_comm, double_accept, mul_sub, mul_add, mul_one, mul_add] at hz
    rw [← sub_nonneg]
    change 0 ≤ reject A + count l f + (reject T + reject A * T) -
      (count l f + reject T + (reject A * P + reject A * P))
    convert hz using 1
    abel

omit [Fintype d] in
theorem count_univ [Fintype α] (f : α → Op d) :
    count Finset.univ.toList f = ∑ i, reject (f i) := by
  classical
  unfold count
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

end Costs

section Reference
variable {L : ℕ} [NeZero L]

def Q (L : ℕ) [NeZero L] : Obs L := ∑ r : Cell L, reject (az r)
def F (L : ℕ) [NeZero L] : Obs L := ∑ r : Cell L, reject (W r)
def flat (L : ℕ) [NeZero L] : Obs L := vacuum (cells L) W
def reference (L : ℕ) [NeZero L] (a b : ℝ) : Obs L := a • Q L + b • F L

theorem flux_checks (L : ℕ) [NeZero L] : Checks (W (L := L)) :=
  ⟨W_reflect, W_W⟩

theorem prod_W (hl : Even L) : word (cells L) W = 1 := by
  have hp : (faces hl 0 ++ faces hl 1).Perm (cells L) := by
    have hd : ∀ i ∈ faces hl 0, ∀ j ∈ faces hl 1, i ≠ j := by
      intro i hi j hj he
      subst j
      simp_all
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨faces_nodup _ _, faces_nodup _ _, hd⟩)
      (Finset.nodup_toList _)).mpr
    intro i
    have he : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
    simpa using he (colour hl i)
  rw [word_perm hp.symm (fun _ _ _ _ => W_W _ _), word_append, faces_physical, faces_physical]
  exact commutative_word_sq _ (dimer_checks _)

theorem aligned_flat (L : ℕ) [NeZero L] : Commute (aligned L) (flat L) :=
  (vacuum_commute fun _ _ => (vacuum_commute fun _ _ => az_W _ _).symm).symm

theorem code_factor (L : ℕ) [NeZero L] : code L = aligned L * flat L := by
  have ha : code L * (aligned L * flat L) = aligned L * flat L := by
    apply vacuum_fixed
    rintro ⟨r,a⟩ _
    cases a
    · change az r * _ = _
      rw [← mul_assoc, az_aligned]
    change W r * _ = _
    have hc : Commute (W r) (aligned L) := vacuum_commute fun _ _ => (az_W _ _).symm
    rw [hc.left_comm]
    exact congrArg (aligned L * ·) ((flux_checks L).fixed (mem_cells r))
  have hf : flat L * code L = code L := vacuum_fixed (fun _ _ => W_code _)
  have he : (aligned L * flat L)ᴴ = aligned L * flat L :=
    (((dimer_checks L).proj _).mul ((flux_checks L).proj _) (aligned_flat L)).isSelfAdjoint
  have hh := congrArg conjTranspose ha
  rw [conjTranspose_mul, he, (code_herm _).eq, mul_assoc, hf, aligned_code] at hh
  exact hh

theorem aligned_proj (L : ℕ) [NeZero L] : IsStarProjection (aligned L) :=
  (dimer_checks L).proj _

theorem flat_proj (L : ℕ) [NeZero L] : IsStarProjection (flat L) := (flux_checks L).proj _

theorem code_proj (L : ℕ) [NeZero L] : IsStarProjection (code L) := (physical_checks L).proj _

theorem Q_code (L : ℕ) [NeZero L] : Q L * code L = 0 := by
  rw [Q, Finset.sum_mul]
  exact Finset.sum_eq_zero fun _ _ => reject_fixed (az_code _)

theorem F_code (L : ℕ) [NeZero L] : F L * code L = 0 := by
  rw [F, Finset.sum_mul]
  exact Finset.sum_eq_zero fun _ _ => reject_fixed (W_code _)

theorem Q_lower (L : ℕ) [NeZero L] : 1 - aligned L ≤ Q L := by
  have he := (dimer_checks L).union_bound (cells L)
  rw [cells, count_univ] at he
  exact he

theorem F_lower (hl : Even L) : (2 : ℝ) • (1 - flat L) ≤ F L := by
  have he := (flux_checks L).even_bound (cells L)
  rw [prod_W hl, show reject (1 : Obs L) = 0 by simp [reject, accept], add_zero] at he
  rw [cells, count_univ] at he
  rw [two_smul]
  exact he

theorem Q_nonneg (L : ℕ) [NeZero L] : 0 ≤ Q L :=
  Finset.sum_nonneg fun _ _ => (az_reflect _).defect.nonneg

theorem F_nonneg (L : ℕ) [NeZero L] : 0 ≤ F L :=
  Finset.sum_nonneg fun _ _ => (W_reflect _).defect.nonneg

theorem reference_herm (L : ℕ) [NeZero L] (a b : ℝ) : (reference L a b).IsHermitian :=
  ((Q_nonneg L).posSemidef.isHermitian.smul (by simp [IsSelfAdjoint])).add
    ((F_nonneg L).posSemidef.isHermitian.smul (by simp [IsSelfAdjoint]))

theorem reference_code (L : ℕ) [NeZero L] (a b : ℝ) : reference L a b * code L = 0 := by
  rw [reference, add_mul, Matrix.smul_mul, Matrix.smul_mul, Q_code, F_code, smul_zero,
    smul_zero, add_zero]

theorem reference_lower (hl : Even L) {a b g : ℝ} (hg : 0 ≤ g)
    (ha : g ≤ a) (hb : g ≤ 2*b) : g • (1-code L) ≤ reference L a b := by
  have hp := product_union (aligned_proj L) (flat_proj L) (aligned_flat L)
  rw [← code_factor] at hp
  have he := smul_le_smul_of_nonneg_left hp hg
  rw [smul_add] at he
  apply he.trans
  apply add_le_add
  · exact (smul_le_smul_of_nonneg_left (Q_lower L) hg).trans
      (smul_le_smul_of_nonneg_right ha (Q_nonneg L))
  have hb' : 0 ≤ b := by linarith
  have hf := smul_le_smul_of_nonneg_left (F_lower hl) hb'
  rw [smul_smul, mul_comm b] at hf
  exact (smul_le_smul_of_nonneg_right hb (flat_proj L).one_sub.nonneg).trans hf

end Reference

end Defects

section Minmax

/-! ## Ordered spectral projections, including multiplicities -/

open scoped MatrixOrder

section Cuts
variable {d : Type} [Fintype d] [DecidableEq d] {A : Op d} {B : Frame d}

def cut (B : Frame d) (k : ℕ) : Op d := ∑ i, if i.val < k then pure (B i) else 0

omit [DecidableEq d] in
theorem cut_action (B : Frame d) (k : ℕ) (i : Fin (Fintype.card d)) :
    cut B k *ᵥ (B i).ofLp = if i.val < k then (B i).ofLp else 0 := by
  rw [cut, Matrix.sum_mulVec, Finset.sum_eq_single i]
  · split <;> simp [pure_action_frame]
  · intro j _ hji
    split <;> simp [pure_action_frame, hji]
  · simp

omit [DecidableEq d] in
theorem cut_hermitian (B : Frame d) (k : ℕ) : (cut B k).IsHermitian := by
  unfold IsHermitian cut
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact (pure_hermitian _).eq
  · exact conjTranspose_zero

theorem cut_proj (B : Frame d) (k : ℕ) : IsStarProjection (cut B k) := by
  refine ⟨?_, (cut_hermitian _ _).eq⟩
  apply frame_ext B
  intro i
  rw [← Matrix.mulVec_mulVec, cut_action]
  split <;> simp_all [cut_action]

theorem band_proj (B : Frame d) : IsStarProjection (band B) := cut_proj B 4

theorem cut_rank (B : Frame d) {k : ℕ} (hk : k ≤ Fintype.card d) :
    (cut B k).rank = k := by
  let e : {i : Fin (Fintype.card d) // i.val < k} ≃ Fin k :=
    ⟨fun i => ⟨i.1.val,i.2⟩, fun i => ⟨⟨i.val,lt_of_lt_of_le i.isLt hk⟩,i.isLt⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc : (Finset.univ.filter (fun i : Fin (Fintype.card d) => i.val < k)).card = k := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have he : (cut B k).trace = (k : ℂ) := by
    rw [cut, Matrix.trace_sum]
    simp only [apply_ite Matrix.trace, pure_trace, B.orthonormal.1, Complex.ofReal_one,
      one_pow, trace_zero, Finset.sum_boole, hc]
  exact Nat.cast_injective (R := ℂ)
    ((trace_projector (cut_hermitian B k) (cut_proj B k).isIdempotentElem).symm.trans he)

theorem diagonal_expansion {α : Type} [Fintype α]
    (V : OrthonormalBasis α ℂ (EuclideanSpace ℂ d)) (e : α → ℝ)
    (he : ∀ i, A *ᵥ (V i).ofLp = e i • (V i).ofLp) :
    A = ∑ i, e i • pure (V i) := by
  classical
  apply frame_ext V
  intro i
  simp [he, sum_mulVec, Matrix.smul_mulVec, pure_action_frame, smul_ite]

theorem diagonal_nonneg (B : Frame d)
    (h : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ A *ᵥ (B i).ofLp = t • (B i).ofLp) : 0 ≤ A := by
  choose e he ha using h
  rw [diagonal_expansion B e ha]
  exact Finset.sum_nonneg fun i _ => smul_nonneg (he i) (posSemidef_vecMulVec_self_star _).nonneg

theorem Diagonalizes.real_action (h : Diagonalizes A B) (i : Fin (Fintype.card d)) :
    A *ᵥ (B i).ofLp = E A (i.val+1) • (B i).ofLp := by
  rw [h i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem Diagonalizes.upper (h : Diagonalizes A B) (hA : A.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card d) :
    cut B k * A * cut B k ≤ E A k • cut B k := by
  rw [← sub_nonneg]
  apply diagonal_nonneg B
  intro i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, cut_action]
  split
  next hi =>
    refine ⟨E A k - E A (i.val+1), sub_nonneg.mpr
      (E_mono hA (Nat.succ_pos _) hi hk), ?_⟩
    rw [h.real_action, Matrix.mulVec_smul, cut_action, ite_eq_left hi, sub_smul]
  next => exact ⟨0, le_rfl, by simp⟩

theorem Diagonalizes.lower (h : Diagonalizes A B) (hA : A.IsHermitian) (k : ℕ) :
    E A (k+1) • (1-cut B k) ≤ (1-cut B k) * A * (1-cut B k) := by
  rw [← sub_nonneg]
  apply diagonal_nonneg B
  intro i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    Matrix.sub_mulVec (1 : Op d) (cut B k) (B i).ofLp, one_mulVec, cut_action]
  split
  next => exact ⟨0, le_rfl, by simp⟩
  next hi =>
    refine ⟨E A (i.val+1) - E A (k+1), sub_nonneg.mpr
      (E_mono hA (Nat.succ_pos _) (by omega) i.isLt), ?_⟩
    rw [sub_zero, h.real_action, Matrix.mulVec_smul, Matrix.sub_mulVec, one_mulVec,
      cut_action, ite_eq_right hi, sub_zero, sub_smul]

end Cuts

section Comparison
variable {d : Type} [Fintype d] [DecidableEq d] {A B P R : Op d}

omit [DecidableEq d] in
theorem more_columns (h : B.rank < A.rank) : ∃ x : d → ℂ, A *ᵥ x ≠ 0 ∧ B *ᵥ x = 0 := by
  by_contra! he
  have hker : B.mulVecLin.ker ≤ A.mulVecLin.ker := by
    intro v hv
    by_contra hk
    exact he v hk hv
  have h₁ := A.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := B.mulVecLin.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hker
  unfold Matrix.rank at h
  omega

theorem meet_kernel (hp : IsStarProjection P) (h : R.rank < P.rank) :
    ∃ x : d → ℂ, x ≠ 0 ∧ P *ᵥ x = x ∧ (1-R) *ᵥ x = x := by
  obtain ⟨x,hx,he⟩ := more_columns ((Matrix.rank_mul_le_left R P).trans_lt h)
  exact ⟨_, hx, by rw [mulVec_mulVec, hp.isIdempotentElem.eq],
    by rw [Matrix.sub_mulVec, one_mulVec, mulVec_mulVec, he, sub_zero]⟩

omit [DecidableEq d] in
theorem compress_mono (h : A ≤ B) (hp : P.IsHermitian) :
    P * A * P ≤ P * B * P := by
  have he := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same P
  rw [hp.eq, mul_sub, sub_mul] at he
  exact Matrix.le_iff.mpr he

theorem compress_scalar (h : IsStarProjection P) (r : ℝ) :
    P * (r • (1 : Op d)) * P = r • P := by
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, h.isIdempotentElem.eq]

omit [DecidableEq d] in
theorem eval_mono (h : A ≤ B) (x : d → ℂ) :
    (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re := by
  have he := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at he
  exact (Complex.le_def.mp he).1

omit [DecidableEq d] in
theorem eval_compress (hp : P.IsHermitian) {x : d → ℂ} (hx : P *ᵥ x = x) (A : Op d) :
    star x ⬝ᵥ (P * A * P) *ᵥ x = star x ⬝ᵥ A *ᵥ x := by
  rw [← mulVec_mulVec, hx, ← mulVec_mulVec, dotProduct_mulVec]
  have e := star_mulVec P x
  rw [hp.eq, hx] at e
  rw [← e]

omit [DecidableEq d] in
theorem eval_scalar {x : d → ℂ} (hx : P *ᵥ x = x) (r : ℝ) :
    (star x ⬝ᵥ (r • P) *ᵥ x).re = r * (star x ⬝ᵥ x).re := by
  rw [Matrix.smul_mulVec, hx, dotProduct_smul, Complex.smul_re, smul_eq_mul]

omit [DecidableEq d] in
theorem mass_pos {x : d → ℂ} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re :=
  (Complex.lt_def.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)).1

theorem compare_cuts {a b : ℝ} (hp : IsStarProjection P) (hr : IsStarProjection R)
    (h : R.rank < P.rank) (h₁ : P * A * P ≤ b • P)
    (h₂ : a • (1-R) ≤ (1-R) * A * (1-R)) : a ≤ b := by
  obtain ⟨x,hx,he,hf⟩ := meet_kernel hp h
  have hu := eval_mono h₁ x
  have hd := eval_mono h₂ x
  rw [eval_compress (isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint) he,
    eval_scalar he] at hu
  rw [eval_compress (isHermitian_iff_isSelfAdjoint.mpr hr.one_sub.isSelfAdjoint) hf,
    eval_scalar hf] at hd
  exact le_of_mul_le_mul_right (hd.trans hu) (mass_pos hx)

theorem upper_by_subspace {b : ℝ} {k : ℕ} (hA : A.IsHermitian) (hp : IsStarProjection P)
    (hr : k < P.rank) (hu : P * A * P ≤ b • P) :
    E A (k+1) ≤ b := by
  obtain ⟨V,hV⟩ := eigenbasis_exists hA
  have hk : k ≤ Fintype.card d := hr.le.trans (rank_le_card_width _)
  exact compare_cuts hp (cut_proj V k) (by rw [cut_rank _ hk]; exact hr) hu (hV.lower hA k)

theorem lower_by_subspace {a : ℝ} {k : ℕ} (hA : A.IsHermitian) (hp : IsStarProjection P)
    (hr : P.rank < k) (hk : k ≤ Fintype.card d)
    (hd : a • (1-P) ≤ (1-P) * A * (1-P)) :
    a ≤ E A k := by
  obtain ⟨V,hV⟩ := eigenbasis_exists hA
  exact compare_cuts (cut_proj V k) hp (by rw [cut_rank _ hk]; exact hr) (hV.upper hA hk) hd

theorem spectral_monotone {k : ℕ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hk : k+1 ≤ Fintype.card d) (h : A ≤ B) : E A (k+1) ≤ E B (k+1) := by
  obtain ⟨V,hV⟩ := eigenbasis_exists hB
  exact upper_by_subspace hA (cut_proj V (k+1)) (by rw [cut_rank _ hk]; omega)
    ((compress_mono h (cut_hermitian _ _)).trans (hV.upper hB hk))

theorem order_of_norm (h : A.IsHermitian) {r : ℝ} (he : ‖A‖ ≤ r) : A ≤ r • (1 : Op d) := by
  have hh := IsSelfAdjoint.le_algebraMap_norm_self A (isHermitian_iff_isSelfAdjoint.mp h)
  rw [Algebra.algebraMap_eq_smul_one] at hh
  exact hh.trans (smul_le_smul_of_nonneg_right he zero_le_one)

theorem spectral_weyl_le {k : ℕ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hk : k+1 ≤ Fintype.card d) {r : ℝ} (h : ‖A-B‖ ≤ r) :
    E A (k+1) ≤ E B (k+1) + r := by
  obtain ⟨V,hV⟩ := eigenbasis_exists hB
  apply upper_by_subspace hA (cut_proj V (k+1)) (by rw [cut_rank _ hk]; omega)
  have he := compress_mono (order_of_norm (hA.sub hB) h) (cut_hermitian V (k+1))
  rw [mul_sub, sub_mul, compress_scalar (cut_proj _ _), sub_le_iff_le_add] at he
  rw [add_smul, add_comm (E B (k+1) • cut V (k+1))]
  exact he.trans (add_le_add le_rfl (hV.upper hB hk))

theorem spectral_weyl {k : ℕ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hk : k+1 ≤ Fintype.card d) :
    |E A (k+1) - E B (k+1)| ≤ ‖A-B‖ := by
  have hu := spectral_weyl_le hA hB hk le_rfl
  have hd := spectral_weyl_le hB hA hk le_rfl
  rw [norm_sub_rev] at hd
  rw [abs_le]; constructor <;> linarith

end Comparison

end Minmax

section Isolated

/-! ## An isolated four-dimensional eigenspace and its perturbation -/

open scoped MatrixOrder

section Isolated
variable {d : Type} [Fintype d] [DecidableEq d] {A H₀ P B : Op d} {e g r : ℝ}

structure Isolated (H₀ P : Op d) (e g : ℝ) : Prop where
  herm : H₀.IsHermitian
  proj : IsStarProjection P
  rank : P.rank = 4
  positive : 0 < g
  ground : H₀ * P = e • P
  bound : e • (1 : Op d) + g • (1-P) ≤ H₀

theorem Isolated.first (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d) :
    e ≤ E H₀ 1 := by
  have hp : IsStarProjection (0 : Op d) := ⟨zero_mul _, star_zero _⟩
  apply lower_by_subspace h.herm hp (by rw [rank_zero]; omega) (by omega)
  rw [sub_zero, one_mul, mul_one]
  exact (le_add_of_nonneg_right (smul_nonneg h.positive.le h.proj.one_sub.nonneg)).trans h.bound

theorem Isolated.fourth (h : Isolated H₀ P e g) : E H₀ 4 ≤ e := by
  apply upper_by_subspace (k := 3) h.herm h.proj (by rw [h.rank]; decide)
  rw [mul_assoc, h.ground, Matrix.mul_smul, h.proj.isIdempotentElem.eq]

theorem Isolated.fifth (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d) :
    e+g ≤ E H₀ 5 := by
  apply lower_by_subspace h.herm h.proj (by rw [h.rank]; decide) hd
  have he := compress_mono h.bound (isHermitian_iff_isSelfAdjoint.mpr h.proj.one_sub.isSelfAdjoint)
  rw [mul_add, add_mul, compress_scalar h.proj.one_sub, Matrix.mul_smul, Matrix.smul_mul,
    h.proj.one_sub.isIdempotentElem.eq, h.proj.one_sub.isIdempotentElem.eq, ← add_smul] at he
  exact he

theorem Isolated.levels (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d) :
    E H₀ 1 = e ∧ E H₀ 4 = e ∧ e+g ≤ E H₀ 5 := by
  have h14 := E_mono h.herm (k := 1) (l := 4) le_rfl (by decide) (by omega)
  exact ⟨(h14.trans h.fourth).antisymm (h.first hd),
    h.fourth.antisymm ((h.first hd).trans h14), h.fifth hd⟩

theorem Isolated.perturbed (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d)
    (hA : A.IsHermitian) (herr : ‖A-H₀‖ ≤ r) :
    e-r ≤ E A 1 ∧ E A 4 ≤ e+r ∧ e+g-r ≤ E A 5 := by
  have h₁ := spectral_weyl_le (k := 0) h.herm hA (by omega)
    ((norm_sub_rev _ _).le.trans herr)
  have h₄ := spectral_weyl_le (k := 3) hA h.herm (by omega) herr
  have h₅ := spectral_weyl_le (k := 4) h.herm hA hd ((norm_sub_rev _ _).le.trans herr)
  norm_num at h₁ h₄ h₅
  exact ⟨sub_le_iff_le_add.mpr ((h.first hd).trans h₁),
    h₄.trans (add_le_add h.fourth le_rfl), sub_le_iff_le_add.mpr ((h.fifth hd).trans h₅)⟩

theorem Isolated.gaps (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d)
    (hA : A.IsHermitian) (herr : ‖A-H₀‖ ≤ r) :
    E A 4 - E A 1 ≤ 2*r ∧ g-2*r ≤ E A 5 - E A 4 := by
  obtain ⟨h₁,h₄,h₅⟩ := h.perturbed hd hA herr
  constructor <;> linarith

theorem Isolated.compression (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d)
    (hA : A.IsHermitian) (herr : ‖A-H₀‖ ≤ r) {V : Frame d} (hV : Diagonalizes A V) :
    g • (band V * (1-P) * band V) ≤ (2*r) • band V := by
  have h₁ : band V * A * band V ≤ (e+r) • band V :=
    (hV.upper hA (k := 4) (by omega)).trans
      (smul_le_smul_of_nonneg_right (h.perturbed hd hA herr).2.1 (band_proj V).nonneg)
  have h₂ := compress_mono (order_of_norm (h.herm.sub hA) ((norm_sub_rev _ _).le.trans herr))
    (band_hermitian V)
  rw [mul_sub, sub_mul, compress_scalar (band_proj V), sub_le_iff_le_add] at h₂
  have h₃ := compress_mono h.bound (band_hermitian V)
  rw [mul_add, add_mul, compress_scalar (band_proj V), Matrix.mul_smul, Matrix.smul_mul] at h₃
  have ht := h₃.trans (h₂.trans (add_le_add le_rfl h₁))
  rw [← add_smul, show r + (e+r) = e + 2*r by ring, add_smul] at ht
  exact le_of_add_le_add_left ht

theorem defect_norm (hp : IsStarProjection P) (hb : IsStarProjection B) :
    ‖B * (1-P) * B‖ = ‖(1-P) * B‖^2 := by
  rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hb.isSelfAdjoint.star_eq,
    hp.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc B (1-P) (1-P),
    hp.one_sub.isIdempotentElem.eq]

theorem Isolated.leakage_sq (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d)
    (hA : A.IsHermitian) (herr : ‖A-H₀‖ ≤ r) {V : Frame d} (hV : Diagonalizes A V) :
    g * ‖(1-P) * band V‖^2 ≤ 2*r := by
  have hr := (norm_nonneg _).trans herr
  have hh := compress_mono h.proj.one_sub.nonneg (band_hermitian V)
  rw [mul_zero, zero_mul] at hh
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg (h.compression hd hA herr hV)
    (smul_nonneg h.positive.le hh)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos h.positive,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*r),
    defect_norm h.proj (band_proj V)] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) (IsStarProjection.norm_le _ (band_proj V)))

end Isolated

section BandEquality
variable {d : Type} [Fintype d] [DecidableEq d] {A H₀ P B : Op d} {e g r : ℝ}

theorem Isolated.leakage (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d)
    (hA : A.IsHermitian) (herr : ‖A-H₀‖ ≤ r) {V : Frame d} (hV : Diagonalizes A V) :
    ‖(1-P) * band V‖ ≤ Real.sqrt (2*r/g) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ h.positive, mul_comm]
  exact h.leakage_sq hd hA herr hV

theorem Isolated.identify (h : Isolated H₀ P e g) (hd : 5 ≤ Fintype.card d)
    {V : Frame d} (hV : Diagonalizes H₀ V) : band V = P := by
  have hn := h.leakage hd h.herm (r := 0) (by simp) hV
  have he : P * band V = band V := by
    simp only [mul_zero, zero_div, Real.sqrt_zero, norm_le_zero_iff, sub_mul,
      one_mul, sub_eq_zero] at hn
    exact hn.symm
  have hpos := ((band_proj V).sub_of_mul_eq_right h.proj he).nonneg.posSemidef
  apply Eq.symm
  rw [← sub_eq_zero, ← hpos.trace_eq_zero_iff]
  have hp := trace_projector (isHermitian_iff_isSelfAdjoint.mpr h.proj.isSelfAdjoint)
    h.proj.isIdempotentElem
  rw [trace_sub, hp, trace_projector (band_hermitian V) (band_sq V), h.rank,
    band_rank V hd, sub_self]

end BandEquality

end Isolated

section Reference

section ReferenceSpectrum
open scoped MatrixOrder
variable {L : ℕ} [NeZero L]

theorem reference_isolated (hL : 2 ≤ L) (hl : Even L) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Isolated (reference L a b) (code L) 0 (min a (2*b)) where
  herm := reference_herm _ _ _
  proj := code_proj _
  rank := code_rank hL hl
  positive := by positivity
  ground := by rw [reference_code, zero_smul]
  bound := by
    rw [zero_smul, zero_add]
    exact reference_lower hl (by positivity) (min_le_left _ _) (min_le_right _ _)

theorem reference_energies (hL : 2 ≤ L) (hl : Even L) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    E (reference L a b) 1 = 0 ∧ E (reference L a b) 4 = 0 ∧
    min a (2*b) ≤ E (reference L a b) 5 := by
  simpa using (reference_isolated hL hl ha hb).levels (five_le_dim _ hL)

end ReferenceSpectrum

section MinimalPair
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B P U : Op d}

theorem unitary_projector (hu : U ∈ unitary (Op d)) (hp : IsStarProjection P) :
    IsStarProjection (U * P * star U) := by
  constructor
  · unfold IsIdempotentElem
    rw [← mul_assoc, ← mul_assoc, mul_assoc (U * P) (star U), hu.1, mul_one,
      mul_assoc U P P, hp.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_mul, star_star, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]

theorem unitary_trace (hu : U ∈ unitary (Op d)) (P : Op d) :
    (U * P * star U).trace = P.trace := by rw [trace_mul_cycle, hu.1, one_mul]

theorem proj_trace (hp : IsStarProjection P) : P.trace = P.rank :=
  trace_projector (isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint) hp.isIdempotentElem

theorem unitary_rank (hu : U ∈ unitary (Op d)) (hp : IsStarProjection P) :
    (U * P * star U).rank = P.rank := by
  apply Nat.cast_injective (R := ℂ)
  rw [← proj_trace (unitary_projector hu hp), ← proj_trace hp, unitary_trace hu]

theorem test_after (h : A * P = P) {s : Bit} (hB : Cross A B s) :
    reject A * (B * P) = if s = 0 then 0 else B * P := by
  by_cases hs : s = 0
  · subst s
    rw [ite_eq_left rfl]
    exact reject_fixed (by rw [← mul_assoc, (cross_zero.mp hB).eq, mul_assoc, h])
  have h₁ : s = 1 := (show ∀ t : Bit, t ≠ 0 → t = 1 by decide) s hs
  subst s
  rw [ite_eq_right hs]
  apply accept_fixed
  rw [neg_mul, ← mul_assoc, cross_one.mp hB, neg_mul, mul_assoc, h, neg_neg]

theorem fifth_upper (hA : A.IsHermitian) (hp : IsStarProjection P)
    (hr : P.rank = 4) (hz : A * P = 0) {b : ℝ} (hb : 0 ≤ b)
    (hU : U ∈ unitary (Op d)) (hzero : P * U * P = 0)
    (ht : A * (U*P) = b • (U*P)) : E A 5 ≤ b := by
  let R := U * P * star U
  have hR : IsStarProjection R := unitary_projector hU hp
  have hpr : P * R = 0 := by
    unfold R
    rw [← mul_assoc, ← mul_assoc, hzero, zero_mul]
  have hnew := hp.add hR hpr
  have hrank : (P+R).rank = 8 := by
    apply Nat.cast_injective (R := ℂ)
    rw [← proj_trace hnew, trace_add, unitary_trace hU, proj_trace hp, hr]
    norm_num
  apply upper_by_subspace (k := 4) hA hnew (by rw [hrank]; decide)
  have hR' : A * R = b • R := by
    unfold R
    rw [← mul_assoc, ht, Matrix.smul_mul]
  rw [mul_assoc, mul_add A, hz, hR', zero_add, Matrix.mul_smul, add_mul, hpr, zero_add,
    hR.isIdempotentElem.eq, smul_add]
  exact le_add_of_nonneg_left (smul_nonneg hb hp.nonneg)

end MinimalPair

section Excitation
variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem ex_ne_ey (hL : 2 ≤ L) : (ex : Cell L) ≠ ey := by
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.mpr (by omega)
  simp [ex,ey]

omit [NeZero L] in
theorem δ_sub (s t r : Cell L) : δ r (s+t) = δ s (r-t) := by
  rw [δ_symm]
  simp only [δ, eq_sub_iff_add_eq]

theorem tz_two (hL : 2 ≤ L) (r : Cell L) : F L * (tz r * code L) =
    (2 : ℝ) • (tz r * code L) := by
  have he (s : Cell L) : reject (W s) * (tz r * code L) =
      (if s = r-ex then tz r * code L else 0) + (if s = r-ey then tz r * code L else 0) := by
    rw [test_after (W_code s) (tz_W r s).symm, δ_sub, δ_sub s ey]
    have hn : r-ex ≠ r-ey := sub_right_injective.ne (ex_ne_ey hL)
    by_cases hx : s = r-ex
    · subst s
      simp [δ, hn]
    by_cases hy : s = r-ey
    · subst s
      simp [δ, (ex_ne_ey hL).symm]
    simp [δ,hx,hy]
  rw [F, Finset.sum_mul, two_smul]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

theorem tz_no_dimer (r : Cell L) : Q L * (tz r * code L) = 0 := by
  rw [Q, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ =>
    reject_fixed (by rw [(az_tz _ _).left_comm, az_code])

theorem tz_killed (hL : 2 ≤ L) (r : Cell L) : code L * tz r * code L = 0 := by
  have he := (tz_W r (r-ex)).symm
  rw [δ_sub, δ_sub (r-ex) ey, δ_self, show δ (r-ex) (r-ey) = 0 by
    simp [δ, ex_ne_ey hL], add_zero] at he
  exact (physical_checks L).killed (mem_sites (r-ex,true)) he

theorem pair_level (hL : 2 ≤ L) (hl : Even L) {a b : ℝ} (hb : 0 < b) (ha : 2*b ≤ a) :
    E (reference L a b) 5 = 2*b := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have he := (reference_energies hL hl hp hb).2.2
  rw [min_eq_right ha] at he
  refine le_antisymm ?_ he
  apply fifth_upper (reference_herm _ _ _) (code_proj _) (code_rank hL hl)
    (reference_code _ _ _) (by positivity) (tz_reflect 0).unit (tz_killed hL 0)
  rw [reference, add_mul, Matrix.smul_mul, Matrix.smul_mul, tz_no_dimer, tz_two hL,
    smul_zero, zero_add, smul_smul, mul_comm b]

end Excitation

end Reference

section Logical

/-! ## Two pairs of logical operators detect the whole rank-four space -/

section Logical
variable {d : Type} [Fintype d] [DecidableEq d] {P O X Z : Op d}

omit [DecidableEq d] in
theorem rank_one_scalar (hp : P.rank = 1) (O : Op d) : ∃ c : ℂ, P * O * P = c • P := by
  obtain ⟨v,_,hv⟩ := finrank_eq_one_iff'.mp hp
  have he (x : d → ℂ) : ∃ a : ℂ, a • (v : d → ℂ) = P *ᵥ x := by
    obtain ⟨a,ha⟩ := hv ⟨P *ᵥ x,x,rfl⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨c,hc⟩ := he (O *ᵥ v.val)
  refine ⟨c, Matrix.mulVec_injective ?_⟩
  funext x
  obtain ⟨a,ha⟩ := he x
  rw [← mulVec_mulVec, smul_mulVec, ← ha, mulVec_smul, ← mulVec_mulVec, ← hc, smul_comm]

/-- A logical Z with an anticommuting partner X. All operators are on
the same Hilbert space as the microscopic spins. -/
structure Logical (P Z X : Op d) : Prop where
  zr : Reflection Z
  xr : Reflection X
  zp : Commute Z P
  xp : Commute X P
  xz : Cross X Z 1

theorem Logical.split_proj (h : Logical P Z X) (hp : IsStarProjection P) :
    IsStarProjection (accept Z * P) :=
  h.zr.proj.mul hp (accept_commute h.zp.symm).symm

theorem Logical.trace (h : Logical P Z X) :
    2 * (accept Z * P).trace = P.trace := trace_half h.xr.unit h.xz h.xp

theorem Logical.partner (h : Logical P Z X) :
    X * (accept Z * P) = (reject Z * P) * X := by
  rw [← mul_assoc, cross_accept 1 h.xz, sign₂_one, neg_one_smul, mul_assoc, h.xp.eq,
    ← mul_assoc]
  rfl

theorem accept_reject (h : Reflection Z) : accept Z * reject Z = 0 := by
  rw [reject_eq, mul_sub, mul_one, accept_sq h, sub_self]

theorem split_left (h : Reflection Z) (hz : Commute O Z) :
    accept Z * O * reject Z = 0 := by
  rw [(accept_commute hz).symm.eq, mul_assoc, accept_reject h, mul_zero]

theorem Logical.lift_scalar (h : Logical P Z X) (hz : Commute O Z) (hx : Commute O X)
    {c : ℂ} (he : (accept Z * P) * O * (accept Z * P) = c • (accept Z * P)) :
    P * O * P = c • P := by
  let S := accept Z * P
  let T := reject Z * P
  have ht : T * O * T = c • T := by
    have h₁ : X * S = T * X := h.partner
    calc
      _ = (T * O * T) * X * X := by rw [mul_assoc _ X X, h.xr.sq, mul_one]
      _ = X * (S * O * S) * X := by
        have hc : SemiconjBy X S T := h₁
        exact congrArg (· * X) ((hc.mul_right hx.symm).mul_right hc).symm
      _ = _ := by
        change S * O * S = c • S at he
        rw [he, Matrix.mul_smul, Matrix.smul_mul, h₁, mul_assoc, h.xr.sq, mul_one]
  have hst : S * O * T = 0 := by
    have hk : Commute (P*O) Z := h.zp.symm.mul_left hz
    change accept Z * P * O * (reject Z * P) = 0
    rw [← mul_assoc, mul_assoc (accept Z) P, split_left h.zr hk, zero_mul]
  have hts : T * O * S = 0 := by
    have hk : Commute (P*O) (-Z) := (h.zp.symm.mul_left hz).neg_right
    change accept (-Z) * P * O * (accept Z * P) = 0
    have hh := split_left h.zr.neg hk
    rw [reject, neg_neg] at hh
    rw [← mul_assoc, mul_assoc (accept (-Z)) P, hh, zero_mul]
  have ht' : S + T = P := by
    rw [show S + T = (accept Z + reject Z) * P from (add_mul _ _ _).symm,
      accept_add_reject, one_mul]
  change S * O * S = c • S at he
  rw [← ht']
  rw [add_mul, add_mul, mul_add, mul_add, hst, hts, he, ht, zero_add, add_zero, smul_add]

theorem two_pairs_scalar {Z' X' : Op d} (hp : IsStarProjection P) (hr : P.rank = 4)
    (h₁ : Logical P Z X) (h₂ : Logical P Z' X') (hz : Commute Z' Z) (hx : Commute X' Z)
    (hz₁ : Commute O Z) (hx₁ : Commute O X) (hz₂ : Commute O Z') (hx₂ : Commute O X') :
    ∃ c : ℂ, P * O * P = c • P := by
  have h₂' : Logical (accept Z * P) Z' X' :=
    ⟨h₂.zr, h₂.xr, (accept_commute hz).mul_right h₂.zp,
      (accept_commute hx).mul_right h₂.xp, h₂.xz⟩
  have hp' := h₂'.split_proj (h₁.split_proj hp)
  have hn : (accept Z' * (accept Z * P)).rank = 1 := by
    have he := congrArg ((2 : ℂ) * ·) h₂'.trace
    rw [h₁.trace, proj_trace hp, hr, proj_trace hp'] at he
    have ht : (↑(accept Z' * (accept Z * P)).rank : ℂ) = 1 := by linear_combination he / 4
    exact_mod_cast ht
  obtain ⟨c,he⟩ := rank_one_scalar hn O
  exact ⟨c, h₁.lift_scalar hz₁ hx₁ (h₂'.lift_scalar hz₂ hx₂ he)⟩

end Logical

/-! ## Logical strings that avoid an arbitrary local observable -/

section Lines
variable {L : ℕ} [NeZero L] (hl : Even L)
def letter (hl : Even L) (p : Bit) (r : Cell L) : Obs L :=
  if colour hl r = p then tz r else ty r

theorem letter_reflect (p : Bit) (r : Cell L) : Reflection (letter hl p r) := by
  unfold letter
  split
  · exact tz_reflect _
  exact ty_reflect _

theorem letter_az (p : Bit) (r s : Cell L) : Commute (letter hl p r) (az s) := by
  unfold letter
  split
  · exact (az_tz _ _).symm
  exact (az_ty _ _).symm

theorem letter_sign (p q : Bit) (r s : Cell L) :
    Cross (letter hl p r) (letter hl q s) (if p = q then 0 else δ r s) := by
  by_cases hr : r = s
  · subst s
    have hb : ∀ a b c : Bit, a ≠ b → a ≠ c → b = c := by decide
    unfold letter
    split
    next he =>
      split
      next he' => rw [← he, ← he', ite_eq_left rfl, cross_zero]
      next he' =>
        rw [← he, ite_eq_right he']
        exact tz_ty _ _
    next he =>
      split
      next he' =>
        rw [← he', ite_eq_right (Ne.symm he)]
        exact ty_tz _ _
      next he' =>
        rw [ite_eq_left (hb _ _ _ he he'), cross_zero]
  have hz : δ r s = 0 := by simp [δ,hr]
  rw [hz, ite_self, cross_zero]
  unfold letter
  split <;> split
  · exact tz_tz _ _
  · exact cross_zero.mp (hz ▸ tz_ty r s)
  · exact cross_zero.mp (hz ▸ ty_tz r s)
  exact ty_ty _ _

theorem letter_checks (p : Bit) : Checks (letter hl p) :=
  ⟨letter_reflect hl p, fun i k => by simpa using letter_sign hl p p i k⟩

theorem w_letter (s : Cell L) :
    w s = (letter hl (colour hl s) s * letter hl (colour hl s) (s+diagStep)) *
      (letter hl (colour hl s) (s+ex) * letter hl (colour hl s) (s+ey)) := by
  simp [w, letter, colour_add]

def line (hl : Even L) (p : Bit) (m : Cell L → Bit) : Obs L :=
  word (cells L) (fun r => if m r = 0 then 1 else letter hl p r)

theorem line_reflect (p : Bit) (m : Cell L → Bit) : Reflection (line hl p m) := by
  apply Checks.word_reflect
  constructor
  · intro r
    split
    · exact ⟨isHermitian_one, one_mul _⟩
    exact letter_reflect _ _ _
  intro i j
  split <;> split <;> try exact Commute.one_left _
  · exact Commute.one_right _
  exact (letter_checks hl p).commute i j

theorem line_commute {O : Obs L} {p : Bit} {m : Cell L → Bit}
    (h : ∀ r, m r ≠ 0 → Commute O (letter hl p r)) : Commute O (line hl p m) := by
  apply word_commute
  intro r _
  split
  · exact Commute.one_right _
  next hn => exact h _ hn

theorem cross_mask {O : Obs L} (q : Bit) (m u : Cell L → Bit)
    (h : ∀ r, Cross O (letter hl q r) (u r)) :
    Cross O (line hl q m) (∑ r, m r * u r) := by
  have he : ∑ r, m r * u r = ((cells L).map (fun i => m i * u i)).sum := by
    rw [cells, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [he]
  apply cross_word
  intro i _
  have hm : ∀ v : Bit, v = 0 ∨ v = 1 := by decide
  rcases hm (m i) with e | e
  · simp [e]
  simp only [e, one_mul, ite_eq_right (one_ne_zero : (1 : Bit) ≠ 0)]
  exact h i

theorem line_letter (p q : Bit) (m : Cell L → Bit) (s : Cell L) :
    Cross (line hl p m) (letter hl q s) (if p = q then 0 else m s) := by
  have hh := (cross_mask hl p m _ (letter_sign hl q p s)).symm
  by_cases hp : p = q
  · subst q
    simpa using hh
  simpa [hp,Ne.symm hp,δ] using hh

theorem line_cross (p q : Bit) (m n : Cell L → Bit) :
    Cross (line hl p m) (line hl q n) (if p = q then 0 else ∑ r, n r * m r) := by
  have hh := cross_mask hl q n _ (line_letter hl p q m)
  by_cases hp : p = q <;> simpa [hp] using hh

def ClosedMask (m : Cell L → Bit) : Prop :=
  ∀ r, m r + m (r+diagStep) + (m (r+ex) + m (r+ey)) = 0

theorem line_code (p : Bit) {m : Cell L → Bit} (hm : ClosedMask m) :
    Commute (line hl p m) (code L) := by
  rw [← effective_eq_physical]
  apply vacuum_commute
  rintro ⟨s,a⟩ _
  cases a
  · exact (line_commute hl (fun _ _ => (letter_az _ _ _ _).symm)).symm
  change Commute _ (w s)
  rw [w_letter hl s]
  have he := line_letter hl p (colour hl s) m
  have hh := ((he s).mul_right (he (s+diagStep))).mul_right
    ((he (s+ex)).mul_right (he (s+ey)))
  by_cases hp : p = colour hl s <;> simpa [hp,hm s] using hh

end Lines

section Masks
variable {L : ℕ} [NeZero L] (hl : Even L)

def rowMask (y : ZMod L) (r : Cell L) : Bit := δ r.2 y
def colMask (x : ZMod L) (r : Cell L) : Bit := δ r.1 x

omit [NeZero L] in
theorem closed_row (y : ZMod L) : ClosedMask (rowMask y) := by
  intro r
  simp [rowMask,diagStep,ex,ey]

omit [NeZero L] in
theorem closed_col (x : ZMod L) : ClosedMask (colMask x) := by
  intro r
  simp [colMask,diagStep,ex,ey,add_comm]

theorem row_col (p q : Bit) (hp : p ≠ q) (y x : ZMod L) :
    Logical (code L) (line hl p (rowMask y)) (line hl q (colMask x)) := by
  refine ⟨line_reflect _ _ _, line_reflect _ _ _, line_code _ _ (closed_row _),
    line_code _ _ (closed_col _), ?_⟩
  simpa [Ne.symm hp, Cell, Fintype.sum_prod_type, rowMask, colMask, δ] using
    line_cross hl q p (colMask x) (rowMask y)

theorem rows_disjoint (p q : Bit) {y y' : ZMod L} (hn : y' ≠ y) :
    Commute (line hl p (rowMask y')) (line hl q (rowMask y)) := by
  have he (i : Cell L) : rowMask y i * rowMask y' i = 0 := by
    by_cases h : i.2 = y <;> simp [rowMask,δ,h,Ne.symm hn]
  simpa [he] using line_cross hl p q (rowMask y') (rowMask y)

theorem local_letter {i : Site L} {k : ℕ} {O : Obs L} (h : Local i k O)
    (p : Bit) (r : Cell L) (hd : k < separation i (r,false)) :
    Commute O (letter hl p r) := by
  unfold letter
  split
  · exact h _ hd 2
  exact (h _ hd 1).mul_right (h (r,true) hd 0)

theorem local_row {i : Site L} {k : ℕ} {O : Obs L} (h : Local i k O)
    (p : Bit) {y : ZMod L} (hd : k < ringDist i.1.2 y) :
    Commute O (line hl p (rowMask y)) := by
  apply line_commute
  intro r hn
  have hr : r.2 = y := by simpa [rowMask,δ] using hn
  apply local_letter hl h
  exact lt_of_lt_of_le (hr.symm ▸ hd : k < ringDist i.1.2 r.2) (le_max_right _ _)

theorem local_col {i : Site L} {k : ℕ} {O : Obs L} (h : Local i k O)
    (p : Bit) {x : ZMod L} (hd : k < ringDist i.1.1 x) :
    Commute O (line hl p (colMask x)) := by
  apply line_commute
  intro r hn
  have hr : r.1 = x := by simpa [colMask,δ] using hn
  apply local_letter hl h
  exact lt_of_lt_of_le (hr.symm ▸ hd : k < ringDist i.1.1 r.1) (le_max_left _ _)

theorem ringDist_gt (i : ZMod L) {k n : ℕ} (hn : k < n) (hs : n + k < L) :
    k < ringDist i (i + n) := by
  have hv : (n : ZMod L).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have : NeZero (n : ZMod L) := ⟨(ZMod.val_ne_zero _).mp (by omega)⟩
  rw [ringDist, add_sub_cancel_left, ← neg_sub, add_sub_cancel_left,
    ZMod.val_neg_of_ne_zero, hv]
  omega

include hl in
/-- Any observable supported on a ball that leaves two rows and one column
unused has scalar compression. The radius may itself grow with L. -/
theorem code_scalar (hL : 2 ≤ L) {i : Site L} {k : ℕ} {O : Obs L}
    (hk : 2*k+3 ≤ L) (h : Local i k O) :
    ∃ c : ℂ, code L * O * code L = c • code L := by
  let y := i.1.2 + ((k+1 : ℕ) : ZMod L)
  let y' := i.1.2 + ((k+2 : ℕ) : ZMod L)
  let x := i.1.1 + ((k+1 : ℕ) : ZMod L)
  have hn : y' ≠ y := by
    intro he
    have hh := congrArg ZMod.val (add_left_cancel he)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hh
    omega
  have hy : k < ringDist i.1.2 y := ringDist_gt _ (by omega) (by omega)
  have hy' : k < ringDist i.1.2 y' := ringDist_gt _ (by omega) (by omega)
  have hx : k < ringDist i.1.1 x := ringDist_gt _ (by omega) (by omega)
  exact two_pairs_scalar (code_proj _) (code_rank hL hl)
    (row_col hl 0 1 zero_ne_one y x) (row_col hl 1 0 one_ne_zero y' x)
    (rows_disjoint hl _ _ hn) (by simpa using line_cross hl 0 0 (colMask x) (rowMask y))
    (local_row hl h _ hy) (local_col hl h _ hx) (local_row hl h _ hy') (local_col hl h _ hx)

end Masks

end Logical

section Strings

/-! ## Two logical qubits on any specified row and column -/

section Strings
variable {L : ℕ} [NeZero L] (hl : Even L)

omit [NeZero L] in
theorem ringDist_pos {i j : ZMod L} (h : i ≠ j) : 0 < ringDist i j := by
  rw [ringDist,lt_min_iff]
  exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr h)),
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr h.symm))⟩

theorem line_ref (p : Bit) {m : Cell L → Bit} (hm : ClosedMask m) (a b : ℝ) :
    Commute (line hl p m) (reference L a b) := by
  have hz (i) : Commute (line hl p m) (az i) :=
    (line_commute hl (fun _ _ => (letter_az _ _ _ _).symm)).symm
  have hw (s) : Commute (line hl p m) (w s) := by
    rw [w_letter hl s]
    have he := line_letter hl p (colour hl s) m
    have hh := ((he s).mul_right (he (s+diagStep))).mul_right
      ((he (s+ex)).mul_right (he (s+ey)))
    by_cases hp : p = colour hl s <;> simpa [hp,hm s] using hh
  have hW (s) : Commute (line hl p m) (W s) :=
    (hw s).mul_right ((hz _).mul_right (hz _))
  exact ((Commute.sum_right _ _ _ (fun i _ => accept_commute (hz i).neg_right)).smul_right a).add_right
    ((Commute.sum_right _ _ _ (fun i _ => accept_commute (hW i).neg_right)).smul_right b)

theorem same_row (p q : Bit) (y : ZMod L) :
    Commute (line hl p (rowMask y)) (line hl q (rowMask y)) := by
  have he : (L:Bit) = 0 := (ZMod.natCast_eq_zero_iff L 2).mpr hl.two_dvd
  simpa [Cell,Fintype.sum_prod_type,rowMask,δ,he] using line_cross hl p q (rowMask y) (rowMask y)

theorem same_col (p q : Bit) (x : ZMod L) :
    Commute (line hl p (colMask x)) (line hl q (colMask x)) := by
  have he : (L:Bit) = 0 := (ZMod.natCast_eq_zero_iff L 2).mpr hl.two_dvd
  simpa [Cell,Fintype.sum_prod_type_right,colMask,δ,he] using
    line_cross hl p q (colMask x) (colMask x)

theorem string_relation (p q : Bit) (x y : ZMod L) :
    let Z := line hl p (rowMask y)
    let X := line hl (q+1) (colMask x)
    Z * X = if p = q then -(X*Z) else X*Z := by
  dsimp only
  split
  next he =>
    subst q
    exact cross_one.mp (row_col hl p (p+1) (by simp) y x).xz.symm
  next he =>
    have ht : p = q+1 := (show ∀ p q : Bit, p ≠ q → p = q+1 by decide) p q he
    exact (show Commute (line hl p (rowMask y)) (line hl (q+1) (colMask x)) by
      simpa only [ite_eq_left ht,cross_zero] using line_cross hl p (q+1) (rowMask y) (colMask x)).eq

end Strings

end Strings

end Kitaev
