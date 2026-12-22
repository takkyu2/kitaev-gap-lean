module

public import Kitaev.PhaseAverage

/-!
# Cost of a negative plaquette

This module averages the second boundary phase and integrates the logarithmic determinant
comparison over frequency to bound the singular-value loss from below, then identifies
the squared commutator of two signed shifts with four times the number of negative faces.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

section Twists

/-! ## Rotations and iterated circular integrals -/

namespace FluxBound
open Real MeasureTheory

theorem av_rotate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    {u : ℂ} (hu : ‖u‖ = 1) : av (fun z => f (u*z)) = av f := by
  have he : Complex.exp (u.arg * Complex.I) = u := by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  rw [av,av,circleAverage_eq_integral_add (f := f) u.arg,circleAverage]
  simp [circleMap_zero, add_mul,Complex.exp_add,he,mul_comm u]

theorem av_rotate_right (f : ℂ → ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    av (fun z => f (z*u)) = av f := by simpa [mul_comm u] using av_rotate f hu

@[fun_prop] theorem continuous_av {X : Type} [TopologicalSpace X] {f : X → ℂ → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (fun x => av (f x)) := by
  have h : Continuous (Function.uncurry (fun x t => f x (circleMap 0 1 t))) :=
    hf.comp (show Continuous (fun x : X × ℝ => (x.1,circleMap 0 1 x.2)) by fun_prop)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 (2*π)).const_smul ((2*π)⁻¹ : ℝ)

theorem av_swap {f : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry f)) :
    av (fun z => av (f z)) = av (fun w => av (fun z => f z w)) := by
  let g (u v : ℝ) := f (circleMap 0 1 u) (circleMap 0 1 v)
  have hc : Continuous (Function.uncurry g) :=
    hf.comp (show Continuous (fun x : ℝ × ℝ =>
        (circleMap 0 1 x.1,circleMap 0 1 x.2)) by fun_prop)
  have hi : IntegrableOn (Function.uncurry g)
      (Set.uIoc 0 (2*π) ×ˢ Set.uIoc 0 (2*π)) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  unfold av circleAverage
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_smul (f := fun v =>
    ∫ u in (0:ℝ)..2*π, g u v)]
  exact congrArg (fun v : ℝ => (2*π)⁻¹ • ((2*π)⁻¹ • v))
    (intervalIntegral_intervalIntegral_swap hi)

theorem av_odd {f : ℂ → ℝ} (h : ∀ z, f (-z) = -f z) :
    av f = 0 := by
  have he := av_rotate f (u := -1) (by simp)
  simp only [neg_one_mul,h] at he
  have hh := av_mul f (-1)
  simp only [neg_one_mul] at hh
  linarith

theorem circ_of_cont {f : ℂ → ℝ} (hf : Continuous f) : Circ f := hf.continuousOn

end FluxBound

namespace FluxBound
open Complex

theorem av_sq (a : ℂ) : av (fun z => (z*a).re^2) = ‖a‖^2/2 := by
  let f (z : ℂ) := (z*a).re^2
  have hf : Circ f := by unfold Circ f; fun_prop
  have hg : Circ (fun z => f (I*z)) := by unfold Circ f; fun_prop
  have he (z : ℂ) (hz : ‖z‖ = 1) : f z + f (I*z) = ‖a‖^2 := by
    have hh := Complex.sq_norm (z*a)
    rw [norm_mul,hz,one_mul] at hh
    dsimp [f]
    rw [mul_assoc,Complex.I_mul_re,neg_sq,hh,Complex.normSq_apply,sq,sq]
  have ht : av (fun z => f z + f (I*z)) = av (fun _ => ‖a‖^2) := av_congr he
  rw [av_add hf hg,av_rotate f norm_I,av_const] at ht
  change av f = _
  linarith

def osc (y : ℝ) (a z : ℂ) : ℝ := 2*y*(z*a).re

theorem av_osc (y : ℝ) (a b : ℂ) :
    av (fun z => (osc y a z - osc y b z)^2) = 2*y^2*‖a-b‖^2 := by
  have he : (fun z => (osc y a z - osc y b z)^2) =
      (fun z => (2*y)^2 * (z*(a-b)).re^2) := by
    funext z
    rw [osc,osc,← mul_sub,← Complex.sub_re,← mul_sub,mul_pow]
  rw [he,av_mul,av_sq]
  ring

def mismatch (y m : ℝ) (a b z : ℂ) :=
  (osc y a z - osc y b z)^2 * (1 - 2*(osc y a z + osc y b z)/m)

theorem av_mismatch (y m : ℝ) (a b : ℂ) :
    av (mismatch y m a b) = 2*y^2*‖a-b‖^2 := by
  let g z := (osc y a z - osc y b z)^2
  let f z := (osc y a z - osc y b z)^2 * (2*(osc y a z + osc y b z)/m)
  have hf : Circ f := by unfold Circ f osc; fun_prop
  have hg : Circ g := by unfold Circ g osc; fun_prop
  have ho : av f = 0 := by
    apply av_odd
    intro z
    simp only [f,osc,neg_mul,Complex.neg_re]
    ring
  have he : mismatch y m a b = (fun z => g z - f z) := by
    funext z; dsimp [mismatch,f,g]; ring
  rw [he,av_sub hg hf,ho,sub_zero]
  exact av_osc _ _ _

def vert {ι : Type} (y : ℝ) (a : ι → ℂ) (w : ℂ) (i : ι) := 1 + w * (y * a i)

section Vertical
variable {ι : Type} {a : ι → ℂ} {s x y p : ℝ} {w : ℂ}

theorem vertical_eq (ha : ∀ i, ‖a i‖ = 1) (hw : ‖w‖ = 1) (y : ℝ) (i : ι) :
    sqn (vert y a w) i = 1+y^2+osc y (a i) w := by
  rw [sqn,vert,Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,norm_mul,norm_mul,hw,ha,one_mul,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,one_mul,Complex.conj_re,osc,mul_left_comm w,
    Complex.re_ofReal_mul]
  ring

theorem vertical_domain (ha : ∀ i, ‖a i‖ = 1) (hw : ‖w‖ = 1) (hy : 0 ≤ y)
    (hx : 0 ≤ x) (ht : x+y < 1) (hp : 0 ≤ p) (i : ι) : Domain (x^2) p (sqn (vert y a w) i) := by
  refine ⟨sq_nonneg _,hp,?_⟩
  apply pow_lt_pow_left₀ _ hx (by decide : 2 ≠ 0)
  have h := norm_sub_norm_le (1 : ℂ) (-(w*(y*a i)))
  rw [norm_one,norm_neg,norm_mul,norm_mul,ha,hw,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy,sub_neg_eq_add] at h
  exact lt_of_lt_of_le (by linarith) h

theorem vertical_strong (ha : ∀ i, ‖a i‖ = 1) (hw : ‖w‖ = 1) (hxy : x ≤ y)
    (hx : 0 ≤ x) (ht : x+y ≤ 2/3) (i : ι) : 4*x^2 ≤ sqn (vert y a w) i := by
  have h := norm_sub_norm_le (1 : ℂ) (-(w*(y*a i)))
  rw [norm_one,norm_neg,norm_mul,norm_mul,ha,hw,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx.trans hxy),sub_neg_eq_add] at h
  rw [show 4*x^2 = (2*x)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by linarith) h) _

end Vertical
end FluxBound

namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℂ} {X : Op ι}
    {x y p : ℝ}

theorem cont_logpen {E : Type} [TopologicalSpace E] {f : E → Op ι}
    (hp : 0 < p) (hf : Continuous f) :
    Continuous (fun u => ld (pen p (f u))) := by
  unfold ld
  apply Continuous.log
  · have hh : Continuous (fun u => pen p (f u)) := by unfold pen; fun_prop
    exact hh.matrix_det.norm
  exact fun u => norm_ne_zero_iff.mpr (pen_pd hp _).det_pos.ne'

def plane (x y : ℝ) (X Y : Op ι) (w z : ℂ) :=
  (1 : Op ι) + w • y • Y + z • x • X

def doubleLog (p x y : ℝ) (X Y : Op ι) :=
  av (fun w => av (fun z => ld (pen p (plane x y X Y w z))))

omit [Fintype ι] in
theorem cont_plane (x y : ℝ) (X Y : Op ι) :
    Continuous (Function.uncurry (plane x y X Y)) := by
  unfold plane Function.uncurry
  fun_prop

theorem cont_logP {E : Type} [TopologicalSpace E] {f : E → Op ι}
    (hp : 0 < p) (x : ℝ) (X : Op ι) (hf : Continuous f) :
    Continuous (fun u => logP p x (f u) X) := by
  apply continuous_av
  exact cont_logpen (f := fun z : E × ℂ => f z.1 + z.2 • x • X) hp (by fun_prop)

omit [Fintype ι] in
theorem vert_diag (y : ℝ) (a : ι → ℂ) (w : ℂ) :
    diagonal (vert y a w) = 1 + w • y • diagonal a := by
  rw [← diagonal_smul,← diagonal_smul,← diagonal_one (n := ι),diagonal_add]
  congr 1

theorem dlog_diag (p x y : ℝ) (X : Op ι) (a : ι → ℂ) :
    doubleLog p x y X (diagonal a) =
    av (fun w => logP p x (diagonal (vert y a w)) X) := by
  simp only [vert_diag]
  rfl

theorem cont_vertical (hp : 0 < p) (x y : ℝ) (a : ι → ℂ) (X : Op ι) :
    Circ (fun w => logP p x (diagonal (vert y a w)) X) := by
  simp only [vert_diag]
  exact circ_of_cont (cont_logP hp x X (by fun_prop))

theorem ld_diag (hp : 0 < p) (a : ι → ℂ) :
    ld (pen p (diagonal a)) = ∑ i, Real.log (p + ‖a i‖^2) := by
  rw [pen,diag_square,← rd_const,← rd_add,ld,rd,det_diagonal,norm_prod]
  have h (i : ι) : ‖((p + sqn a i : ℝ) : ℂ)‖ = p + ‖a i‖^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sqn,abs_of_pos (by positivity)]
  simp_rw [h]
  exact Real.log_prod (fun i _ => by positivity)

def mode (p x y : ℝ) (t w z : ℂ) := Real.log (p+‖1+w*(y*t)+z*x‖^2)

theorem mode_cont (hp : 0 < p) (x y : ℝ) (t : ℂ) :
    Continuous (Function.uncurry (mode p x y t)) := by
  unfold mode Function.uncurry
  apply Continuous.log (by fun_prop)
  exact fun _ => by positivity

theorem mode_log (hp : 0 < p) (x y : ℝ) (a : ι → ℂ) (w : ℂ) :
    logP p x (diagonal (vert y a w)) 1 =
      ∑ i, av (mode p x y (a i) w) := by
  have he (z : ℂ) : diagonal (vert y a w) + z • x • 1 =
      diagonal (fun i => 1+w*(y*a i)+z*x) := by
    rw [← diagonal_one (n := ι),← diagonal_smul,← diagonal_smul,diagonal_add]
    congr 1
    funext i
    rw [vert,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,mul_one]
  unfold logP
  simp only [he,ld_diag hp]
  exact av_sum (f := fun i => mode p x y (a i) w) fun i =>
    circ_of_cont ((mode_cont hp x y (a i)).comp
      (show Continuous (fun z : ℂ => (w,z)) by fun_prop))

theorem flat_log (hp : 0 < p) (x y : ℝ) (ha : ∀ i, ‖a i‖ = 1) :
    doubleLog p x y 1 (diagonal a) = doubleLog p x y (1 : Op ι) 1 := by
  have he (b : ι → ℂ) : doubleLog p x y 1 (diagonal b) =
      ∑ i, av (fun w => av (mode p x y (b i) w)) := by
    rw [dlog_diag]
    simp only [mode_log hp]
    exact av_sum (f := fun i w => av (mode p x y (b i) w))
      fun i => circ_of_cont (continuous_av (mode_cont hp x y _))
  have he' := he (fun _ => 1)
  rw [diagonal_one] at he'
  rw [he,he']
  apply Finset.sum_congr rfl
  intro i _
  rw [← av_rotate_right (fun w => av (mode p x y 1 w)) (ha i)]
  apply av_congr; intro w _
  apply av_congr; intro z _
  simp [mode,mul_assoc,mul_comm (a i)]

end FluxBound

/-! ## From the spectral factor to a commutator bound -/

namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℂ} {X : Op ι}
    {x y p u m : ℝ}

def comm2 (X Y : Op ι) := hs (X*Y - Y*X)
def weightSum (X : Op ι) (a : ι → ℂ) (y m : ℝ) (w : ℂ) : ℝ :=
  ∑ i, ∑ j, ‖X i j‖^2 * mismatch y m (a i) (a j) w

omit [DecidableEq ι] in
theorem weight_circ (X : Op ι) (a : ι → ℂ) (y m : ℝ) :
    Circ (weightSum X a y m) := by
  unfold Circ weightSum mismatch osc
  fun_prop

theorem comm2_diag (X : Op ι) (a : ι → ℂ) :
    comm2 X (diagonal a) = ∑ i, ∑ j, ‖X i j‖^2 * ‖a i-a j‖^2 := by
  rw [comm2,hs_sub_comm,hs_entries]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm (a i),← mul_sub,norm_mul,mul_pow]

theorem av_weight (X : Op ι) (a : ι → ℂ) (y m : ℝ) :
    av (weightSum X a y m) = 2*y^2 * comm2 X (diagonal a) := by
  let f (i j : ι) (w : ℂ) := ‖X i j‖^2 * mismatch y m (a i) (a j) w
  have he (i j : ι) : Circ (f i j) := by unfold Circ f mismatch osc; fun_prop
  have hh (i : ι) : Circ (fun w => ∑ j, f i j w) := by
    unfold Circ f mismatch osc; fun_prop
  change av (fun w => ∑ i, ∑ j, f i j w) = _
  rw [av_sum hh, comm2_diag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [av_sum (he i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [av_mul, av_mismatch]
  ring

theorem dlog_le (hp : 0 < p) (ha : ∀ i, ‖a i‖ = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x+y < 1) (hX : X ∈ unitary (Op ι)) :
    doubleLog p x y X (diagonal a) ≤ doubleLog p x y (1 : Op ι) 1 := by
  rw [← flat_log hp x y ha, dlog_diag,dlog_diag]
  exact av_mono (cont_vertical hp _ _ _ _) (cont_vertical hp _ _ _ _) fun _ hw =>
    diagonal_le hp (vertical_domain ha hw hy hx ht hp.le) hX

omit [DecidableEq ι] in
theorem weighted_secant (hu : 0 ≤ u) (ha : ∀ i, ‖a i‖ = 1) {w : ℂ} (hw : ‖w‖ = 1)
    (hd : ∀ i, Domain (x^2) p (sqn (vert y a w) i))
    (hb : ∀ i, u * disc (x^2) p (sqn (vert y a w) i)^2 ≤
      (sqn (vert y a w) i + p - x^2)^2)
    (hm : m = 1+y^2+p+x^2) (hp : 0 < m) (X : Op ι) :
    u / m^4 * weightSum X a y m w ≤
      ∑ i, ∑ j, ‖X i j‖^2 * (wt (x^2) p (sqn (vert y a w) i) -
        wt (x^2) p (sqn (vert y a w) j))^2 := by
  rw [weightSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (secant_lower (hd i) (hd j) hu (hb i) (hb j) hp)
  rw [vertical_eq ha hw, vertical_eq ha hw,mismatch,hm]
  exact le_of_eq (by ring)

end FluxBound

namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℂ} {X : Op ι}
    {x y p u : ℝ}

theorem averaged_loss (hp : 0 < p) (ha : ∀ i, ‖a i‖ = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x+y < 1) (hX : X ∈ unitary (Op ι)) (hu : 0 ≤ u)
    (hb : ∀ w : ℂ, ‖w‖ = 1 → ∀ i : ι,
      ratio x p (sqn (vert y a w) i)^2 ≤ 1/4 ∧
      u * disc (x^2) p (sqn (vert y a w) i)^2 ≤ (sqn (vert y a w) i + p - x^2)^2) :
    doubleLog p x y X (diagonal a) +
      3/5*u*x^2*y^2*comm2 X (diagonal a) * (p/(1+y^2+p+x^2)^4) ≤
      doubleLog p x y (1 : Op ι) 1 := by
  let m := 1+y^2+p+x^2
  let C := p*x^2/2 * ((1-1/4)/(1+1/4))
  have hm : 0 < m := by unfold m; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hh (w : ℂ) (hw : ‖w‖ = 1) : logP p x (diagonal (vert y a w)) X +
      C * (u/m^4 * weightSum X a y m w) ≤ logP p x (diagonal (vert y a w)) 1 := by
    have hd := vertical_domain ha hw hy hx ht hp.le
    have he := diagonal_loss hp hd hX (show 0 < (1:ℝ)/4 by norm_num)
      (by norm_num) fun i => (hb w hw i).1
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (weighted_secant hu ha hw hd (fun i => (hb w hw i).2) rfl hm X) hC)) he
  have hs := cont_vertical hp x y a
  have hf := ((weight_circ X a y m).const_mul (u/m^4)).const_mul C
  have hl := av_mono ((hs X).add hf) (hs 1) hh
  rw [av_add (hs X) hf,av_mul,av_mul,av_weight] at hl
  rw [← flat_log hp x y ha,dlog_diag,dlog_diag]
  refine le_trans (add_le_add le_rfl ?_) hl
  dsimp only [m,C]
  exact le_of_eq (by ring)

theorem averaged_strong (hp : 0 < p) (ha : ∀ i, ‖a i‖ = 1) (hx : 0 ≤ x)
    (hy : x ≤ y) (ht : x+y ≤ 2/3) (hX : X ∈ unitary (Op ι)) :
    doubleLog p x y X (diagonal a) +
      9/20*x^2*y^2*comm2 X (diagonal a) * (p/(13/9+p)^4) ≤
      doubleLog p x y (1 : Op ι) 1 := by
  have ht' : x+y < 1 := by linarith
  have he := averaged_loss hp ha hx (hx.trans hy) ht' hX (show 0 ≤ (3:ℝ)/4 by norm_num)
    (fun w hw i => (vertical_domain ha hw (hx.trans hy) hx ht' hp.le i).strong
      (vertical_strong ha hw hy hx ht i))
  rw [show (3:ℝ)/5 * (3/4) = 9/20 by norm_num] at he
  have hn : 0 ≤ comm2 X (diagonal a) := hs_nonneg _
  have hsum : 1+y^2+p+x^2 ≤ 13/9+p := by
    nlinarith only [pow_le_pow_left₀ (add_nonneg hx (hx.trans hy)) ht 2,
      mul_nonneg hx (hx.trans hy)]
  refine le_trans ?_ he
  gcongr

theorem averaged_high (hp : 1 ≤ p) (ha : ∀ i, ‖a i‖ = 1) (hx : 0 ≤ x)
    (hy : x ≤ y) (ht : x+y < 1) (hX : X ∈ unitary (Op ι)) :
    doubleLog p x y X (diagonal a) +
      3/10*x^2*y^2*comm2 X (diagonal a) * (p/(2+p)^4) ≤
      doubleLog p x y (1 : Op ι) 1 := by
  have hp' : 0 < p := by linarith
  have hx' : x^2 ≤ 1/4 := by nlinarith [show x ≤ 1/2 by linarith]
  have he := averaged_loss hp' ha hx (hx.trans hy) ht hX (show 0 ≤ (1:ℝ)/2 by norm_num)
    (fun w hw i => (vertical_domain ha hw (hx.trans hy) hx ht hp'.le i).high hx' hp)
  rw [show (3:ℝ)/5 * (1/2) = 3/10 by norm_num] at he
  have hn : 0 ≤ comm2 X (diagonal a) := hs_nonneg _
  have hsum : 1+y^2+p+x^2 ≤ 2+p := by
    nlinarith only [pow_le_pow_left₀ (add_nonneg hx (hx.trans hy)) ht.le 2,
      mul_nonneg hx (hx.trans hy)]
  refine le_trans ?_ he
  gcongr

end FluxBound

end Twists

section LogComparison

/-! ## Diagonalizing the vertical unitary via the Cayley transform -/
namespace FluxBound
open Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U X Y : Op ι}

theorem circle_avoid (A : Op ι) : ∃ z : ℂ, ‖z‖ = 1 ∧ IsUnit (z • (1 : Op ι) - A) := by
  let f (x : ℝ) : ℂ := (x + I)/(x - I)
  have hn (x : ℝ) : (x : ℂ) - I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hi : Function.Injective f := by
    intro x y h
    have hh := (div_eq_div_iff (hn x) (hn y)).mp h
    have hl := congrArg Complex.im hh
    simp [Complex.mul_im] at hl
    linarith
  have hs := (Polynomial.finite_setOfPred_isRoot A.charpoly_monic.ne_zero).preimage
    (hi.injOn (s := _))
  obtain ⟨x,hx⟩ := hs.exists_notMem
  refine ⟨f x,?_,?_⟩
  · rw [show f x = conj ((x : ℂ)-I) / (x-I) by simp [f],norm_div,norm_conj,
      div_self (norm_ne_zero_iff.mpr (hn x))]
  apply of_not_not
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff,mem_spectrum_iff_isRoot_charpoly]
  exact hx

theorem scalar_unitary {z : ℂ} (hz : ‖z‖ = 1) :
    z • (1 : Op ι) ∈ unitary (Op ι) := by
  have hu : z ∈ unitary ℂ :=
    ⟨(mul_comm _ _).trans (scalar_phase _ hz), scalar_phase _ hz⟩
  exact Unitary.smul_mem (⟨z,hu⟩ : unitary ℂ) (unitary _).one_mem

theorem cayley_herm (hx : X ∈ unitary (Op ι)) (hy : Y ∈ unitary (Op ι))
    (he : IsUnit (X-Y)) :
    ∃ H : Op ι, H.IsHermitian ∧ H*(X-Y) = I • (X+Y) := by
  let H := I • (X+Y) * (X-Y)⁻¹
  have hb : H*(X-Y) = I • (X+Y) := by
    unfold H
    rw [mul_assoc,nonsing_inv_mul _ (det_unit he),mul_one]
  refine ⟨H,?_,hb⟩
  rw [isHermitian_iff_isSelfAdjoint,IsSelfAdjoint]
  apply he.star.mul_left_cancel
  apply he.mul_right_cancel
  rw [← star_mul H, hb, mul_assoc _ H, hb,star_smul,Complex.star_def, Complex.conj_I,
    star_sub,star_add, Matrix.smul_mul,Matrix.mul_smul,neg_smul,← smul_neg]
  simp only [add_mul,sub_mul,mul_add,mul_sub,hx.1,hy.1]
  congr 1
  abel

theorem dress_unit (hu : U ∈ unitary (Op ι)) (hx : X ∈ unitary (Op ι)) :
    dress U X ∈ unitary (Op ι) :=
  (unitary _).mul_mem ((unitary _).mul_mem hu hx) (star_unit hu)

theorem cayley_diagonal {d : ι → ℝ} {z : ℂ}
    (h : rd d * (z • (1 : Op ι)-Y) = I • (z • (1 : Op ι)+Y)) :
    Y = diagonal (fun i => Y i i) := by
  ext i j
  by_cases hn : i=j
  · subst j; simp
  have he := congrArg (fun M : Op ι => M i j) h
  simp only [rd,diagonal_mul,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply_ne hn,smul_eq_mul] at he
  rw [diagonal_apply_ne _ hn]
  have hh : ((d i : ℂ) + I) * Y i j = 0 := by linear_combination -he
  exact (mul_eq_zero.mp hh).resolve_left (by
    intro hh; have := congrArg Complex.im hh; simp at this)

theorem unitary_spectral (hy : Y ∈ unitary (Op ι)) :
    ∃ U ∈ unitary (Op ι), ∃ a : ι → ℂ, (∀ i, ‖a i‖ = 1) ∧ Y = dress U (diagonal a) := by
  obtain ⟨z,hz,he⟩ := circle_avoid Y
  obtain ⟨H,hh,hb⟩ := cayley_herm (scalar_unitary hz) hy he
  obtain ⟨U,hu,d,rfl⟩ := spectral_rd hh
  have hc := congrArg (dress (star U)) hb
  rw [dress_mul (star_unit hu),dress_sub,dress_smul,dress_one (star_unit hu),
    dress_cancel' hu,dress_smul,dress_add,dress_smul,dress_one (star_unit hu)] at hc
  let a i := dress (star U) Y i i
  have hd : dress (star U) Y = diagonal a := cayley_diagonal hc
  refine ⟨U,hu,a,?_,by rw [← hd,dress_cancel hu]⟩
  have hv := (dress_unit (star_unit hu) hy).1
  rw [hd,diag_square] at hv
  intro i
  have hi : ‖a i‖^2 = 1 := by
    have ht := congrArg (fun M : Op ι => atD M i) hv
    rw [atD_rd] at ht
    simpa [sqn,atD] using ht
  nlinarith only [hi,norm_nonneg (a i)]

end FluxBound

namespace FluxBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U X Y : Op ι} {p x y : ℝ}

theorem dlog_unit (hu : U ∈ unitary (Op ι)) (X Y : Op ι) (p x y : ℝ) :
    doubleLog p x y (dress U X) (dress U Y) = doubleLog p x y X Y := by
  have he (w z : ℂ) : plane x y (dress U X) (dress U Y) w z = dress U (plane x y X Y w z) := by
    simp only [plane,dress_add,dress_smul,dress_one hu]
  simp only [doubleLog,he,pen_dress hu,unitary_ld hu]

theorem comm2_unit (hu : U ∈ unitary (Op ι)) (X Y : Op ι) :
    comm2 (dress U X) (dress U Y) = comm2 X Y := by
  rw [comm2,← dress_mul hu,← dress_mul hu,← dress_sub,hs_unitary hu]; rfl

theorem vertical_reduce (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    ∃ A ∈ unitary (Op ι), ∃ a : ι → ℂ, (∀ i, ‖a i‖ = 1) ∧
      (∀ p x y, doubleLog p x y X Y = doubleLog p x y A (diagonal a)) ∧
      comm2 X Y = comm2 A (diagonal a) := by
  obtain ⟨U,hu,a,ha,rfl⟩ := unitary_spectral hY
  refine ⟨_,dress_unit (star_unit hu) hX,a,ha,?_,?_⟩
  · intro p x y
    rw [← dlog_unit hu (dress (star U) X) _ _ _ _,dress_cancel hu]
  rw [← comm2_unit hu (dress (star U) X),dress_cancel hu]

theorem log_monotone (hp : 0 < p) (hx : 0 ≤ x) (hy : x ≤ y) (ht : x+y < 1)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    doubleLog p x y X Y ≤ doubleLog p x y (1 : Op ι) 1 := by
  obtain ⟨A,hA,a,ha,h,_⟩ := vertical_reduce hX hY
  rw [h]
  exact dlog_le hp ha hx (hx.trans hy) ht hA

theorem log_strong (hp : 0 < p) (hx : 0 ≤ x) (hy : x ≤ y) (ht : x+y ≤ 2/3)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    doubleLog p x y X Y + 9/20*x^2*y^2*comm2 X Y*(p/(13/9+p)^4) ≤
      doubleLog p x y (1 : Op ι) 1 := by
  obtain ⟨A,hA,a,ha,h,he⟩ := vertical_reduce hX hY
  rw [h,he]
  exact averaged_strong hp ha hx hy ht hA

theorem log_high (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : x ≤ y) (ht : x+y < 1)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    doubleLog p x y X Y + 3/10*x^2*y^2*comm2 X Y*(p/(2+p)^4) ≤
      doubleLog p x y (1 : Op ι) 1 := by
  obtain ⟨A,hA,a,ha,h,he⟩ := vertical_reduce hX hY
  rw [h,he]
  exact averaged_high hp ha hx hy ht hA

end FluxBound

end LogComparison

section Frequency

/-! ## The frequency integral of a logarithmic mode -/
namespace FluxBound

open Filter Topology Real MeasureTheory Set

def modeLog (q t : ℝ) : ℝ := log (t^2+q) - log (t^2)

def primitive (q t : ℝ) :=
  t * log (t^2+q) - 2 * (t*log t) + 2*√q*arctan (t/√q)

section Mode
variable {q t : ℝ}

theorem modeLog_nonneg (hq : 0 ≤ q) (ht : 0 < t) : 0 ≤ modeLog q t :=
  sub_nonneg.mpr (log_le_log (by positivity) (le_add_of_nonneg_right hq))

theorem modeLog_mono {b : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (hb : q ≤ b) :
    modeLog q t ≤ modeLog b t :=
  sub_le_sub (log_le_log (by positivity) (add_le_add le_rfl hb)) le_rfl

theorem mode_limit (hq : 0 ≤ q) :
    Tendsto (fun t => t * modeLog q t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.const_div_atTop q) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg ht.le (modeLog_nonneg hq ht)
  filter_upwards [eventually_gt_atTop 0] with t ht
  change t * modeLog q t ≤ q/t
  rw [modeLog,← log_div (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) ht.le).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem primitive_deriv (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (primitive q) (modeLog q t) t := by
  have h₁ := (hasDerivAt_id' t).mul
    ((((hasDerivAt_id' t).pow 2).add_const q).log (by dsimp; positivity))
  have h₂ := ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).log ht.ne')).const_mul 2
  have h₃ := ((hasDerivAt_id' t).div_const (√q)).arctan.const_mul (2*√q)
  convert (h₁.sub h₂).add h₃ using 1
  · rfl
  dsimp [modeLog]
  rw [log_pow]
  norm_num
  field_simp
  rw [Real.sq_sqrt hq.le]; ring

theorem atan_limit (hq : 0 < q) :
    Tendsto (fun t => arctan (t/q)) atTop (𝓝 (π/2)) :=
  (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hq)

theorem primitive_limit (hq : 0 < q) : Tendsto (primitive q) atTop (𝓝 (π*√q)) := by
  have h := (mode_limit hq.le).add ((atan_limit (sqrt_pos.mpr hq)).const_mul (2*√q))
  rw [show 0+2*√q*(π/2) = π*√q by ring] at h
  apply h.congr
  intro t
  simp only [primitive,modeLog,log_pow]
  push_cast
  ring

theorem mode_integral (hq : 0 ≤ q) :
    IntegrableOn (modeLog q) (Ioi 0) ∧ (∫ t in Ioi 0, modeLog q t) = π * √q := by
  rcases hq.eq_or_lt with he | hp
  · subst q
    unfold modeLog
    simp
  have hc : ContinuousWithinAt (primitive q) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    unfold primitive
    have hh : Continuous (fun t : ℝ => log (t^2 + q)) :=
      Continuous.log (by fun_prop) (fun t => by positivity)
    exact ((continuous_id.mul hh).sub (continuous_const.mul continuous_mul_log)).add
      (continuous_const.mul (continuous_arctan.comp (continuous_id.div_const _)))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc (fun _ ht => primitive_deriv hp ht)
    (fun _ ht => modeLog_nonneg hp.le ht) (primitive_limit hp), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc (fun _ ht => primitive_deriv hp ht)
    (fun _ ht => modeLog_nonneg hp.le ht) (primitive_limit hp)]
  simp [primitive]

end Mode
end FluxBound

namespace FluxBound
open Filter Topology Real MeasureTheory Set

def kernel (b t : ℝ) := t^2/(b+t^2)^4
def aux (a : ℝ) (n : ℕ) (t : ℝ) := t/(a^2+t^2)^n

def rationalPrimitive (a t : ℝ) :=
  arctan (t/a)/(16*a^5) + aux a 1 t/(16*a^4) + aux a 2 t/(24*a^2) - aux a 3 t/6

section Rational
variable {a : ℝ}

theorem aux_deriv (ha : 0 < a) (n : ℕ) (t : ℝ) :
    HasDerivAt (aux a n)
      (((a^2+t^2)^n - t*(n*(a^2+t^2)^(n-1)*(2*t)))/((a^2+t^2)^n)^2) t := by
  have hh := (hasDerivAt_id' t).div
    ((((hasDerivAt_id' t).pow 2).const_add (a^2)).pow n) (by dsimp; positivity)
  unfold aux
  simpa [Pi.pow_def,Pi.div_def] using hh

theorem aux_limit (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (aux a n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.const_div_atTop (1 : ℝ)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht; unfold aux; positivity
  filter_upwards [eventually_gt_atTop 1] with t ht
  change t/(a^2+t^2)^n ≤ 1/t
  rw [div_le_div_iff₀ (by positivity) (by linarith : 0 < t),one_mul,← sq]
  exact (le_add_of_nonneg_left (sq_nonneg a)).trans
    (le_self_pow₀ (by nlinarith [sq_nonneg a]) (by omega))

theorem rational_limit (ha : 0 < a) :
    Tendsto (rationalPrimitive a) atTop (𝓝 (π/(32*a^5))) := by
  have hh := ((((atan_limit ha).div_const (16*a^5)).add
    ((aux_limit ha 1 le_rfl).div_const (16*a^4))).add
    ((aux_limit ha 2 (by decide)).div_const (24*a^2))).sub
    ((aux_limit ha 3 (by decide)).div_const 6)
  rwa [show π/2/(16*a^5)+0/(16*a^4)+0/(24*a^2)-0/6 = π/(32*a^5) by ring] at hh

theorem rational_deriv (ha : 0 < a) (t : ℝ) :
    HasDerivAt (rationalPrimitive a) (kernel (a^2) t) t := by
  have hh := (((((hasDerivAt_id' t).div_const a).arctan.div_const (16*a^5)).add
    ((aux_deriv ha 1 t).div_const (16*a^4))).add
    ((aux_deriv ha 2 t).div_const (24*a^2))).sub ((aux_deriv ha 3 t).div_const 6)
  convert hh using 1
  · rfl
  norm_num [kernel]
  field_simp
  ring

theorem rational_integral (ha : 0 < a) :
    IntegrableOn (kernel (a^2)) (Ioi 0) ∧
      (∫ t in Ioi 0, kernel (a^2) t) = π/(32*a^5) := by
  have hn (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : 0 ≤ kernel (a^2) t := by unfold kernel; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => rational_deriv ha t) hn
    (rational_limit ha),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => rational_deriv ha t) hn (rational_limit ha)]
  simp [rationalPrimitive,aux]

end Rational
end FluxBound

namespace FluxBound
open scoped MatrixOrder
open Real Set MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sqvals (A : Op ι) := (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues

theorem sqvals_nonneg (A : Op ι) (i : ι) : 0 ≤ sqvals A i :=
  (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i

theorem sqvals_bound [Nonempty ι] (A : Op ι) (i : ι) : sqvals A i ≤ ‖A‖^2 := by
  have he := spectrum.norm_le_norm_of_mem
    ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues_mem_spectrum_real i)
  change ‖sqvals A i‖ ≤ ‖star A * A‖ at he
  rw [CStarRing.norm_star_mul_self,← sq] at he
  exact (le_abs_self _).trans he

def freq (A : Op ι) (t : ℝ) := ld (pen (t^2) A) - Fintype.card ι * log (t^2)

theorem freq_eq (A : Op ι) {t : ℝ} (ht : 0 < t) :
    freq A t = ∑ i, modeLog (sqvals A i) t := by
  let h := (posSemidef_conjTranspose_mul_self A).isHermitian
  let U : Op ι := h.eigenvectorUnitary
  have hu : U ∈ unitary (Op ι) := h.eigenvectorUnitary.property
  have he : star A * A = dress U (rd (sqvals A)) := h.spectral_theorem
  have hf : pen (t^2) A = dress U (rd fun i => t^2 + sqvals A i) := by
    rw [pen,he,rd_add,rd_const,dress_add,dress_smul,dress_one hu]
  rw [freq,hf,unitary_ld hu,ld,rd,det_diagonal,norm_prod]
  have hn (i : ι) : ‖((t^2 + sqvals A i : ℝ) : ℂ)‖ = t^2 + sqvals A i := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos_of_pos_of_nonneg
      (by positivity) (sqvals_nonneg _ _))]
  simp_rw [hn,modeLog]
  rw [log_prod (fun i _ => (add_pos_of_pos_of_nonneg (by positivity) (sqvals_nonneg _ _)).ne'),
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem freq_integral (A : Op ι) : IntegrableOn (freq A) (Ioi 0) ∧
    (∫ t in Ioi 0, freq A t) = π * sumSingular A := by
  have hi (i : ι) := mode_integral (sqvals_nonneg A i)
  have hf : EqOn (freq A) (fun t => ∑ i, modeLog (sqvals A i) t) (Ioi 0) :=
    fun _ ht => freq_eq _ ht
  have hh : IntegrableOn (fun t => ∑ i, modeLog (sqvals A i) t) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => (hi i).1
  refine ⟨hh.congr_fun hf.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hf,integral_finsetSum _ (fun i _ => (hi i).1),
    sumSingular,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (hi i).2)

theorem freq_bound [Nonempty ι] {A : Op ι} {C t : ℝ} (hc : ‖A‖ ≤ C) (ht : 0 < t) :
    ‖freq A t‖ ≤ Fintype.card ι * modeLog (C^2) t := by
  rw [freq_eq _ ht,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg fun i _ => modeLog_nonneg (sqvals_nonneg _ _) ht)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    modeLog_mono (sqvals_nonneg A i) ht ((sqvals_bound A i).trans
      (pow_le_pow_left₀ (norm_nonneg _) hc 2)))

end FluxBound

/-! ## Integration of the phase averages -/
namespace FluxBound
open Real Set Filter Topology MeasureTheory

/-- On the positive half-line we only ask for continuity away from zero. -/
def Regular {E : Type} [TopologicalSpace E] (f : E → ℝ → ℝ) :=
  Continuous (fun p : E × (Ioi (0:ℝ)) => f p.1 p.2)

theorem Regular.average {E : Type} [TopologicalSpace E] {f : (E × ℂ) → ℝ → ℝ}
    (hf : Regular f) :
    Regular (fun x t => av (fun z => f (x,z) t)) := by
  apply continuous_av (f := fun p : E × (Ioi (0:ℝ)) => fun z => f (p.1,z) p.2)
  exact (show Continuous (fun p : (E × ℂ) × (Ioi (0:ℝ)) => f p.1 p.2) from hf).comp
    (show Continuous (fun p : (E × (Ioi (0:ℝ))) × ℂ =>
      ((p.1.1,p.2),p.1.2)) by fun_prop)

theorem av_integral {f : ℂ → ℝ → ℝ} {g : ℝ → ℝ} (hf : Regular f)
    (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, 0 < t → ‖f z t‖ ≤ g t) :
    IntegrableOn (fun t => av (fun z => f z t)) (Ioi 0) ∧
    (∫ t in Ioi 0, av (fun z => f z t)) = av (fun z => ∫ t in Ioi 0, f z t) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let k (p : ℝ × ℝ) := f (circleMap 0 1 p.1) p.2
  have hs : MeasurableSet (Ioc (0:ℝ) (2*π) ×ˢ Ioi (0:ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Ioi
  have hc : ContinuousOn k (Ioc 0 (2*π) ×ˢ Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (show Continuous (fun p : ℂ × (Ioi (0:ℝ)) => f p.1 p.2) from hf).comp
      (show Continuous (fun p : (Ioc (0:ℝ) (2*π) ×ˢ Ioi (0:ℝ)) =>
        (circleMap 0 1 p.val.1, (⟨p.val.2,p.property.2⟩ : Ioi (0:ℝ)))) by fun_prop)
  have hi : Integrable k (μ.prod ν) := by
    refine (hg.integrable.comp_snd μ).mono' ?_ ?_
    · dsimp only [μ,ν]
      rw [Measure.prod_restrict]
      exact hc.aestronglyMeasurable hs
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with p ht
    exact hb _ (by simp) _ ht
  have he : (∫ t, ∫ θ, k (θ,t) ∂μ ∂ν) = ∫ θ, ∫ t, k (θ,t) ∂ν ∂μ :=
    (integral_integral_swap hi).symm
  unfold av circleAverage
  have ha : 0 ≤ 2*π := by positivity
  simp only [intervalIntegral.integral_of_le ha, smul_eq_mul]
  exact ⟨hi.integral_prod_right.const_mul _, by
    rw [integral_const_mul]; exact congrArg ((2*π)⁻¹ * ·) he⟩

theorem av_bound {f : ℂ → ℝ} (hf : Circ f) {C : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C) :
    ‖av f‖ ≤ C := by
  have hh (z : ℂ) (hz : ‖z‖ = 1) : -C ≤ f z ∧ f z ≤ C := abs_le.mp (h z hz)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(av_const (-C)).symm.le.trans (av_mono (circ_const _) hf fun z hz => (hh z hz).1),
    (av_mono hf (circ_const _) fun z hz => (hh z hz).2).trans (av_const C).le⟩

end FluxBound

namespace FluxBound
open Real Set Filter Topology MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem regular_freq {E : Type} [TopologicalSpace E] {f : E → Op ι} (hf : Continuous f) :
    Regular (fun z t => freq (f z) t) := by
  unfold Regular freq ld
  apply Continuous.sub
  · have h : Continuous (fun p : E × (Ioi (0:ℝ)) => pen (p.2.val^2) (f p.1)) := by
      unfold pen
      fun_prop
    exact Continuous.log h.matrix_det.norm (fun p => norm_ne_zero_iff.mpr (pen_pd
      (pow_pos (show 0 < p.2.val from p.2.property) 2) _).det_pos.ne')
  apply Continuous.const_mul
  exact Continuous.log (by fun_prop) (fun p => (pow_pos (show 0 < p.2.val from p.2.property) 2).ne')

theorem freq_av [Nonempty ι] {f : ℂ → Op ι} (hf : Continuous f) {C : ℝ}
    (hc : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C) :
    (∫ t in Ioi 0, av (fun z => freq (f z) t)) = π * av (fun z => sumSingular (f z)) := by
  have hg : IntegrableOn (fun t => Fintype.card ι * modeLog (C^2) t) (Ioi 0) :=
    (mode_integral (sq_nonneg C)).1.integrable.const_mul _
  have hh := (av_integral (regular_freq hf) hg
    (fun z hz _ ht => freq_bound (hc z hz) ht)).2
  simp_rw [hh, (freq_integral _).2,av_mul]

theorem plane_norm (X Y : Op ι) (x y : ℝ) {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    ‖plane x y X Y w z‖ ≤ ‖(1 : Op ι)‖ + |y| * ‖Y‖ + |x| * ‖X‖ := by
  unfold plane
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,norm_smul,hw,hz,one_mul,one_mul,
    Real.norm_eq_abs,Real.norm_eq_abs]

def dav (X Y : Op ι) (x y t : ℝ) :=
  av (fun w => av (fun z => freq (plane x y X Y w z) t))

theorem dav_eq (X Y : Op ι) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    dav X Y x y t = doubleLog (t^2) x y X Y - Fintype.card ι * log (t^2) := by
  let f (w z : ℂ) := ld (pen (t^2) (plane x y X Y w z))
  have h : Continuous (Function.uncurry f) := cont_logpen (by positivity) (cont_plane _ _ _ _)
  have hh (w : ℂ) : Circ (f w) :=
    ld_circ (pen_circ (pencil_circ _ _ _) _) (fun _ _ => pen_pd (by positivity) _)
  let c := Fintype.card ι * log (t^2)
  change av (fun w => av (fun z => f w z - c)) = av (fun w => av (f w)) - c
  simp_rw [av_sub (hh _) (circ_const c), av_const]
  rw [av_sub (circ_of_cont (continuous_av h)) (circ_const c),av_const]

theorem dav_integral [Nonempty ι] (X Y : Op ι) (x y : ℝ) :
    IntegrableOn (dav X Y x y) (Ioi 0) ∧ (∫ t in Ioi 0, dav X Y x y t) =
      π * twistEnergy X Y x y := by
  let C := ‖(1 : Op ι)‖ + |y| * ‖Y‖ + |x| * ‖X‖
  have hg : IntegrableOn (fun t => Fintype.card ι * modeLog (C^2) t) (Ioi 0) :=
    (mode_integral (sq_nonneg C)).1.integrable.const_mul _
  have hf := regular_freq (cont_plane x y X Y)
  have hh (w : ℂ) : Continuous (plane x y X Y w) := by unfold plane; fun_prop
  have hb (w : ℂ) (hw : ‖w‖ = 1) (t : ℝ) (ht : 0 < t) :
      ‖av (fun z => freq (plane x y X Y w z) t)‖ ≤ Fintype.card ι * modeLog (C^2) t := by
    have hr : Circ (fun z => freq (plane x y X Y w z) t) :=
      (ld_circ (pen_circ (pencil_circ _ _ _) _)
        (fun _ _ => pen_pd (by positivity) _)).sub (circ_const _)
    exact av_bound hr fun _ hz => freq_bound (plane_norm _ _ _ _ hw hz) ht
  have hi := av_integral hf.average hg hb
  refine ⟨hi.1,hi.2.trans ?_⟩
  change _ = π * av (fun w => av (fun z => sumSingular (plane x y X Y w z)))
  rw [← av_mul]
  exact av_congr (fun w hw => freq_av (hh w) (fun _ hz => plane_norm _ _ _ _ hw hz))

end FluxBound

end Frequency

section FluxCost

/-! ## Integrated flux penalties -/

namespace FluxBound
open MeasureTheory Set Real Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {X Y : Op ι} {x y : ℝ}

def difference (X Y : Op ι) (x y t : ℝ) :=
  dav (1 : Op ι) 1 x y t - dav X Y x y t

omit [Nonempty ι] in
theorem difference_eq (X Y : Op ι) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    difference X Y x y t =
      doubleLog (t^2) x y (1 : Op ι) 1 - doubleLog (t^2) x y X Y := by
  rw [difference,dav_eq _ _ _ _ ht,dav_eq _ _ _ _ ht]
  ring

theorem difference_int (X Y : Op ι) (x y : ℝ) :
    IntegrableOn (difference X Y x y) (Ioi 0) ∧
    (∫ t in Ioi 0, difference X Y x y t) =
      π * (twistEnergy (1 : Op ι) 1 x y - twistEnergy X Y x y) := by
  have h₁ := dav_integral (1 : Op ι) 1 x y
  have h₂ := dav_integral X Y x y
  refine ⟨h₁.1.sub h₂.1,?_⟩
  unfold difference
  rw [integral_sub h₁.1 h₂.1,h₁.2,h₂.2,mul_sub]

theorem strong_sorted (hx : 0 ≤ x) (hy : x ≤ y) (ht : x+y ≤ 2/3)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    (7/1280)*x^2*y^2*comm2 X Y ≤ twistEnergy (1 : Op ι) 1 x y - twistEnergy X Y x y := by
  let a := √((13 : ℝ)/9)
  have ha : 0 < a := by unfold a; positivity
  have he : a^2 = 13/9 := sq_sqrt (by norm_num)
  have hr := rational_integral ha
  rw [he] at hr
  let C := 9/20*x^2*y^2*comm2 X Y
  have hb (t : ℝ) (ht' : t ∈ Ioi (0:ℝ)) : C * kernel (13/9) t ≤ difference X Y x y t := by
    rw [difference_eq _ _ _ _ ht', le_sub_iff_add_le',kernel]
    exact log_strong (pow_pos ht' 2) hx hy ht hX hY
  have hd := difference_int X Y x y
  have hi := setIntegral_mono_on (hr.1.integrable.const_mul C) hd.1 measurableSet_Ioi hb
  rw [integral_const_mul,hr.2,hd.2] at hi
  have hu : a ≤ 241/200 := by nlinarith only [he]
  have hm : 7/1280 ≤ 9/20 / (32*a^5) := by
    rw [le_div_iff₀ (by positivity : 0 < 32*a^5)]
    linarith only [pow_le_pow_left₀ ha.le hu 5]
  have hc : 0 ≤ comm2 X Y := hs_nonneg _
  apply le_of_mul_le_mul_left _ pi_pos
  refine le_trans ?_ hi
  calc
    _ ≤ π * ((9/20/(32*a^5))*x^2*y^2*comm2 X Y) := by gcongr
    _ = _ := by unfold C; ring

theorem general_sorted (hx : 0 ≤ x) (hy : x ≤ y) (ht : x+y < 1)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    (1/20000)*x^2*y^2*comm2 X Y ≤ twistEnergy (1 : Op ι) 1 x y - twistEnergy X Y x y := by
  have hd := difference_int X Y x y
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] difference X Y x y := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht'
    rw [Pi.zero_apply,difference_eq _ _ _ _ ht',sub_nonneg]
    exact log_monotone (pow_pos ht' 2) hx hy ht hX hY
  have hs : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ ht' => zero_lt_one.trans ht'.1
  have hm := setIntegral_mono_set hd.1 hn (Eventually.of_forall (show ∀ t, t ∈ Ioc (1:ℝ) 2 →
    t ∈ Ioi 0 from fun _ h => hs h))
  rw [hd.2] at hm
  have hc : 0 ≤ comm2 X Y := hs_nonneg _
  let C := 3/10*x^2*y^2*comm2 X Y
  have hb (t : ℝ) (ht' : t ∈ Ioc (1:ℝ) 2) : C / 6^4 ≤ difference X Y x y t := by
    have he := one_le_pow₀ ht'.1.le (n := 2)
    have hh := log_high he hx hy ht hX hY
    have hf : 2+t^2 ≤ 6 := by nlinarith [ht'.2,ht'.1]
    rw [difference_eq _ _ _ _ (hs ht')]
    refine le_trans ?_ (le_sub_iff_add_le'.mpr hh)
    rw [div_eq_mul_one_div]
    have hC : 0 ≤ C := by unfold C; positivity
    exact mul_le_mul_of_nonneg_left (by gcongr) hC
  have hl := setIntegral_mono_on (integrableOn_const (C := C/6^4) (by simp [volume_Ioc])) (hd.1.mono_set hs)
    measurableSet_Ioc hb
  rw [setIntegral_const,volume_real_Ioc,show max ((2:ℝ)-1) 0 = 1 by norm_num,one_smul] at hl
  apply le_of_mul_le_mul_left _ pi_pos
  refine le_trans ?_ (hl.trans hm)
  have hpos : 0 ≤ x^2*y^2*comm2 X Y := by positivity
  unfold C
  linarith only [mul_le_mul_of_nonneg_right pi_lt_four.le hpos,hpos]

end FluxBound

namespace FluxBound
open Real MeasureTheory Set
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Op ι} {x y p : ℝ}

theorem doubleLog_symm (hp : 0 < p) (x y : ℝ) (X Y : Op ι) :
    doubleLog p x y X Y = doubleLog p y x Y X := by
  have hc := cont_logpen hp (cont_plane x y X Y)
  have hh (w z : ℂ) : plane x y X Y w z = plane y x Y X z w := by
    unfold plane; abel
  exact (av_swap (f := fun w z => ld (pen p (plane x y X Y w z))) hc).trans (by
    simp only [hh,doubleLog])

theorem energy_symm [Nonempty ι] (X Y : Op ι) (x y : ℝ) :
    twistEnergy X Y x y = twistEnergy Y X y x := by
  apply mul_left_cancel₀ pi_pos.ne'
  rw [← (dav_integral X Y x y).2,← (dav_integral Y X y x).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [dav_eq _ _ _ _ ht,dav_eq _ _ _ _ ht,doubleLog_symm (pow_pos ht 2)]

omit [Fintype ι] in
theorem plane_neg (X Y : Op ι) (x y : ℝ) (w z : ℂ) :
    plane (-x) y X Y w z = plane x y X Y w (-z) := by
  simp [plane]

theorem energy_neg (X Y : Op ι) (x y : ℝ) :
    twistEnergy X Y (-x) y = twistEnergy X Y x y := by
  apply av_congr
  intro w _
  change av (fun z => sumSingular (plane (-x) y X Y w z)) =
    av (fun z => sumSingular (plane x y X Y w z))
  simpa only [neg_one_mul,plane_neg] using
    av_rotate (fun z => sumSingular (plane x y X Y w z)) (u := -1) (by simp)

theorem energy_abs [Nonempty ι] (X Y : Op ι) (x y : ℝ) :
    twistEnergy X Y |x| |y| = twistEnergy X Y x y := by
  have he (A B : Op ι) (u v : ℝ) : twistEnergy A B |u| v = twistEnergy A B u v := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,energy_neg]
  rw [he,energy_symm,he,energy_symm Y]

theorem ordered_cost [Nonempty ι] {b : ℝ} (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι))
    (h : ∀ A B : Op ι, A ∈ unitary (Op ι) → B ∈ unitary (Op ι) →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → u+v = |x|+|y| →
      b*u^2*v^2*comm2 A B ≤ twistEnergy (1 : Op ι) 1 u v - twistEnergy A B u v) :
    b*x^2*y^2*comm2 X Y ≤ twistEnergy (1 : Op ι) 1 x y - twistEnergy X Y x y := by
  rcases le_total |x| |y| with hle | hle
  · simpa only [sq_abs,energy_abs] using h X Y hX hY _ _ (abs_nonneg x) hle rfl
  have hh := h Y X hY hX _ _ (abs_nonneg y) hle (add_comm _ _)
  rwa [energy_abs,energy_abs,energy_symm _ _ y x,energy_symm Y, sq_abs,sq_abs,
    show comm2 Y X = comm2 X Y from hs_sub_comm _ _,mul_right_comm b] at hh

theorem strong_cost [Nonempty ι] (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι))
    (ht : |x| + |y| ≤ 2/3) :
    7/1280*x^2*y^2*comm2 X Y ≤ twistEnergy (1 : Op ι) 1 x y - twistEnergy X Y x y :=
  ordered_cost hX hY (fun _ _ ha hb _ _ hu hv he => strong_sorted hu hv (he.le.trans ht) ha hb)

theorem general_cost [Nonempty ι] (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι))
    (ht : |x| + |y| < 1) :
    1/20000*x^2*y^2*comm2 X Y ≤ twistEnergy (1 : Op ι) 1 x y - twistEnergy X Y x y :=
  ordered_cost hX hY (fun _ _ ha hb _ _ hu hv he => general_sorted hu hv (he.le.trans_lt ht) ha hb)

end FluxBound

namespace FluxBound
variable {L : ℕ} [NeZero L]

def sg (b : Bool) : ℂ := if b then -1 else 1

theorem sg_mul (a b : Bool) : sg a * sg b = sg (a ^^ b) := by
  cases a <;> cases b <;> simp [sg]

theorem sg_star (a : Bool) : star (sg a) = sg a := by cases a <;> simp [sg]

omit [NeZero L] in
theorem shift_entry (e : Cell L) (u : Cell L → Bool) (r s : Cell L) :
    signedShift e u r s = if s = r+e then sg (u r) else 0 := rfl

theorem shift_left (e : Cell L) (u : Cell L → Bool) (M : Op (Cell L)) (r s : Cell L) :
    (signedShift e u * M) r s = sg (u r) * M (r+e) s := by
  simp [Matrix.mul_apply,shift_entry,ite_mul]

theorem shift_unit (e : Cell L) (u : Cell L → Bool) :
    signedShift e u ∈ unitary (Op (Cell L)) := by
  suffices signedShift e u * star (signedShift e u) = 1 from
    ⟨mul_eq_one_comm.mp this,this⟩
  ext r s
  rw [shift_left,star_eq_conjTranspose,conjTranspose_apply,shift_entry]
  by_cases h : r=s
  · subst s; simp [sg]
    split <;> simp
  simp [h]

theorem shift_prod (e f : Cell L) (u w : Cell L → Bool) :
    signedShift e u * signedShift f w =
      signedShift (e+f) (fun i => u i ^^ w (i+e)) := by
  ext i j
  rw [shift_left,shift_entry,shift_entry,add_assoc,mul_ite,sg_mul,mul_zero]

theorem shift_comm (u w : Cell L → Bool) :
    comm2 (signedShift ex u) (signedShift ey w) = 4 * (negativeFaces u w : ℝ) := by
  rw [comm2,shift_prod,shift_prod,add_comm ey ex,hs_entries,negativeFaces]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (i+ (ex+ey))]
  · simp only [Matrix.sub_apply,shift_entry,ite_true]
    change ‖sg (u i ^^ w (i+ex)) - sg (w i ^^ u (i+ey))‖^2 =
      4 * (if (u i ^^ w (i+ex)) = (w i ^^ u (i+ey)) then 0 else 1 : ℝ)
    generalize (u i ^^ w (i+ex)) = a
    generalize (w i ^^ u (i+ey)) = b
    cases a <;> cases b <;> norm_num [sg, show (-1:ℂ)-1 = -2 by ring, show (1:ℂ)- -1 = 2 by ring]
  · intro j _ hn
    simp [shift_entry,hn]
  simp

end FluxBound

namespace FluxBound
open Real MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a b : ι → ℂ} {X Y U : Op ι} {x y p : ℝ}

theorem commute_eval (h : Commute X (diagonal a)) {f : ι → ℂ}
    (hf : ∀ i j, a i = a j → f i = f j) : Commute X (diagonal f) := by
  rw [Commute,SemiconjBy]
  ext i j
  have hh := congrArg (fun M : Op ι => M i j) h.eq
  simp only [diagonal_mul,mul_diagonal] at hh
  rw [mul_diagonal,diagonal_mul,mul_comm]
  by_cases hn : X i j = 0
  · simp [hn]
  rw [mul_comm] at hh
  rw [hf _ _ (mul_right_cancel₀ hn hh).symm]

theorem diag_exact (hp : 0 < p) (hd : ∀ i, Domain (x^2) p (sqn a i))
    (hx : X ∈ unitary (Op ι)) (hm : Commute X (diagonal a)) :
    logP p x (diagonal a) X = logP p x (diagonal a) 1 := by
  rw [reference_log hp hd]
  let F := rd (fun i => lo (x^2) p (sqn a i))
  have hc : Commute X F :=
    commute_eval hm fun i j e => by simp only [sqn,e]
  have hq : dress (star (diagonal (twist a) * X)) F = F := by
    rw [star_mul,dress_chain]
    have ht := twist_flat hd (fun i => lo (x^2) p (sqn a i))
    rw [mul_one] at ht
    rw [ht,dress,star_star,mul_assoc, hc.symm.eq,← mul_assoc,hx.1,one_mul]
  have hu := (unitary _).mul_mem (diag_unit (twist_norm hd)) hx
  refine av_factor (norm_ratio_lt hd hu) (top_inv hd) (fun _ _ => pen_pd hp _) ?_
  intro z hz
  have he := diagonal_factor hd hx hz
  dsimp only at he
  unfold F at hq
  rwa [hq,sub_self,add_zero] at he

omit [DecidableEq ι] in
theorem comm2_zero (X Y : Op ι) : comm2 X Y = 0 ↔ Commute X Y := by
  constructor
  · intro h
    rw [comm2,hs_entries] at h
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
      fun _ _ => sq_nonneg _)).mp h
    rw [Commute,SemiconjBy,← sub_eq_zero]
    ext i j
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (ht i (Finset.mem_univ _)) j (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  intro h
  simp [comm2,h.eq,hs_entries]

theorem flat_exact [Nonempty ι] (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι))
    (ht : |x| + |y| < 1) (hc : Commute X Y) :
    twistEnergy X Y x y = twistEnergy (1 : Op ι) 1 x y := by
  obtain ⟨A,hA,a,ha,h,he⟩ := vertical_reduce hX hY
  have hm := (comm2_zero A (diagonal a)).mp (he.symm.trans ((comm2_zero X Y).mpr hc))
  rw [← energy_abs X Y,← energy_abs (1 : Op ι) 1 x y]
  apply mul_left_cancel₀ pi_pos.ne'
  rw [← (dav_integral X Y _ _).2,← (dav_integral (1 : Op ι) 1 _ _).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t h₀
  have hp : 0 < t^2 := pow_pos h₀ _
  rw [dav_eq _ _ _ _ h₀,dav_eq _ _ _ _ h₀,h,← flat_log hp _ _ ha,dlog_diag,dlog_diag]
  congr 1
  apply av_congr
  intro w hw
  exact diag_exact hp (vertical_domain ha hw (abs_nonneg _) (abs_nonneg _) ht hp.le)
    hA (commute_eval hm fun i j e => by simp only [vert,e])

end FluxBound

end FluxCost

end Kitaev
