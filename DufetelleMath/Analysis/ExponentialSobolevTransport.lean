import Foundations.Analysis.PlanarWeakRootChain
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Sobolev transport under exponentiation of the second planar coordinate. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2300000

open LSV (smoothCompactTests smoothTestDerivative HasWeakDirectionalDerivative
  memLp_of_integrable_abs_rpow)

namespace DufetelleMath.Analysis
noncomputable section

private theorem local_test_integrable (p : ℝ × ℝ → ℝ) (hp : LocallyIntegrable p volume)
    (φ : smoothCompactTests) : Integrable (fun z => p z * φ z) volume := by
  simpa only [smul_eq_mul] using
    hp.integrable_smul_right_of_hasCompactSupport φ.property.1.continuous φ.property.2

private theorem smooth_slice_derivative_x (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun s => F (s, y)) (fderiv ℝ F (x, y) (1, 0)) x :=
  ((hF.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem smooth_slice_derivative_y (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun s => F (x, s)) (fderiv ℝ F (x, y) (0, 1)) y :=
  ((hF.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))


/-- Jacobian for signed Bochner integrals on each factor fibre. -/
private theorem exp_substitution
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (F : α×ℝ→ℝ) (hF : Measurable F) (hz : ∀ a y, y ≤ 0 → F (a,y) = 0) :
    let G := fun z : α×ℝ => Real.exp z.2 * F (z.1, Real.exp z.2)
    (Integrable F (μ.prod volume) ↔ Integrable G (μ.prod volume)) ∧
      (∀ _ : Integrable F (μ.prod volume),
        (∫ z, F z ∂μ.prod volume) = (∫ z, G z ∂μ.prod volume)) := by
  intro G
  have hG : Measurable G := measurable_snd.exp.mul (hF.comp (measurable_fst.prodMk measurable_snd.exp))
  have h0 (a : α) : (Ioi (0 : ℝ)).indicator (fun y => F (a,y)) = fun y => F (a,y) := by
    funext y
    by_cases h : 0 < y
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from h), hz a y (le_of_not_gt h)]
  have he (a : α) : Integrable (fun y => F (a,y)) ↔ Integrable (fun y => G (a,y)) := by
    have hh := integrable_comp_exp (fun y => F (a,y))
    rw [← integrable_indicator_iff measurableSet_Ioi, h0 a] at hh
    exact hh.symm
  have hI (a : α) : (∫ y,F (a,y)) = ∫ y,G (a,y) := by
    have hh := integral_comp_exp (fun y => F (a,y))
    rw [← integral_indicator measurableSet_Ioi, h0 a] at hh
    exact hh.symm
  have hN (a : α) : (∫ y,‖F (a,y)‖) = ∫ y,‖G (a,y)‖ := by
    have hh := integral_comp_exp (fun y => ‖F (a,y)‖)
    have h' : (Ioi (0 : ℝ)).indicator (fun y => ‖F (a,y)‖) = fun y => ‖F (a,y)‖ := by
      funext y
      by_cases h : 0 < y
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from h), hz a y (le_of_not_gt h), norm_zero]
    rw [← integral_indicator measurableSet_Ioi, h'] at hh
    simpa only [smul_eq_mul, G, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using hh.symm
  refine ⟨?_,?_⟩
  · rw [integrable_prod_iff hF.aestronglyMeasurable, integrable_prod_iff hG.aestronglyMeasurable,
      funext hN]
    exact and_congr_left (fun _ => eventually_congr (Eventually.of_forall he))
  · intro hi
    have hg : Integrable G (μ.prod volume) := by
      apply (integrable_prod_iff hG.aestronglyMeasurable).2
      obtain ⟨hx,hy⟩ := (integrable_prod_iff hF.aestronglyMeasurable).1 hi
      exact ⟨hx.mono (fun a ha => (he a).1 ha),hy.congr (ae_of_all _ hN)⟩
    rw [integral_prod F hi, integral_prod G hg]
    exact integral_congr_ae (ae_of_all _ hI)

/-- The isometry of a root under the positive exponential factor map. -/
def expRoot {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (z : α×ℝ) : ℝ :=
  if 0 < z.2 then z.2^(-(1/r))*f (z.1, Real.log z.2) else 0

theorem expRoot_measurable
    {α : Type*} [MeasurableSpace α] (r : ℝ) (f : α×ℝ→ℝ) (hf : Measurable f) :
    Measurable (expRoot r f) :=
  (measurable_snd.pow_const _ |>.mul (hf.comp (measurable_fst.prodMk measurable_snd.log))).piecewise
    (measurableSet_Ioi.preimage measurable_snd) measurable_const

theorem expRoot_nonpos {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (a : α) (y : ℝ)
    (hy : y ≤ 0) : expRoot r f (a,y) = 0 := ite_eq_right (not_lt.mpr hy)

private theorem expRoot_eval_exp {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (z : α×ℝ) :
    expRoot r f (z.1,Real.exp z.2) = Real.exp (-(1/r)*z.2)*f z := by
  rw [expRoot, ite_eq_left (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm z.2]

theorem expRoot_lp
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (r : ℝ) (hr : 0 < r) (f : α×ℝ→ℝ) (hm : Measurable f)
    (hi : MemLp f (ENNReal.ofReal r) (μ.prod volume)) :
    MemLp (expRoot r f) (ENNReal.ofReal r) (μ.prod volume) := by
  have ht := expRoot_measurable r f hm
  let F := fun z => |expRoot r f z|^r
  have hF : Measurable F := by
    simpa only [F,Function.comp_apply,Real.norm_eq_abs] using (measurable_norm.comp ht).pow_const r
  have h0 (a : α) (y : ℝ) (hy : y ≤ 0) : F (a,y) = 0 := by
    simp only [F,expRoot_nonpos _ _ _ _ hy,abs_zero,Real.zero_rpow hr.ne']
  apply memLp_of_integrable_abs_rpow _ r hr ht.aestronglyMeasurable
  apply (exp_substitution μ F hF h0).1.2
  have hpow : Integrable (fun z => |f z| ^ r) (μ.prod volume) := by
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using
      hi.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  refine hpow.congr (ae_of_all _ (fun z => ?_))
  change |f z|^r = Real.exp z.2 * |expRoot r f (z.1,Real.exp z.2)|^r
  rw [expRoot_eval_exp, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, ← mul_assoc, ← Real.exp_add]
  rw [show z.2 + -(1/r)*z.2*r = 0 by field_simp [hr.ne']; ring, Real.exp_zero,one_mul]

private def planarExp (z : ℝ×ℝ) : ℝ×ℝ := (z.1,Real.exp z.2)

private theorem planarExp_smooth : ContDiff ℝ ∞ planarExp :=
  contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)

private def expTest (φ : smoothCompactTests) (a : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hφ : ∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) : smoothCompactTests := by
  let ψ := fun z : ℝ×ℝ => Real.exp (a*z.2)*φ (planarExp z)
  have hc : ContDiff ℝ ∞ ψ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
      (φ.property.1.comp planarExp_smooth)
  refine ⟨ψ,hc,?_⟩
  obtain ⟨B,hB,hbounded⟩ := φ.property.2.isBounded.exists_pos_norm_lt
  let R := B+|Real.log ε|+|Real.log B|
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ×ℝ) R)
  ·
    intro z hz
    by_contra hn
    have hne : φ (planarExp z) ≠ 0 := by
      intro hh
      exact hn (by simp only [ψ,hh,mul_zero])
    have h1 := hbounded _ (subset_tsupport _ hne)
    have hx : |z.1| < B := by
      have hx := norm_fst_le (planarExp z)
      rw [planarExp,Prod.fst,Real.norm_eq_abs] at hx
      exact hx.trans_lt h1
    have hy : Real.exp z.2 < B := by
      have hh := (norm_snd_le (planarExp z)).trans_lt h1
      simpa only [planarExp,Real.norm_of_nonneg (Real.exp_pos _).le] using hh
    have hmin : ε ≤ Real.exp z.2 := le_of_not_gt (fun hl => hne (hφ _ hl))
    have hu := Real.log_le_log (Real.exp_pos z.2) hy.le
    have hl := Real.log_le_log hε hmin
    rw [Real.log_exp] at hu hl
    have hy' : |z.2| ≤ R := by
      rw [abs_le]
      constructor <;> dsimp [R] <;> linarith [le_abs_self (Real.log B),neg_abs_le (Real.log ε),
        abs_nonneg (Real.log B),abs_nonneg (Real.log ε)]
    apply hz
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨hx.le.trans (by dsimp [R]; linarith [abs_nonneg (Real.log ε),abs_nonneg (Real.log B)]),hy'⟩

private theorem expTest_dx (φ : smoothCompactTests) (a ε : ℝ) (hε : 0 < ε)
    (hφ : ∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) (z : ℝ×ℝ) :
    smoothTestDerivative (1,0) (expTest φ a ε hε hφ) z =
      Real.exp (a*z.2)*smoothTestDerivative (1,0) φ (planarExp z) := by
  let ψ := expTest φ a ε hε hφ
  exact (smooth_slice_derivative_x ψ ψ.property.1 z.1 z.2).unique
    ((hasDerivAt_const z.1 (Real.exp (a*z.2))).mul
      (smooth_slice_derivative_x φ φ.property.1 z.1 (Real.exp z.2))) |>.trans (by
        change 0*φ (planarExp z)+_ = _
        rw [zero_mul,zero_add]
        rfl)

private theorem expTest_dy (φ : smoothCompactTests) (a ε : ℝ) (hε : 0 < ε)
    (hφ : ∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) (z : ℝ×ℝ) :
    smoothTestDerivative (0,1) (expTest φ a ε hε hφ) z =
      a*expTest φ a ε hε hφ z+
        Real.exp ((a+1)*z.2)*smoothTestDerivative (0,1) φ (planarExp z) := by
  let ψ := expTest φ a ε hε hφ
  have ha := ((hasDerivAt_id z.2).const_mul a).exp
  have hb := (smooth_slice_derivative_y φ φ.property.1 z.1 (Real.exp z.2)).comp z.2 (Real.hasDerivAt_exp z.2)
  have hd := (smooth_slice_derivative_y ψ ψ.property.1 z.1 z.2).unique (ha.mul hb)
  change fderiv ℝ (ψ : ℝ×ℝ→ℝ) (z.1,z.2) (0,1) =
    a*(Real.exp (a*z.2)*φ (planarExp z))+
      Real.exp ((a+1)*z.2)*smoothTestDerivative (0,1) φ (planarExp z)
  rw [hd, add_mul,one_mul,Real.exp_add]
  simp only [id_eq,planarExp,smoothTestDerivative, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private theorem transport_test_eq (r : ℝ) (f : ℝ×ℝ→ℝ) (hf : Measurable f)
    (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ)
    (hi : Integrable (fun z => expRoot r f z*φ z)) :
    (∫ z,expRoot r f z*φ z) =
      ∫ z, f z*(Real.exp ((1-1/r)*z.2)*φ (planarExp z)) := by
  let F := fun z => expRoot r f z*φ z
  have hF : Measurable F := (expRoot_measurable r f hf).mul hφ
  have hz (x y : ℝ) (hy : y ≤ 0) : F (x,y) = 0 := by
    simp only [F,expRoot_nonpos _ _ _ _ hy,zero_mul]
  have hh := (exp_substitution volume F hF hz).2 (by simpa only [← Measure.volume_eq_prod] using hi)
  have he : (∫ z, F z) = ∫ z, Real.exp z.2*F (planarExp z) := by
    simpa only [planarExp,← Measure.volume_eq_prod] using hh
  change (∫ z,F z) = _
  rw [he]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change Real.exp z.2*(expRoot r f (planarExp z)*φ (planarExp z)) =
    f z*(Real.exp ((1-1/r)*z.2)*φ (planarExp z))
  rw [planarExp, expRoot_eval_exp, show (1-1/r)*z.2 = z.2+(-(1/r)*z.2) by ring, Real.exp_add]
  ring


def logPhysicalRootY (r : ℝ) (h Y : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  Real.exp (-z.2)*(Y z-(1/r)*h z)

private theorem expRoot_interior_ibp (r : ℝ) (h X Y : ℝ×ℝ→ℝ)
    (hh : Measurable h) (hX : Measurable X) (hY : Measurable Y)
    (hwX : HasWeakDirectionalDerivative h X (1,0))
    (hwY : HasWeakDirectionalDerivative h Y (0,1))
    (hH : LocallyIntegrable (expRoot r h) volume)
    (hGX : LocallyIntegrable (expRoot r X) volume)
    (hGY : LocallyIntegrable (expRoot r (logPhysicalRootY r h Y)) volume)
    (φ : smoothCompactTests) (ε : ℝ) (hε : 0 < ε)
    (hφ : ∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) :
    (∫ z,expRoot r X z*φ z) = -(∫ z,expRoot r h z*smoothTestDerivative (1,0) φ z) ∧
      (∫ z,expRoot r (logPhysicalRootY r h Y) z*φ z) =
        -(∫ z,expRoot r h z*smoothTestDerivative (0,1) φ z) := by
  let testX := expTest φ (1-1/r) ε hε hφ
  let testY := expTest φ (-(1/r)) ε hε hφ
  have hxi := local_test_integrable _ hGX φ
  have hyi := local_test_integrable _ hGY φ
  have hn : Measurable (logPhysicalRootY r h Y) :=
    (by fun_prop : Measurable (fun z : ℝ×ℝ => Real.exp (-z.2))).mul
      (hY.sub (measurable_const.mul hh))
  have hder (v : ℝ×ℝ) : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hdi (v : ℝ×ℝ) : Integrable (fun z => expRoot r h z*smoothTestDerivative v φ z) :=
    local_test_integrable _ hH ⟨smoothTestDerivative v φ, hder v, φ.property.2.fderiv_apply ℝ v⟩
  have he (z : ℝ×ℝ) (a : ℝ) :
      expTest φ a ε hε hφ z = Real.exp (a*z.2)*φ (planarExp z) := rfl
  constructor
  · rw [transport_test_eq r X hX φ φ.property.1.continuous.measurable hxi,
      transport_test_eq r h hh _ (hder _).continuous.measurable (hdi (1,0))]
    have h := hwX.2.2 testX
    simp only [testX,he,expTest_dx] at h
    exact h
  · rw [transport_test_eq r (logPhysicalRootY r h Y) hn φ φ.property.1.continuous.measurable hyi,
      transport_test_eq r h hh _ (hder _).continuous.measurable (hdi (0,1))]
    have h1 (z : ℝ×ℝ) : logPhysicalRootY r h Y z*(Real.exp ((1-1/r)*z.2)*φ (planarExp z)) =
        Y z*testY z + (-(1/r))*(h z*testY z) := by
      change Real.exp (-z.2)*(Y z-(1/r)*h z)*(Real.exp ((1-1/r)*z.2)*φ (planarExp z)) = _
      rw [show (1-1/r)*z.2 = z.2+(-(1/r)*z.2) by ring, Real.exp_add, he]
      have h := Real.exp_neg z.2
      rw [h]
      field_simp [Real.exp_ne_zero z.2]
      ring
    have h2 (z : ℝ×ℝ) : h z*smoothTestDerivative (0,1) testY z =
        -(1/r)*(h z*testY z) + h z*(Real.exp ((1-1/r)*z.2)*smoothTestDerivative (0,1) φ (planarExp z)) := by
      dsimp only [testY]
      rw [expTest_dy]
      have h : -(1/r)+1 = 1-1/r := by ring
      rw [h]
      ring
    have hI₀ := local_test_integrable Y hwY.2.1 testY
    have hI₁ := (local_test_integrable h hwY.1 testY).const_mul (-(1/r))
    have hIt := hdi (0,1)
    have hFt : Integrable (fun z => h z*(Real.exp ((1-1/r)*z.2)*smoothTestDerivative (0,1) φ (planarExp z))) := by
      let F := fun z => expRoot r h z*smoothTestDerivative (0,1) φ z
      have hF : Measurable F := (expRoot_measurable r h hh).mul (hder _).continuous.measurable
      have hz (x y : ℝ) (hy : y ≤ 0) : F (x,y) = 0 := by
        simp only [F,expRoot_nonpos _ _ _ _ hy,zero_mul]
      have hI := (exp_substitution volume F hF hz).1.1
        (by simpa only [← Measure.volume_eq_prod] using hIt)
      have hI' : Integrable (fun z : ℝ×ℝ => Real.exp z.2*F (z.1,Real.exp z.2)) volume := by
        simpa only [← Measure.volume_eq_prod] using hI
      refine hI'.congr ?_
      apply ae_of_all
      intro z
      dsimp only [F,planarExp]
      rw [expRoot_eval_exp, show (1-1/r)*z.2 = z.2+(-(1/r)*z.2) by ring,Real.exp_add]
      ring
    have heq := hwY.2.2 testY
    simp_rw [h1]
    rw [integral_add hI₀ hI₁]
    simp_rw [h2] at heq
    rw [integral_add hI₁ hFt] at heq
    linarith

private def boundaryCutoff (n : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*y-1)

private theorem boundaryCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (boundaryCutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem boundaryCutoff_deriv_continuous (n : ℕ) :
    Continuous (deriv (boundaryCutoff n)) := by
  have hs : ContDiff ℝ ((∞ : ℕ∞ω)+1) (boundaryCutoff n) := by
    simpa using boundaryCutoff_smooth n
  exact hs.deriv'.continuous

private theorem boundaryCutoff_derivative (n : ℕ) (y : ℝ) :
    deriv (boundaryCutoff n) y = ((n:ℝ)+1)*deriv Real.smoothTransition (((n:ℝ)+1)*y-1) := by
  have ha := ((hasDerivAt_id y).const_mul ((n:ℝ)+1)).sub_const 1
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (hc.differentiable (by simp) _).hasDerivAt.comp y ha
  have hh := h.deriv
  change deriv (boundaryCutoff n) y = _ at hh
  simpa only [id_eq,mul_one,one_mul,mul_comm] using hh

private theorem transition_deriv_zero (x : ℝ) (hx : x < 0 ∨ 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx|hx
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds hx).mono (fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy))
    rw [he.deriv_eq,deriv_const]
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds hx).mono (fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy))
    rw [he.deriv_eq,deriv_const]

private theorem boundaryCutoff_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (y : ℝ), 0 < y →
      |deriv (boundaryCutoff n) y| ≤ B/y := by
  have hs : ContDiff ℝ ((∞ : ℕ∞ω)+1) Real.smoothTransition := by
    simpa using (Real.smoothTransition.contDiff (n := ⊤))
  have hc : Continuous (deriv Real.smoothTransition) := hs.deriv'.continuous
  have hk : HasCompactSupport (deriv Real.smoothTransition) := by
    apply HasCompactSupport.intro isCompact_Icc
    intro x hx
    apply transition_deriv_zero
    by_contra hn
    apply hx
    push Not at hn
    exact hn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  refine ⟨2*|C|,by positivity,?_⟩
  intro n y hy
  rw [boundaryCutoff_derivative]
  by_cases h : 1 < ((n:ℝ)+1)*y-1
  · rw [transition_deriv_zero _ (Or.inr h),mul_zero,abs_zero]
    positivity
  · have hx : ((n:ℝ)+1)*y ≤ 2 := by linarith
    have hu : 0 ≤ (n:ℝ)+1 := by positivity
    rw [abs_mul,abs_of_nonneg hu,le_div_iff₀ hy]
    have hb : |deriv Real.smoothTransition (((n:ℝ)+1)*y-1)| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC (((n:ℝ)+1)*y-1)
    calc
      _ = (((n:ℝ)+1)*y)*|deriv Real.smoothTransition (((n:ℝ)+1)*y-1)| := by ring
      _ ≤ 2*|C| := mul_le_mul hx (hb.trans (le_abs_self C))
        (abs_nonneg _) (by norm_num)

private theorem boundaryCutoff_eventually_one (y : ℝ) (hy : 0 < y) :
    ∀ᶠ n : ℕ in atTop, boundaryCutoff n y = 1 ∧ deriv (boundaryCutoff n) y = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/y)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnr : (N:ℝ) ≤ n := by exact_mod_cast hn
  have ht := (div_lt_iff₀ hy).1 (hN.trans_le hnr)
  have he : 1 < ((n:ℝ)+1)*y-1 := by nlinarith
  exact ⟨Real.smoothTransition.one_of_one_le he.le, by
    rw [boundaryCutoff_derivative,transition_deriv_zero _ (Or.inr he),mul_zero]⟩

private def boundaryTest (n : ℕ) (φ : smoothCompactTests) : smoothCompactTests :=
  ⟨fun z => boundaryCutoff n z.2*φ z,
    ((boundaryCutoff_smooth n).comp contDiff_snd).mul φ.property.1,φ.property.2.mul_left⟩

private theorem boundaryTest_zero (n : ℕ) (φ : smoothCompactTests)
    (z : ℝ×ℝ) (hz : z.2 < 1/((n:ℝ)+1)) : boundaryTest n φ z = 0 := by
  change Real.smoothTransition (((n:ℝ)+1)*z.2-1)*φ z = 0
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hh := (lt_div_iff₀ hn).1 hz
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

private theorem boundaryTest_deriv (n : ℕ) (φ : smoothCompactTests) (z v : ℝ×ℝ) :
    smoothTestDerivative v (boundaryTest n φ) z =
      boundaryCutoff n z.2*smoothTestDerivative v φ z +
        deriv (boundaryCutoff n) z.2*v.2*φ z := by
  have h₁ := ((boundaryCutoff_smooth n).differentiable (by simp) z.2).hasDerivAt
  have hd := h₁.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hφ := (φ.property.1.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ ((boundaryCutoff n ∘ Prod.snd)*(φ : ℝ×ℝ→ℝ)) z v = _
  rw [(hd.mul hφ).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change boundaryCutoff n z.2*fderiv ℝ (φ : ℝ×ℝ→ℝ) z v+
      φ z*(deriv (boundaryCutoff n) z.2*v.2) =
    boundaryCutoff n z.2*fderiv ℝ (φ : ℝ×ℝ→ℝ) z v+
      deriv (boundaryCutoff n) z.2*v.2*φ z
  ring

private theorem integral_cutoff_tendsto (f : ℝ×ℝ→ℝ) (hi : Integrable f)
    (hz : ∀ z, z.2 ≤ 0 → f z = 0) :
    Tendsto (fun n => ∫ z,boundaryCutoff n z.2*f z) atTop (𝓝 (∫ z,f z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun z => ‖f z‖)
  · exact Eventually.of_forall (fun n => ((boundaryCutoff_smooth n).continuous.measurable.comp
      measurable_snd).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  · exact Eventually.of_forall (fun n => ae_of_all _ (fun z => by
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ boundaryCutoff n z.2 from Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)))
  · exact hi.norm
  · apply ae_of_all
    intro z
    apply tendsto_const_nhds.congr'
    by_cases h : 0 < z.2
    · filter_upwards [boundaryCutoff_eventually_one z.2 h] with n hn
      simp only [hn.1,one_mul]
    · simp only [hz z (le_of_not_gt h),mul_zero]
      exact Eventually.of_forall (fun _ => rfl)

private theorem integral_cutoff_boundary_tendsto (f : ℝ×ℝ→ℝ)
    (hf : Measurable f) (hi : Integrable (fun z => f z/z.2))
    (hz : ∀ z, z.2 ≤ 0 → f z = 0) :
    Tendsto (fun n => ∫ z,deriv (boundaryCutoff n) z.2*f z) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := boundaryCutoff_bound
  rw [← integral_zero (α := ℝ×ℝ) (μ := volume) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun z => B*‖f z/z.2‖)
  · exact Eventually.of_forall (fun n => (((boundaryCutoff_deriv_continuous n).measurable.comp
      measurable_snd).mul hf).aestronglyMeasurable)
  · exact Eventually.of_forall (fun n => ae_of_all _ (fun z => by
      by_cases h : 0 < z.2
      · rw [norm_mul,Real.norm_eq_abs (deriv _ _),norm_div,Real.norm_of_nonneg h.le]
        calc
          _ ≤ (B/z.2)*‖f z‖ := mul_le_mul_of_nonneg_right (hb n z.2 h) (norm_nonneg _)
          _ = _ := by ring
      · simp only [hz z (le_of_not_gt h),mul_zero,zero_div,norm_zero,le_rfl]))
  · exact hi.norm.const_mul B
  · apply ae_of_all
    intro z
    apply tendsto_const_nhds.congr'
    by_cases h : 0 < z.2
    · filter_upwards [boundaryCutoff_eventually_one z.2 h] with n hn
      simp only [hn.2,zero_mul]
    · simp only [hz z (le_of_not_gt h),mul_zero]
      exact Eventually.of_forall (fun _ => rfl)

/-- The extension by zero has no boundary measure, since H/y is locally
integrable and dominates the differentiated cutoff on its transition strip. -/
theorem extend_positive_weak_derivative
    (H G : ℝ×ℝ→ℝ) (hm : Measurable H)
    (hH : LocallyIntegrable H volume) (hG : LocallyIntegrable G volume)
    (hBorder : LocallyIntegrable (fun z => H z/z.2) volume)
    (h0 : ∀ z, z.2 ≤ 0 → H z = 0) (hG0 : ∀ z, z.2 ≤ 0 → G z = 0)
    (v : ℝ×ℝ) (hw : ∀ (φ : smoothCompactTests) (ε : ℝ), 0 < ε →
      (∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) →
      (∫ z,G z*φ z) = -(∫ z,H z*smoothTestDerivative v φ z)) :
    HasWeakDirectionalDerivative H G v := by
  refine ⟨hH, hG, ?_⟩
  intro φ
  have lhs := integral_cutoff_tendsto (fun z => G z*φ z)
    (local_test_integrable G hG φ) (fun z hz => by rw [hG0 z hz,zero_mul])
  let φ' : smoothCompactTests := ⟨smoothTestDerivative v φ,
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const,φ.property.2.fderiv_apply ℝ v⟩
  let f := fun z => H z*φ z
  have hfi : Integrable (fun z => f z/z.2) := by
    convert local_test_integrable _ hBorder φ using 1
    ext z
    dsimp [f]
    ring
  have href : ∀ z, z.2 ≤ 0 → f z = 0 := fun z hz => by simp only [f,h0 z hz,zero_mul]
  have hbr := integral_cutoff_boundary_tendsto f (hm.mul φ.property.1.continuous.measurable) hfi href
  have hint := local_test_integrable H hH φ'
  have rhs := integral_cutoff_tendsto (fun z => H z*φ' z) hint
    (fun z hz => by rw [h0 z hz,zero_mul])
  have heq (n : ℕ) : (∫ z,boundaryCutoff n z.2*(G z*φ z)) =
      -((∫ z,boundaryCutoff n z.2*(H z*φ' z)) +
        (∫ z,deriv (boundaryCutoff n) z.2*f z)*v.2) := by
    have h := hw (boundaryTest n φ) (1/((n:ℝ)+1)) (by positivity) (boundaryTest_zero n φ)
    have h' (z : ℝ×ℝ) : H z*smoothTestDerivative v (boundaryTest n φ) z =
        boundaryCutoff n z.2*(H z*φ' z)+(deriv (boundaryCutoff n) z.2*f z)*v.2 := by
      rw [boundaryTest_deriv]
      change _ = boundaryCutoff n z.2*(H z*smoothTestDerivative v φ z)+
        (deriv (boundaryCutoff n) z.2*(H z*φ z))*v.2
      ring
    have hi₀ : Integrable (fun z => boundaryCutoff n z.2*(H z*φ' z)) :=
      hint.bdd_mul ((boundaryCutoff_smooth n).continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (c := 1) (ae_of_all _ (fun z => by
          rw [Real.norm_of_nonneg (show 0 ≤ boundaryCutoff n z.2 from Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _))
    have hi₁ : Integrable (fun z => deriv (boundaryCutoff n) z.2*f z) := by
      obtain ⟨B,hB,hb⟩ := boundaryCutoff_bound
      apply (hfi.norm.const_mul B).mono'
        (((boundaryCutoff_deriv_continuous n).measurable.comp measurable_snd).mul
          (hm.mul φ.property.1.continuous.measurable)).aestronglyMeasurable
      apply ae_of_all
      intro z
      change ‖deriv (boundaryCutoff n) z.2*f z‖ ≤ B*‖f z/z.2‖
      by_cases h : 0 < z.2
      · rw [norm_mul,Real.norm_eq_abs (deriv _ _),norm_div,Real.norm_of_nonneg h.le]
        calc
          _ ≤ (B/z.2)*‖f z‖ := mul_le_mul_of_nonneg_right (hb n z.2 h) (norm_nonneg _)
          _ = _ := by ring
      · simp only [href z (le_of_not_gt h),mul_zero,zero_div,norm_zero,le_rfl]
    simp_rw [h'] at h
    rw [integral_add hi₀ (hi₁.mul_const _),integral_mul_const] at h
    convert h using 2
    funext z
    change _ = G z*(boundaryCutoff n z.2*φ z)
    ring
  have hlim := (rhs.add (hbr.mul_const v.2)).neg
  have hlim' := hlim.congr' (Eventually.of_forall (fun n => (heq n).symm))
  simpa only [zero_mul,add_zero] using tendsto_nhds_unique lhs hlim'

/-- The exponential coordinate carries both weak spatial derivatives
of a root to the physical half-plane. Local integrability and the
boundary weight H/y allow the same identities after extension by zero. -/
theorem exp_root_weak_derivatives (r : ℝ) (h X Y : ℝ×ℝ→ℝ)
    (hh : Measurable h) (hX : Measurable X) (hY : Measurable Y)
    (hwX : HasWeakDirectionalDerivative h X (1,0))
    (hwY : HasWeakDirectionalDerivative h Y (0,1))
    (hH : LocallyIntegrable (expRoot r h) volume)
    (hGX : LocallyIntegrable (expRoot r X) volume)
    (hGY : LocallyIntegrable (expRoot r (logPhysicalRootY r h Y)) volume)
    (hBorder : LocallyIntegrable (fun z => expRoot r h z/z.2) volume) :
    HasWeakDirectionalDerivative (expRoot r h) (expRoot r X) (1,0) ∧
      HasWeakDirectionalDerivative (expRoot r h) (expRoot r (logPhysicalRootY r h Y)) (0,1) := by
  have hHm := expRoot_measurable r h hh
  have hz (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) (hz : z.2 ≤ 0) : expRoot r f z = 0 :=
    expRoot_nonpos _ _ _ _ hz
  have hw := expRoot_interior_ibp r h X Y hh hX hY hwX hwY hH hGX hGY
  exact ⟨extend_positive_weak_derivative _ _ hHm hH hGX hBorder
    (hz h) (hz X) (1,0) (fun φ ε hε hφ => (hw φ ε hε hφ).1),
    extend_positive_weak_derivative _ _ hHm hH hGY hBorder
      (hz h) (hz (logPhysicalRootY r h Y)) (0,1) (fun φ ε hε hφ => (hw φ ε hε hφ).2)⟩

end
end DufetelleMath.Analysis
