import LSV.Heston.Limits.LogarithmicRegularity
import LSV.Heston.Limits.CalibratedFluxes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import LSV.SmoothDivergence
import LSV.LocalWeakComposition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import LSV.Heston.Model.PhysicalDensity
import LSV.SpaceTimeInverseRootChain
import LSV.RootTimeBudgets

/-! Global Sobolev transport under the exponential factor coordinate. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option maxHeartbeats 2300000
set_option autoImplicit false
namespace LSV.Heston
noncomputable section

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
private def expRoot {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (z : α×ℝ) : ℝ :=
  if 0 < z.2 then z.2^(-(1/r))*f (z.1, Real.log z.2) else 0

private theorem expRoot_measurable
    {α : Type*} [MeasurableSpace α] (r : ℝ) (f : α×ℝ→ℝ) (hf : Measurable f) :
    Measurable (expRoot r f) :=
  (measurable_snd.pow_const _ |>.mul (hf.comp (measurable_fst.prodMk measurable_snd.log))).piecewise
    (measurableSet_Ioi.preimage measurable_snd) measurable_const

private theorem expRoot_nonpos {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (a : α) (y : ℝ)
    (hy : y ≤ 0) : expRoot r f (a,y) = 0 := ite_eq_right (not_lt.mpr hy)

private theorem expRoot_eval_exp {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (z : α×ℝ) :
    expRoot r f (z.1,Real.exp z.2) = Real.exp (-(1/r)*z.2)*f z := by
  rw [expRoot, ite_eq_left (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm z.2]

private theorem expRoot_lp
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
  refine (integrable_abs_rpow_of_memLp hr hi).congr (ae_of_all _ (fun z => ?_))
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
  change partialY (ψ : ℝ×ℝ→ℝ) (z.1,z.2) =
    a*(Real.exp (a*z.2)*φ (planarExp z))+
      Real.exp ((a+1)*z.2)*partialY φ (planarExp z)
  rw [hd, add_mul,one_mul,Real.exp_add]
  simp only [id_eq,planarExp,Prod.fst]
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

private theorem lpr_test_integrable (r : ℝ) (hr : 1 < r) {f : ℝ×ℝ→ℝ}
    (hf : MemLp f (ENNReal.ofReal r) volume) {φ : ℝ×ℝ→ℝ}
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (fun z => f z*φ z) := by
  have hloc := locallyIntegrable_of_abs_rpow f r hr.le hf.aestronglyMeasurable
    (integrable_abs_rpow_of_memLp (lt_trans zero_lt_one hr) hf)
  exact local_test_integrable f hloc ⟨φ,hc,hk⟩

private def logPhysicalRootY (r : ℝ) (h Y : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  Real.exp (-z.2)*(Y z-(1/r)*h z)

private theorem expRoot_interior_ibp (r : ℝ) (hr : 1 < r) (h X Y : ℝ×ℝ→ℝ)
    (hh : Measurable h) (hX : Measurable X) (hY : Measurable Y)
    (hwX : HasWeakDirectionalDerivative h X (1,0))
    (hwY : HasWeakDirectionalDerivative h Y (0,1))
    (hH : MemLp (expRoot r h) (ENNReal.ofReal r) volume)
    (hGX : MemLp (expRoot r X) (ENNReal.ofReal r) volume)
    (hGY : MemLp (expRoot r (logPhysicalRootY r h Y)) (ENNReal.ofReal r) volume)
    (φ : smoothCompactTests) (ε : ℝ) (hε : 0 < ε)
    (hφ : ∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) :
    (∫ z,expRoot r X z*φ z) = -(∫ z,expRoot r h z*smoothTestDerivative (1,0) φ z) ∧
      (∫ z,expRoot r (logPhysicalRootY r h Y) z*φ z) =
        -(∫ z,expRoot r h z*smoothTestDerivative (0,1) φ z) := by
  let testX := expTest φ (1-1/r) ε hε hφ
  let testY := expTest φ (-(1/r)) ε hε hφ
  have hxi := lpr_test_integrable r hr hGX φ.property.1 φ.property.2
  have hyi := lpr_test_integrable r hr hGY φ.property.1 φ.property.2
  have hn : Measurable (logPhysicalRootY r h Y) :=
    (by fun_prop : Measurable (fun z : ℝ×ℝ => Real.exp (-z.2))).mul
      (hY.sub (measurable_const.mul hh))
  have hder (v : ℝ×ℝ) : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hdi (v : ℝ×ℝ) : Integrable (fun z => expRoot r h z*smoothTestDerivative v φ z) :=
    lpr_test_integrable r hr hH (hder v) (φ.property.2.fderiv_apply ℝ v)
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
    have hIt := lpr_test_integrable r hr hH (hder (0,1)) (φ.property.2.fderiv_apply ℝ (0,1))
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
private theorem extend_positive_weak_derivative (r : ℝ) (hr : 1 < r)
    (H G : ℝ×ℝ→ℝ) (hm : Measurable H)
    (hH : MemLp H (ENNReal.ofReal r) volume) (hG : MemLp G (ENNReal.ofReal r) volume)
    (hBorder : MemLp (fun z => H z/z.2) (ENNReal.ofReal r) volume)
    (h0 : ∀ z, z.2 ≤ 0 → H z = 0) (hG0 : ∀ z, z.2 ≤ 0 → G z = 0)
    (v : ℝ×ℝ) (hw : ∀ (φ : smoothCompactTests) (ε : ℝ), 0 < ε →
      (∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) →
      (∫ z,G z*φ z) = -(∫ z,H z*smoothTestDerivative v φ z)) :
    HasWeakDirectionalDerivative H G v := by
  have hloc (f : ℝ×ℝ→ℝ) (hf : MemLp f (ENNReal.ofReal r) volume) :
      LocallyIntegrable f volume :=
    locallyIntegrable_of_abs_rpow f r hr.le hf.aestronglyMeasurable
      (integrable_abs_rpow_of_memLp (lt_trans zero_lt_one hr) hf)
  refine ⟨hloc _ hH,hloc _ hG,?_⟩
  intro φ
  have lhs := integral_cutoff_tendsto (fun z => G z*φ z)
    (local_test_integrable G (hloc _ hG) φ) (fun z hz => by rw [hG0 z hz,zero_mul])
  let φ' : smoothCompactTests := ⟨smoothTestDerivative v φ,
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const,φ.property.2.fderiv_apply ℝ v⟩
  let f := fun z => H z*φ z
  have hfi : Integrable (fun z => f z/z.2) := by
    convert local_test_integrable _ (hloc _ hBorder) φ using 1
    ext z
    dsimp [f]
    ring
  have href : ∀ z, z.2 ≤ 0 → f z = 0 := fun z hz => by simp only [f,h0 z hz,zero_mul]
  have hbr := integral_cutoff_boundary_tendsto f (hm.mul φ.property.1.continuous.measurable) hfi href
  have hint := local_test_integrable H (hloc _ hH) φ'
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

open HestonPreparation CommonDensityPathLimit

private def spaceTimeExpRoot (r : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  expRoot r (fun z : (ℝ×ℝ)×ℝ => f (z.1.1,(z.1.2,z.2))) ((w.1,w.2.1),w.2.2)

private theorem spaceTimeExpRoot_lp (κ : Measure ℝ) [SFinite κ] (r : ℝ) (hr : 0 < r)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal r) (κ.prod volume)) :
    MemLp (spaceTimeExpRoot r f) (ENNReal.ofReal r) (κ.prod volume) := by
  let e : (ℝ×ℝ)×ℝ ≃ᵐ ℝ×(ℝ×ℝ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((κ.prod (volume : Measure ℝ)).prod volume)
      (κ.prod (volume : Measure (ℝ×ℝ))) := by
    simpa only [← Measure.volume_eq_prod] using measurePreserving_prodAssoc κ
      (volume : Measure ℝ) (volume : Measure ℝ)
  exact (expRoot_lp (κ.prod (volume : Measure ℝ)) r hr (f ∘ e)
    (hm.comp e.measurable) (hf.comp_measurePreserving he)).comp_measurePreserving he.symm

private theorem expRoot_density (r : ℝ) (hr : 0 < r) (p : ℝ×(ℝ×ℝ)→ℝ) (hp : 0 ≤ p)
    (w : ℝ×(ℝ×ℝ)) :
    spaceTimeExpRoot r (fun z => (p z)^(1/r)) w = (physicalOccupationDensity p w)^(1/r) := by
  unfold spaceTimeExpRoot expRoot physicalOccupationDensity
  by_cases hy : 0 < w.2.2
  · rw [ite_eq_left hy,ite_eq_left hy]
    change w.2.2^(-(1/r))*(p (w.1,(w.2.1,Real.log w.2.2)))^(1/r) = _
    rw [Real.div_rpow (hp _) hy.le,Real.rpow_neg hy.le]
    ring
  · rw [ite_eq_right hy,ite_eq_right hy,Real.zero_rpow (by positivity : 1/r ≠ 0)]

private theorem expRoot_div_factor (r : ℝ) (h : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) :
    spaceTimeExpRoot r (fun z => Real.exp (-z.2.2)*h z) w = spaceTimeExpRoot r h w/w.2.2 := by
  unfold spaceTimeExpRoot expRoot
  by_cases hy : 0 < w.2.2
  · rw [ite_eq_left hy,ite_eq_left hy]
    change w.2.2^(-(1/r))*(Real.exp (-(Real.log w.2.2))*h (w.1,(w.2.1,Real.log w.2.2))) =
      w.2.2^(-(1/r))*h (w.1,(w.2.1,Real.log w.2.2))/w.2.2
    rw [Real.exp_neg,Real.exp_log hy]
    ring
  · rw [ite_eq_right hy,ite_eq_right hy,zero_div]

private theorem weak_derivative_congr_field {h G Y : ℝ×ℝ→ℝ} {v : ℝ×ℝ}
    (hw : HasWeakDirectionalDerivative h G v) (he : G =ᵐ[volume] Y) :
    HasWeakDirectionalDerivative h Y v := by
  refine ⟨hw.1,hw.2.1.congr he,fun φ => ?_⟩
  have hh := integral_congr_ae (he.mono (fun z hz => congrArg (fun u : ℝ => u*φ z) hz))
  exact hh.symm.trans (hw.2.2 φ)

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ×ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ))}

private theorem physical_root_for_exponent (W : HestonCoreWitness A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T)
    (r : ℝ) (hr : 1 < r) (hrν : r < 2*P.nu/(1+P.nu)) :
    let κ := volume.restrict (Icc δ A.T)
    let pY := physicalOccupationDensity W.limit.density
    ∃ Gx Gy : ℝ×(ℝ×ℝ)→ℝ,
      MemLp (fun w => (pY w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
      MemLp Gx (ENNReal.ofReal r) (κ.prod volume) ∧ MemLp Gy (ENNReal.ofReal r) (κ.prod volume) ∧
      ∀ᵐ t ∂κ,
        HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gy (t,z)) (0,1) := by
  intro κ pY
  let C := W.limit
  let p := C.density
  let h := fun w => (p w)^(1/r)
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hn := P.one_lt_nu
  have hn' : 0 < 1+P.nu := by linarith
  have hhν : 2*P.nu ≤ P.nu*(1+P.nu) := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ P.nu) (sub_nonneg.mpr hn.le)]
  have hr' : r < P.nu := hrν.trans_le ((div_le_iff₀ hn').2 hhν)
  have hsub : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : κ.prod volume ≤ (compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ)) :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  obtain ⟨D,H⟩ := limit_log_root_energy W hpositive hinverse δ hδ hδT
  let Y := fun w => rootGradient (1/r) (p w) (D.field w)
  obtain ⟨X,hXm,hh,hX,hY,hYw,hweak⟩ := H r hr hrν
  let hm := C.measurable.pow_const (1/r)
  let Y' := hY.aestronglyMeasurable.mk Y
  have hYm : Measurable Y' := hY.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hYY : Y =ᵐ[κ.prod volume] Y' := hY.aestronglyMeasurable.ae_eq_mk
  let E := fun w : ℝ×(ℝ×ℝ) => Real.exp (-w.2.2)
  have hEm : Measurable E := by dsimp [E]; fun_prop
  have hEhI : Integrable (fun w => |E w*h w|^r) (κ.prod volume) := by
    apply ((log_density_exp_integrable C hpositive hinverse (-r) (by linarith)).mono_measure hκ).congr
    apply ae_of_all
    intro w
    have hpw := C.nonnegative w
    change Real.exp (-r*w.2.2)*p w = |Real.exp (-w.2.2)*(p w)^(1/r)|^r
    rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.rpow_nonneg hpw _),
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hpw _),← Real.rpow_mul hpw,
      one_div_mul_cancel hr0.ne',Real.rpow_one,Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,show -w.2.2*r = -r*w.2.2 by ring]
  have hEh := memLp_of_integrable_abs_rpow _ r hr0 (hEm.mul hm).aestronglyMeasurable hEhI
  have hEY := memLp_of_integrable_abs_rpow (fun w => E w*Y' w) r hr0
    (hEm.mul hYm).aestronglyMeasurable (hYw.congr (hYY.mono (fun w hw => by
      change |E w*Y w|^r = |E w*Y' w|^r
      rw [hw])))
  let F := fun w => E w*(Y' w-(1/r)*h w)
  have hFm : Measurable F := hEm.mul (hYm.sub (measurable_const.mul hm))
  have hF : MemLp F (ENNReal.ofReal r) (κ.prod volume) := by
    have he : (fun w => E w*Y' w-(1/r)*(E w*h w)) = F := by ext w; dsimp [F]; ring
    rw [← he]
    exact hEY.sub (hEh.const_smul (1/r))
  let Gx := spaceTimeExpRoot r X
  let Gy := spaceTimeExpRoot r F
  let H := spaceTimeExpRoot r h
  have he (w : ℝ×(ℝ×ℝ)) : H w = (pY w)^(1/r) :=
    expRoot_density r hr0 p C.nonnegative w
  have hH := spaceTimeExpRoot_lp κ r hr0 h hm hh
  have hGx := spaceTimeExpRoot_lp κ r hr0 X hXm hX
  have hGy := spaceTimeExpRoot_lp κ r hr0 F hFm hF
  have hδr : MemLp (fun w => H w/w.2.2) (ENNReal.ofReal r) (κ.prod volume) := by
    have h := spaceTimeExpRoot_lp κ r hr0 _ (hEm.mul hm) hEh
    convert h using 1
    ext w
    exact (expRoot_div_factor r _ w).symm
  refine ⟨Gx,Gy,MemLp.ae_eq (ae_of_all _ he) hH,hGx,hGy,?_⟩
  filter_upwards [hweak,Measure.ae_ae_of_ae_prod hYY,memLp_spatial_fibres κ H r hr hH,
    memLp_spatial_fibres κ Gx r hr hGx,memLp_spatial_fibres κ Gy r hr hGy,
    memLp_spatial_fibres κ (fun w => H w/w.2.2) r hr hδr] with t hw hy hHt hxt hyt hbt
  have hmT : Measurable (fun z : ℝ×ℝ => (t,z)) := measurable_const.prodMk measurable_id
  have hYM : Measurable (fun z => Y' (t,z)) := hYm.comp hmT
  have ht := expRoot_interior_ibp r hr (fun z => h (t,z)) (fun z => X (t,z)) (fun z => Y' (t,z))
    (hm.comp hmT) (hXm.comp hmT)
    hYM hw.1 (weak_derivative_congr_field hw.2 hy) hHt.1 hxt.1 hyt.1
  have hHm : Measurable (fun z => H (t,z)) := expRoot_measurable r _ (hm.comp hmT)
  have h0 (f : ℝ×(ℝ×ℝ)→ℝ) (z : ℝ×ℝ) (hz : z.2 ≤ 0) : spaceTimeExpRoot r f (t,z) = 0 :=
    expRoot_nonpos _ _ _ _ hz
  have hx := extend_positive_weak_derivative r hr (fun z => H (t,z)) (fun z => Gx (t,z))
    hHm hHt.1 hxt.1 hbt.1 (h0 h) (h0 X) (1,0) (fun φ ε hε hφ => (ht φ ε hε hφ).1)
  have hy := extend_positive_weak_derivative r hr (fun z => H (t,z)) (fun z => Gy (t,z))
    hHm hHt.1 hyt.1 hbt.1 (h0 h) (h0 F) (0,1) (fun φ ε hε hφ => (ht φ ε hε hφ).2)
  simpa only [he] using And.intro hx hy

/-- Global positive-time Sobolev regularity of an occupation density
in physical coordinates, with the exponent range set by the CIR ratio. -/
def HestonSobolevRegularity (T ν : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < T →
    let κ := volume.restrict (Icc δ T)
    (∃ Dx Dy : ℝ×(ℝ×ℝ)→ℝ, Integrable Dx (κ.prod volume) ∧ Integrable Dy (κ.prod volume) ∧
      ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => p (t,z)) (fun z => Dx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z => p (t,z)) (fun z => Dy (t,z)) (0,1)) ∧
    (∀ r : ℝ, 1 < r → r < 2*ν/(1+ν) → ∃ Gx Gy : ℝ×(ℝ×ℝ)→ℝ,
      MemLp (fun w => (p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
      MemLp Gx (ENNReal.ofReal r) (κ.prod volume) ∧ MemLp Gy (ENNReal.ofReal r) (κ.prod volume) ∧
      ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Gx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Gy (t,z)) (0,1))

/-- The selected Heston core solution has global Sobolev roots and an
integrable weak gradient in physical coordinates. -/
theorem physical_root_regularity (W : HestonCoreWitness A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ))) :
    HestonSobolevRegularity A.T P.nu W.solution.analytic.pPhysical := by
  rw [W.same_physical_density]
  intro δ hδ hδT κ
  refine ⟨?_,physical_root_for_exponent W hpositive hinverse δ hδ hδT⟩
  let pY := physicalOccupationDensity W.limit.density
  have hn := P.one_lt_nu
  have hn' : 0 < 1+P.nu := by linarith
  have hν : 1 < 2*P.nu/(1+P.nu) := (lt_div_iff₀ hn').2 (by linarith)
  let r := (1+2*P.nu/(1+P.nu))/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrν : r < 2*P.nu/(1+P.nu) := by dsimp [r]; linarith
  obtain ⟨X,Y,hp,hX,hY,hw⟩ := physical_root_for_exponent W hpositive hinverse δ hδ hδT r hr hrν
  have hsub : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : κ.prod volume ≤ (compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ)) :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hpY : Integrable pY (κ.prod volume) := W.solution.analytic.pPhysical_integrable.mono_measure hκ |>.congr
    (ae_of_all _ (fun w => congrFun W.same_physical_density w))
  obtain ⟨hx,hy,hfib,_⟩ := spaceTime_inverse_root_chain_coordinates κ pY X Y r hr hpY
    (ae_of_all _ (physicalOccupationDensity_nonnegative W.limit.nonnegative)) hp hX hY
    (hw.mono (fun _ ht => ht.1)) (hw.mono (fun _ ht => ht.2))
  exact ⟨_,_,hx,hy,hfib.mono (fun _ ht => ⟨ht.2.2.2.1,ht.2.2.2.2⟩)⟩

end
end LSV.Heston
