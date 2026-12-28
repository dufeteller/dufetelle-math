/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiWeightResidual
import DufetelleMath.MathematicalFinance.VarianceClockItoFourthNoise
import DufetelleMath.MathematicalFinance.VarianceClockOccupation
import Foundations.MeasureTheory.WeightedQuadraticResidual

/-! Weighted occupation moments and quadratic first-order errors for variance-clock paths. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Fixed-time fourth moments control the product of the terminal factor
and its occupation up to that date in L². -/
theorem varianceClock_factor_weightedOccupation_second_moment
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) {v₄ : ℝ} (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hMoment : ∀ t, (∫ ω, (V ω t)^4 ∂μ) ≤ v₄^4)
    (t : Icc (0 : ℝ) d.T) :
    let A := fun ω => V ω t * (∫ s in Ioc (0 : ℝ) t.val,V ω (scalarTimeClamp d.T hT.le s))
    MemLp A 2 μ ∧ Real.sqrt (∫ ω, (A ω)^2 ∂μ) ≤ t.val*v₄^2 := by
  intro A
  let cl := scalarTimeClamp d.T hT.le
  let ν := volume.restrict (Ioc (0 : ℝ) t.val)
  let U := fun ω => ∫ s,V ω (cl s) ∂ν
  let Q := fun ω => ∫ s,(V ω (cl s))^2 ∂ν
  let VV := fun ω => (V ω)^2
  obtain ⟨hU,hUB⟩ := varianceClock_quadraticClock_second_moment hT μ ℱ
    (ContinuousMap.const _ 1) VV (fun s => (hVa s).pow 2) (fun ω s => sq_nonneg (V ω s))
    (v₂ := v₄^2) (fun s => by simpa only [VV,ContinuousMap.pow_apply,← pow_mul] using hV₄ s)
    (fun s => by simpa only [VV,ContinuousMap.pow_apply,← pow_mul] using hMoment s) t
  have hQ : MemLp Q 2 μ := by
    simpa only [Q,ν,cl,VV,ContinuousMap.const_apply,ContinuousMap.pow_apply,one_pow,one_mul] using hU
  have hQB : (∫ ω,(Q ω)^2 ∂μ) ≤ v₄^4*t.val^2 := by
    simpa [Q,ν,cl,VV,← pow_mul,measureReal_def,Real.volume_Ioc,t.2.1] using hUB
  have hUm : AEStronglyMeasurable U μ := by
    have hProg := hVa.isStronglyProgressive_of_continuous (fun ω => (V ω).continuous)
    have hMeas : Measurable (fun z : ℝ × Ω => V z.2 (cl z.1)) :=
      d.progressiveRealExtension_measurable hT.le ℱ (fun s ω => V ω s) hProg
    exact (hMeas.stronglyMeasurable.integral_prod_left' (μ := ν)).aestronglyMeasurable
  have hU₀ (ω : Ω) : 0 ≤ U ω := integral_nonneg (fun s => hV₀ ω (cl s))
  have hQ₀ (ω : Ω) : 0 ≤ Q ω := integral_nonneg (fun _ => sq_nonneg _)
  have hPoint (ω : Ω) : (U ω)^2 ≤ t.val*Q ω := by
    have hVM : MemLp (fun s => V ω (cl s)) 2 ν :=
      (memLp_two_iff_integrable_sq ((V ω).continuous.comp cl.continuous).aestronglyMeasurable).mpr
        (((V ω).continuous.comp cl.continuous).pow 2 |>.intervalIntegrable 0 t.val).1
    let _ : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
    have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all ν (fun _ => zero_le_one)) (ae_of_all ν (fun s => hV₀ ω (cl s)))
      (by simpa using memLp_const (μ := ν) (p := (2 : ℝ≥0∞)) (1 : ℝ)) (by simpa using hVM)
    have hC : U ω ≤ Real.sqrt t.val * Real.sqrt (Q ω) := by
      simpa only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,integral_const,
        Measure.restrict_apply_univ,ν,measureReal_def,Real.volume_Ioc,sub_zero,
        max_eq_left t.2.1,ENNReal.toReal_ofReal t.2.1,smul_eq_mul,mul_one,Q,U] using hc
    have h := pow_le_pow_left₀ (hU₀ ω) hC 2
    simpa only [mul_pow,Real.sq_sqrt t.2.1,Real.sq_sqrt (hQ₀ ω)] using h
  have hUi : Integrable (fun ω => (U ω)^4) μ := by
    refine (hQ.integrable_sq.const_mul (t.val^2)).mono' (hUm.pow 4) (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_of_nonneg (pow_nonneg (hU₀ ω) _),show (4 : ℕ) = 2*2 from rfl,pow_mul]
    simpa only [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) (hPoint ω) 2
  have hU4 : (∫ ω,(U ω)^4 ∂μ) ≤ v₄^4*t.val^4 := by
    calc
      _ ≤ ∫ ω,t.val^2*(Q ω)^2 ∂μ := integral_mono hUi (hQ.integrable_sq.const_mul (t.val^2)) (fun ω => by
        simpa only [← pow_mul,mul_pow] using pow_le_pow_left₀ (sq_nonneg _) (hPoint ω) 2)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hQB (sq_nonneg _)).trans_eq (by ring)
  have hVt : AEStronglyMeasurable (fun ω => V ω t) μ := ((hVa t).mono (ℱ.le t)).aestronglyMeasurable
  have hF : MemLp (fun ω => (V ω t)^2) 2 μ :=
    (memLp_two_iff_integrable_sq (f := fun ω => (V ω t)^2) (hVt.pow 2)).mpr
      (by simpa only [← pow_mul] using hV₄ t)
  have hG : MemLp (fun ω => (U ω)^2) 2 μ :=
    (memLp_two_iff_integrable_sq (f := fun ω => (U ω)^2) (hUm.pow 2)).mpr
      (by simpa only [← pow_mul] using hUi)
  have hA : Integrable (fun ω => (A ω)^2) μ := by
    simpa only [A,U,ν,cl,mul_pow] using memLp_one_iff_integrable.mp (hF.fun_mul hG)
  refine ⟨(memLp_two_iff_integrable_sq (hVt.mul hUm)).mpr hA,?_⟩
  have hC := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ (fun ω => sq_nonneg (V ω t))) (ae_of_all μ (fun ω => sq_nonneg (U ω)))
    (by simpa using hF) (by simpa using hG)
  have hAC : (∫ ω,(A ω)^2 ∂μ) ≤ Real.sqrt (∫ ω,(V ω t)^4 ∂μ)*Real.sqrt (∫ ω,(U ω)^4 ∂μ) := by
    simpa only [A,U,ν,cl,mul_pow,Real.rpow_two,← pow_mul,Real.sqrt_eq_rpow,one_div] using hC
  have hUpper : (∫ ω,(A ω)^2 ∂μ) ≤ (t.val*v₄^2)^2 := by
    refine hAC.trans ((mul_le_mul (Real.sqrt_le_sqrt (hMoment t))
      (Real.sqrt_le_sqrt hU4) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [show v₄^4 = (v₄^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _),show t.val^4 = (t.val^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    ring
  exact (Real.sqrt_le_sqrt hUpper).trans_eq (Real.sqrt_sq (mul_nonneg t.2.1 (sq_nonneg _)))

/-- A pathwise first variation and a fourth-moment coupling control the
first-order expected occupation residual. -/
theorem abs_varianceClockOccupation_linearization_error_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V A X Z P D : Ω → ℝ} (hV : MemLp V 2 μ) (hVA : MemLp (fun ω => V ω*A ω) 2 μ)
    (hV₀ : ∀ᵐ ω ∂μ, 0 ≤ V ω) (hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω)
    (hX : Measurable X) (hZ : Measurable Z) (hP : AEStronglyMeasurable P μ)
    (hD : AEStronglyMeasurable D μ) (hD₄ : Integrable (fun ω => (D ω)^4) μ)
    {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    {B K L ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hBound : ∀ x, |f x| ≤ B) (hDerivBound : ∀ x, |f' x| ≤ L)
    (hTaylor : ∀ x z, |f z-f x-f' x*(z-x)| ≤ K*(z-x)^2)
    (hSup : ∀ᵐ ω ∂μ, |Z ω-X ω| ≤ D ω)
    (hPath : ∀ᵐ ω ∂μ, |Z ω-X ω-P ω| ≤ A ω*(ε^2+(D ω)^2)) :
    let Lf := fun ω => V ω*f' (X ω)*P ω
    let W := fun ω => K*V ω + L*(V ω*A ω)
    Integrable Lf μ ∧
      |varianceClockOccupation μ V Z f-varianceClockOccupation μ V X f-(∫ ω,Lf ω ∂μ)| ≤
        Real.sqrt (∫ ω,(W ω)^2 ∂μ)*(ε^2+Real.sqrt (∫ ω,(D ω)^4 ∂μ)) := by
  intro Lf W
  let fX := fun ω => V ω*f (X ω)
  let fZ := fun ω => V ω*f (Z ω)
  let R := fun ω => fZ ω-fX ω-Lf ω
  have hW : MemLp W 2 μ := (hV.const_mul K).add (hVA.const_mul L)
  have hmA : AEStronglyMeasurable (fun ω => f (X ω)) μ := (hf.measurable.comp hX).aestronglyMeasurable
  have hmZ : AEStronglyMeasurable (fun ω => f (Z ω)) μ := (hf.measurable.comp hZ).aestronglyMeasurable
  have hmP : AEStronglyMeasurable Lf μ := (hV.aestronglyMeasurable.mul
    (hf'.measurable.comp hX).aestronglyMeasurable).mul hP
  have hmR : AEStronglyMeasurable R μ := ((hV.aestronglyMeasurable.mul hmZ).sub
    (hV.aestronglyMeasurable.mul hmA)).sub hmP
  have hW₀ : ∀ᵐ ω ∂μ, 0 ≤ W ω := by
    filter_upwards [hV₀,hA₀] with ω hVω hAω
    exact add_nonneg (mul_nonneg hK hVω) (mul_nonneg hL (mul_nonneg hVω hAω))
  have hR : ∀ᵐ ω ∂μ, |R ω| ≤ W ω*(ε^2+(D ω)^2) := by
    filter_upwards [hV₀,hA₀,hSup,hPath] with ω hVω hAω hSupω hPathω
    let a := f (Z ω)-f (X ω)-f' (X ω)*(Z ω-X ω)
    let b := f' (X ω)*(Z ω-X ω-P ω)
    have hEq : R ω = V ω*(a+b) := by dsimp only [R,fZ,fX,Lf,a,b]; ring
    have ha : |a| ≤ K*(ε^2+(D ω)^2) := by
      have hSq := pow_le_pow_left₀ (abs_nonneg _) hSupω 2
      rw [sq_abs] at hSq
      refine (hTaylor _ _).trans (mul_le_mul_of_nonneg_left (hSq.trans ?_) hK)
      linarith only [sq_nonneg ε]
    have hb : |b| ≤ L*(A ω*(ε^2+(D ω)^2)) := by
      rw [abs_mul]
      exact mul_le_mul (hDerivBound _) hPathω (abs_nonneg _) hL
    rw [hEq,abs_mul,abs_of_nonneg hVω]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hb)) hVω).trans_eq (by
      dsimp only [W]; ring)
  obtain ⟨hRi,hRb⟩ := DufetelleMath.MeasureTheory.integrable_expected_weighted_quadratic_residual_le
    hmR hW hW₀ hD hD₄ ε hR
  have hVi := hV.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hΦ (Y : Ω → ℝ) (hYm : Measurable Y) : Integrable (fun ω => V ω*f (Y ω)) μ := by
    refine (hVi.mul_const B).mono' (hV.aestronglyMeasurable.mul
      (hf.measurable.comp hYm).aestronglyMeasurable) ?_
    filter_upwards [hV₀] with ω hVω
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hVω]
    exact mul_le_mul_of_nonneg_left (hBound _) hVω
  have hXi : Integrable fX μ := hΦ X hX
  have hZi : Integrable fZ μ := hΦ Z hZ
  have hfI : Integrable Lf μ := ((hZi.sub hXi).sub hRi).congr (ae_of_all _ (fun ω => by
    change fZ ω-fX ω-(fZ ω-fX ω-Lf ω) = Lf ω
    ring))
  refine ⟨hfI,?_⟩
  rw [varianceClockOccupation,varianceClockOccupation]
  have he : (∫ ω,R ω ∂μ) = (∫ ω,fZ ω ∂μ)-(∫ ω,fX ω ∂μ)-(∫ ω,Lf ω ∂μ) := by
    calc
      _ = (∫ ω,(fZ-fX) ω ∂μ)-(∫ ω,Lf ω ∂μ) := integral_sub (hZi.sub hXi) hfI
      _ = _ := congrArg (fun a => a-(∫ ω,Lf ω ∂μ)) (integral_sub hZi hXi)
  rwa [he] at hRb

/-- The first occupation variation identified by the linearized height
path has a quadratic mean residual under the fourth-moment coupling. -/
theorem varianceClock_heightOccupation_linearization_error_le
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V X Z P J I : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVm : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    (hXm : Measurable X) (hZm : Measurable Z) (hPm : Measurable P)
    {a a' f f' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (ha' : Continuous a')
    (hSign : ∀ z, 0 ≤ a' z) (hf : Continuous f) (hf' : Continuous f')
    {La Ka B U Lf Kf Bf v₄ : ℝ} (hLa : 0 ≤ La) (hKa : 0 ≤ Ka) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hLf : 0 ≤ Lf) (hKf : 0 ≤ Kf)
    (hLip : ∀ x y, |a x-a y| ≤ La*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ Ka*|x-y|)
    (hBound : ∀ x, |a x| ≤ B) (hFBound : ∀ x, |f x| ≤ Bf) (hDfBound : ∀ x, |f' x| ≤ Lf)
    (hTaylor : ∀ x z, |f z-f x-f' x*(z-x)| ≤ Kf*(z-x)^2)
    (hBand : ∀ s, 0 ≤ u s ∧ u s ≤ U ∧ 0 ≤ v s ∧ v s ≤ U)
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hMoment : ∀ t, (∫ ω,(V ω t)^4 ∂μ) ≤ v₄^4)
    (hPath₄ : Integrable (fun ω => ‖Z ω-X ω‖^4) μ)
    (t : Icc (0 : ℝ) d.T) :
    let cl := scalarTimeClamp d.T hT.le
    let D := fun ω => ‖Z ω-X ω‖
    let A := fun ω => (Ka*U^2+4*La*U+2*B)*(∫ r in Ioc (0 : ℝ) t.val, V ω (cl r))
    let H := fun ω => V ω t*f' (X ω t)*P ω t
    let W := fun ω => Kf*V ω t+Lf*(V ω t*A ω)
    (∀ ω s, X ω s = J ω s-∫ r in (0 : ℝ)..(s : ℝ),(u (cl r))^2*V ω (cl r)*a (X ω (cl r))) →
    (∀ ω s, Z ω s = I ω s-∫ r in (0 : ℝ)..(s : ℝ),(v (cl r))^2*V ω (cl r)*a (Z ω (cl r))) →
    (∀ᵐ ω ∂μ, ∀ s, P ω s = I ω s-J ω s-∫ r in (0 : ℝ)..(s : ℝ),
      (u (cl r))^2*V ω (cl r)*a' (X ω (cl r))*P ω (cl r)+
      2*u (cl r)*(v (cl r)-u (cl r))*V ω (cl r)*a (X ω (cl r))) →
    Integrable H μ ∧
      |varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z ω t) f -
        varianceClockOccupation μ (fun ω => V ω t) (fun ω => X ω t) f - (∫ ω,H ω ∂μ)| ≤
      Real.sqrt (∫ ω,(W ω)^2 ∂μ)*(‖v-u‖^2+Real.sqrt (∫ ω,(D ω)^4 ∂μ)) := by
  intro cl D A H W hEqX hEqZ hEqP
  let C := Ka*U^2+4*La*U+2*B
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  have hVAt : MemLp (fun ω => V ω t*A ω) 2 μ := by
    obtain ⟨hI,_⟩ := varianceClock_factor_weightedOccupation_second_moment hT μ ℱ V hVm hV₀ hV₄ hMoment t
    have hEq (ω : Ω) : V ω t*A ω = C*(V ω t*(∫ r in Ioc (0 : ℝ) t.val,V ω (cl r))) := by
      dsimp only [A,C]
      ring
    simpa only [hEq,cl] using hI.const_mul C
  have hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω := ae_of_all _ (fun ω =>
    mul_nonneg hC₀ (integral_nonneg (fun _ => hV₀ _ _)))
  have hXm' := (ContinuousMap.measurable_eval t).comp hXm
  have hZm' := (ContinuousMap.measurable_eval t).comp hZm
  have hPm' : AEStronglyMeasurable (fun ω => P ω t) μ :=
    ((ContinuousMap.measurable_eval t).comp hPm).aestronglyMeasurable
  have hD : AEStronglyMeasurable D μ := (hZm.sub hXm).norm.aestronglyMeasurable
  have hSup : ∀ᵐ ω ∂μ, |Z ω t-X ω t| ≤ D ω := ae_of_all _ (fun ω =>
    by simpa only [D,ContinuousMap.sub_apply,Real.norm_eq_abs] using (Z ω-X ω).norm_coe_le_norm t)
  have hResidual : ∀ᵐ ω ∂μ, |Z ω t-X ω t-P ω t| ≤ A ω*(‖v-u‖^2+(D ω)^2) := by
    filter_upwards [hEqP] with ω hP
    have hClamp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t.val) : (cl s : ℝ) = s :=
      scalarTimeClamp_value d.T hT.le s ⟨hs.1,hs.2.trans t.2.2⟩
    have hTcl : cl t.val = t := Subtype.ext (hClamp _ ⟨t.2.1,le_rfl⟩)
    have hD₀ : 0 ≤ D ω := norm_nonneg _
    have hBox (s : ℝ) (_ : s ∈ Icc 0 t.val) :
        0 ≤ u (cl s) ∧ u (cl s) ≤ U ∧ 0 ≤ v (cl s) ∧ v (cl s) ≤ U ∧ |v (cl s)-u (cl s)| ≤ ‖v-u‖ := by
      obtain ⟨hu₁,hu₂,hv₁,hv₂⟩ := hBand (cl s)
      refine ⟨hu₁,hu₂,hv₁,hv₂,?_⟩
      simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using (v-u).norm_coe_le_norm (cl s)
    have hDiff (s : ℝ) (_ : s ∈ Icc 0 t.val) : |Z ω (cl s)-X ω (cl s)| ≤ D ω := by
      simpa only [D,ContinuousMap.sub_apply,Real.norm_eq_abs] using (Z ω-X ω).norm_coe_le_norm (cl s)
    have hEqX' (s : ℝ) (hs : s ∈ Icc 0 t.val) := by
      have he := hEqX ω (cl s)
      rw [hClamp s hs] at he
      exact he
    have hEqZ' (s : ℝ) (hs : s ∈ Icc 0 t.val) := by
      have he := hEqZ ω (cl s)
      rw [hClamp s hs] at he
      exact he
    have hEqP' (s : ℝ) (hs : s ∈ Icc 0 t.val) := by
      have he := hP (cl s)
      rw [hClamp s hs] at he
      exact he
    have he := abs_varianceClock_heightVariation_error_le hDa ha' hSign
      ((X ω).continuous.comp cl.continuous) ((Z ω).continuous.comp cl.continuous)
      (u.continuous.comp cl.continuous) (v.continuous.comp cl.continuous)
      ((V ω).continuous.comp cl.continuous) ((P ω).continuous.comp cl.continuous)
      (fun s => hV₀ ω (cl s)) t.2.1 hB hU hD₀ hLa hKa hLip hLip' hBound
      hBox hDiff hEqX' hEqZ' hEqP'
    simp only [Function.comp_apply,hTcl,intervalIntegral.integral_of_le t.2.1] at he
    have hCross : D ω*‖v-u‖ ≤ ‖v-u‖^2+(D ω)^2 := by nlinarith only [sq_nonneg (D ω-‖v-u‖)]
    have hCoef : Ka*U^2*(D ω)^2+4*La*U*D ω*‖v-u‖+2*B*‖v-u‖^2 ≤ C*(‖v-u‖^2+(D ω)^2) := by
      rw [show 4*La*U*D ω*‖v-u‖ = (4*La*U)*(D ω*‖v-u‖) by ring]
      have h₁ := mul_le_mul_of_nonneg_left hCross (show 0 ≤ 4*La*U by positivity)
      dsimp only [C]
      nlinarith only [h₁,mul_nonneg (show 0 ≤ Ka*U^2 by positivity) (sq_nonneg ‖v-u‖),
        mul_nonneg (show 0 ≤ 2*B by positivity) (sq_nonneg (D ω))]
    exact he.trans ((mul_le_mul_of_nonneg_right hCoef (integral_nonneg (fun _ => hV₀ _ _))).trans_eq
      (by dsimp only [A,C]; ring))
  exact abs_varianceClockOccupation_linearization_error_le (hV₂ t) hVAt
    (ae_of_all _ (fun ω => hV₀ ω t)) hA₀ hXm' hZm' hPm' hD hPath₄ hf hf'
    hKf hLf hFBound hDfBound hTaylor hSup hResidual

end DufetelleMath.MathematicalFinance
