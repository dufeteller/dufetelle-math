import Foundations.Analysis.DampedVolterraResponse
import DufetelleMath.MathematicalFinance.CausalVarianceCurve
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A pathwise integral flow for the Lamperti equation with additive forcing. -/

open MeasureTheory Set DufetelleMath.Analysis
open scoped Interval ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem integral_abs_curveDiff_le {T : ℝ} (hT : 0 ≤ T)
    (u v : C(Icc (0:ℝ) T, ℝ)) (t : Icc (0:ℝ) T) :
    (∫ s in (0:ℝ)..(t:ℝ), |u (projIcc 0 T hT s)-v (projIcc 0 T hT s)|) ≤
      Real.sqrt T*
        Real.sqrt (∫ s in (0:ℝ)..(t:ℝ), (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2) := by
  let μ := volume.restrict (Ioc 0 (t:ℝ))
  let : IsFiniteMeasure μ := by
    constructor
    simp [μ,Real.volume_Ioc]
  let f := fun s => |u (projIcc 0 T hT s)-v (projIcc 0 T hT s)|
  have hC : Continuous f :=
    ((u.continuous.comp continuous_projIcc).sub (v.continuous.comp continuous_projIcc)).abs
  have hLp : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by
    refine MemLp.of_bound hC.aestronglyMeasurable ‖u-v‖ ?_
    refine ae_of_all _ fun s => ?_
    simpa only [f,ContinuousMap.sub_apply,Real.norm_eq_abs,abs_abs] using
      (u-v).norm_coe_le_norm (projIcc 0 T hT s)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two (ae_of_all _ fun s => abs_nonneg _)
    (ae_of_all _ fun _ => zero_le_one) hLp (memLp_const (1:ℝ))
  have hMeasure : (∫ _ : ℝ, (1:ℝ) ∂μ) = (t:ℝ) := by
    simp [μ,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal t.2.1]
  simp only [mul_one,Real.rpow_two,one_pow,hMeasure,← Real.sqrt_eq_rpow] at h
  simp only [sq_abs] at h
  simp only [intervalIntegral.integral_of_le t.2.1]
  exact h.trans (by
    rw [mul_comm (Real.sqrt T)]
    gcongr
    exact t.2.2)

/-- Solve the integral equation with continuous additive input over a
full finite band. The drift is jointly continuous and uniformly
Lipschitz in the state on the band. -/
theorem exists_continuous_lampertiIntegralFlow_with_residual {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (input : C(Icc (0:ℝ) T, ℝ)) (drift : ℝ → ℝ → ℝ)
    (hCont : Continuous (Function.uncurry drift))
    (hLip : ∀ s ∈ Icc (0:ℝ) T, ∀ x y, |drift s x-drift s y| ≤ L*|x-y|) :
    let K := L*Real.sqrt T
    let rate := K^2+1
    let eta := K/Real.sqrt (2*rate)
    ∃ Z : C(Icc (0:ℝ) T, ℝ),
      (∀ t : Icc (0:ℝ) T,
        Z t = input t + ∫ s in (0:ℝ)..(t:ℝ), drift s (Z (projIcc 0 T hT s))) ∧
      ∀ trial residual : C(Icc (0:ℝ) T, ℝ),
        (∀ t : Icc (0:ℝ) T,
          residual t = trial t-input t-(∫ s in (0:ℝ)..(t:ℝ), drift s (trial (projIcc 0 T hT s)))) →
        ‖varianceCurveExpScale (-rate) trial-varianceCurveExpScale (-rate) Z‖ ≤
          ‖varianceCurveExpScale (-rate) residual‖/(1-eta) := by
  intro K rate eta
  have hC (u : C(Icc (0:ℝ) T, ℝ)) :
      Continuous (fun s : ℝ => drift s (u (projIcc 0 T hT s))) :=
    hCont.comp (continuous_id.prodMk (u.continuous.comp continuous_projIcc))
  let F (u : C(Icc (0:ℝ) T, ℝ)) : C(Icc (0:ℝ) T, ℝ) :=
    input+⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), drift s (u (projIcc 0 T hT s)),
      (intervalIntegral.continuous_primitive (fun a b => (hC u).intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩
  have hF (u : C(Icc (0:ℝ) T, ℝ)) (t : Icc (0:ℝ) T) :
      F u t = input t+∫ s in (0:ℝ)..(t:ℝ), drift s (u (projIcc 0 T hT s)) := rfl
  have hK : 0 ≤ K := mul_nonneg hL (Real.sqrt_nonneg _)
  have hr : 0 < rate := by dsimp only [rate]; positivity
  have hs : K/Real.sqrt (2*rate) < 1 := by
    have hR : 0 < Real.sqrt (2*rate) := by positivity
    apply (div_lt_iff₀ hR).mpr
    rw [one_mul]
    by_contra! h
    have he := Real.sq_sqrt (show 0 ≤ 2*rate by positivity)
    have hLe := pow_le_pow_left₀ hR.le h 2
    nlinarith only [he,hLe,sq_nonneg K,show rate = K^2+1 from rfl]
  have hCausal (u v : C(Icc (0:ℝ) T, ℝ)) (t : Icc (0:ℝ) T) :
      |F u t-F v t| ≤ K*
        Real.sqrt (∫ s in (0:ℝ)..(t:ℝ), (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2) := by
    let diff := fun s => drift s (u (projIcc 0 T hT s))-drift s (v (projIcc 0 T hT s))
    let path := fun s => |u (projIcc 0 T hT s)-v (projIcc 0 T hT s)|
    have hDiff : Continuous diff := (hC u).sub (hC v)
    have hPath : Continuous path :=
      ((u.continuous.comp continuous_projIcc).sub (v.continuous.comp continuous_projIcc)).abs
    rw [hF,hF,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub ((hC u).intervalIntegrable _ _)
      ((hC v).intervalIntegrable _ _)]
    calc
      _ ≤ ∫ s in (0:ℝ)..(t:ℝ), |diff s| := intervalIntegral.abs_integral_le_integral_abs t.2.1
      _ ≤ ∫ s in (0:ℝ)..(t:ℝ), L*path s := by
        apply intervalIntegral.integral_mono_on t.2.1 (hDiff.abs.intervalIntegrable _ _)
          ((continuous_const.mul hPath).intervalIntegrable _ _)
        intro s hs
        exact hLip s ⟨hs.1,hs.2.trans t.2.2⟩ _ _
      _ = L*(∫ s in (0:ℝ)..(t:ℝ), path s) := intervalIntegral.integral_const_mul L _
      _ ≤ L*(Real.sqrt T*Real.sqrt (∫ s in (0:ℝ)..(t:ℝ),
        (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2)) :=
        mul_le_mul_of_nonneg_left (integral_abs_curveDiff_le hT u v t) hL
      _ = _ := by simp only [K,mul_assoc]
  obtain ⟨Z,_,hFixed,_,hResidual⟩ := exists_causal_varianceCurve_fixedPoint hT hK hr hs
    (S := univ) isClosed_univ ⟨input,mem_univ _⟩ F (mapsTo_univ _ _)
    (fun u _ v _ t => hCausal u v t)
  refine ⟨Z,fun t => ?_,fun trial residual hTrial => ?_⟩
  · rw [← hF Z t,hFixed]
  · have hEq : varianceCurveExpScale (-rate) trial-varianceCurveExpScale (-rate) (F trial) =
        varianceCurveExpScale (-rate) residual := by
      ext t
      simp only [ContinuousMap.sub_apply,varianceCurveExpScale_apply,hTrial,hF]
      ring
    simpa only [hEq] using hResidual trial (mem_univ _)

/-- The continuous solution is unique for each additive input on the
same full time band. -/
theorem existsUnique_continuous_lampertiIntegralFlow {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (input : C(Icc (0:ℝ) T, ℝ)) (drift : ℝ → ℝ → ℝ)
    (hCont : Continuous (Function.uncurry drift))
    (hLip : ∀ s ∈ Icc (0:ℝ) T, ∀ x y, |drift s x-drift s y| ≤ L*|x-y|) :
    ∃! Z : C(Icc (0:ℝ) T, ℝ), ∀ t : Icc (0:ℝ) T,
      Z t = input t + ∫ s in (0:ℝ)..(t:ℝ), drift s (Z (projIcc 0 T hT s)) := by
  obtain ⟨Z,hZ,hResidual⟩ := exists_continuous_lampertiIntegralFlow_with_residual hT hL input drift hCont hLip
  refine ⟨Z,hZ,fun trial hTrial => ?_⟩
  have h := hResidual trial 0 (fun t => by rw [hTrial t]; simp)
  have hZero : varianceCurveExpScale (-( (L*Real.sqrt T)^2+1)) (0 : C(Icc (0:ℝ) T, ℝ)) = 0 := by
    ext t
    simp [varianceCurveExpScale_apply]
  simp only [hZero,norm_zero,zero_div] at h
  have hEq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have he := congrArg (varianceCurveExpScale ((L*Real.sqrt T)^2+1)) hEq
  simpa only [varianceCurveExpScale_cancel] using he

/-- The divided difference along two continuous paths is a continuous
nonnegative coefficient when the drift profile is monotone. -/
theorem exists_lampertiPath_damping {a a' X Z c : ℝ → ℝ}
    (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a')
    (hX : Continuous X) (hZ : Continuous Z) (hc : Continuous c)
    (hNonneg : ∀ z, 0 ≤ a' z) (hc₀ : ∀ s, 0 ≤ c s) :
    ∃ A : ℝ → ℝ, Continuous A ∧ (∀ s, 0 ≤ A s) ∧
      ∀ s, c s*(a (X s)-a (Z s)) = A s*(X s-Z s) := by
  let f := fun s θ => a' (Z s+θ*(X s-Z s))
  have hC : Continuous (Function.uncurry f) := by
    apply hCa'.comp
    exact (hZ.comp continuous_fst).add
      (continuous_snd.mul ((hX.sub hZ).comp continuous_fst))
  let A := fun s => c s*(∫ θ in (0:ℝ)..1, f s θ)
  have hIntC : Continuous (fun s => ∫ θ in (0:ℝ)..1, f s θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hC 0 1
  refine ⟨A,hc.mul hIntC,fun s => mul_nonneg (hc₀ s) ?_,fun s => ?_⟩
  · exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun θ => hNonneg _
  · have hD (θ : ℝ) : HasDerivAt (fun v => a (Z s+v*(X s-Z s)))
        (f s θ*(X s-Z s)) θ := by
      have hId : HasDerivAt (fun z : ℝ => z) 1 θ := hasDerivAt_id _
      have hAff := (hId.mul_const (X s-Z s)).const_add (Z s)
      convert (hDa (Z s+θ*(X s-Z s))).comp θ hAff using 1 <;>
        first | rfl | simp [f]
    have hCf : Continuous (fun θ => f s θ*(X s-Z s)) :=
      (hC.comp (continuous_const.prodMk continuous_id)).mul continuous_const
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ)
      (hCf.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_mul_const,one_mul,zero_mul,add_zero,add_sub_cancel] at hFTC
    rw [← hFTC]
    exact (mul_assoc ..).symm

/-- With different nonnegative time weights, the coefficient of one
path damps their difference. The time weight error goes into the
additive input and the bound has factor two. -/
theorem abs_sub_lampertiPaths_le
    {a a' X Z c d J₁ J₂ : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a')
    (hX : Continuous X) (hZ : Continuous Z) (hc : Continuous c) (hd : Continuous d)
    (hJ₁ : Continuous J₁) (hJ₂ : Continuous J₂)
    (hNonneg : ∀ z, 0 ≤ a' z) (hc₀ : ∀ s, 0 ≤ c s)
    (hEq₁ : ∀ s ≥ 0, X s = J₁ s-(∫ r in (0:ℝ)..s, c r*a (X r)))
    (hEq₂ : ∀ s ≥ 0, Z s = J₂ s-(∫ r in (0:ℝ)..s, d r*a (Z r)))
    {t B : ℝ} (ht : 0 ≤ t)
    (hInput : ∀ s ∈ Icc 0 t, |J₁ s-J₂ s-(∫ r in (0:ℝ)..s, (c r-d r)*a (Z r))| ≤ B) :
    |X t-Z t| ≤ 2*B := by
  let E := fun s => X s-Z s
  let source := fun r => (c r-d r)*a (Z r)
  let J := fun s => J₁ s-J₂ s-(∫ r in (0:ℝ)..s, source r)
  have hCa : Continuous a := continuous_iff_continuousAt.mpr (fun z => (hDa z).continuousAt)
  have hSource : Continuous source := (hc.sub hd).mul (hCa.comp hZ)
  have hJ : Continuous J := (hJ₁.sub hJ₂).sub
    (intervalIntegral.continuous_primitive (fun s t => hSource.intervalIntegrable s t) 0)
  obtain ⟨A,hCA,hA₀,hFactor⟩ := exists_lampertiPath_damping hDa hCa' hX hZ hc hNonneg hc₀
  have hEq (s : ℝ) (hs : 0 ≤ s) : E s = J s-(∫ r in (0:ℝ)..s, A r*E r) := by
    have hMerge : (∫ r in (0:ℝ)..s, c r*a (X r))-(∫ r in (0:ℝ)..s, d r*a (Z r)) =
        (∫ r in (0:ℝ)..s, source r)+(∫ r in (0:ℝ)..s, A r*E r) := by
      have hi₁ : IntervalIntegrable (fun r => c r*a (X r)) volume 0 s :=
        (hc.mul (hCa.comp hX)).intervalIntegrable _ _
      have hi₂ : IntervalIntegrable (fun r => d r*a (Z r)) volume 0 s :=
        (hd.mul (hCa.comp hZ)).intervalIntegrable _ _
      have hiE : IntervalIntegrable (fun r => A r*E r) volume 0 s :=
        (hCA.mul (hX.sub hZ)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi₁ hi₂,
        ← intervalIntegral.integral_add (hSource.intervalIntegrable _ _) hiE]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [source,E]
      rw [← hFactor]
      ring
    dsimp only [E,J]
    rw [hEq₁ s hs,hEq₂ s hs]
    linarith only [hMerge]
  exact abs_dampedVolterra_response_le hCA hJ (hX.sub hZ) hEq ht (fun s _ => hA₀ s) hInput

end DufetelleMath.MathematicalFinance
