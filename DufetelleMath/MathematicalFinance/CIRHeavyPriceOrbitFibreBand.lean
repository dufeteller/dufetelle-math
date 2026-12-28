/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProductPivotSectionPriceShift
import DufetelleMath.MathematicalFinance.CIRHeavyPivotContinuousFibreBand
import DufetelleMath.MathematicalFinance.CIRFactorMomentTracePriceDerivative

/-! Strong continuous factor bands obtained from a differentiable heavy price orbit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyOrbitFibreGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyOrbitFibreGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "w" => cirPriceBandWeight j
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "γ₀" => (gammaMeasure ν rate).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))
local notation "H" => (Lp ℝ 2 γ₀ : Type)
local notation "R" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ₁ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ₁ 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "G" => (zeroTraceTimeGraph («μ» := τ) J 0 : Type)
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift ν₀ hr j d true
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d true
local notation "F" => cirHeavyPivotSqrtFibreObservation hν hr j

omit [IsLocallyFiniteMeasure μ₁] in
/-- The heavy square-root observation transports ordinary price translations
through the isometric fibre sections. -/
theorem cirHeavyPivotSqrtFibreObservation_priceShift_ae (d : ℝ) (u : Lp ℝ 2 μ₁) :
    F (cirPriceShiftLp ν₀ hr j d true u) =ᵐ[μ] fun x => F u (x+d) := by
  let M := cirHeavyPivotSqrtFactor hν hr j
  let W := cirProductPivotSections hν hr j false
  have h := DFunLike.congr_fun (cirHeavyPivotSqrtFactor_priceShift hν hr j d) u
  change M (cirPriceShiftLp ν₀ hr j d true u) = cirPriceShiftLp ν₀ hr j d false (M u) at h
  have he : F (cirPriceShiftLp ν₀ hr j d true u) = W (cirPriceShiftLp ν₀ hr j d false (M u)) :=
    congrArg W h
  exact he ▸ cirProductPivotSections_priceShift_ae hν hr j false d (M u)

private noncomputable def scalarFibreObservation (a : H) : V →L[ℝ] R :=
  (((innerSL ℝ a).compLpL 2 μ).comp F).comp S

private noncomputable def scalarFibreTrace (hT : 0 < T) (a : H) (g : G) : C(Θ,R) := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ₁
  let M := (innerSL ℝ a).compLpL 2 μ
  let u := zeroTracePivotTrace hT.le S g
  exact ⟨fun t => M (F (u t)), M.continuous.comp ((F).continuous.comp u.continuous)⟩

private theorem scalarFibreObservation_priceShift_ae (a : H) (d : ℝ) (z : V) :
    scalarFibreObservation hν hr j a (P d z) =ᵐ[μ] fun x => scalarFibreObservation hν hr j a z (x+d) := by
  let M := (innerSL ℝ a).compLpL 2 μ
  have hw : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < w x := Real.exp_pos _
  have he : S (P d z) = cirPriceShiftLp ν₀ hr j d true (S z) := by
    apply Lp.ext
    exact (cirClosedEnergyGraph_priceShift_component_ae ν₀ hr j d true 0 z).trans
      (cirPriceShiftLp_ae ν₀ hr j d true (S z)).symm
  have hF : F (S (P d z)) =ᵐ[μ] fun x => F (S z) (x+d) := by
    rw [he]
    exact cirHeavyPivotSqrtFibreObservation_priceShift_ae hν hr j d (S z)
  have hVol : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hAC : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hBefore : ∀ᵐ x ∂μ, M (F (S z)) (x+d) = ⟪a,F (S z) (x+d)⟫_ℝ :=
    hAC.ae_le ((measurePreserving_add_right volume d).quasiMeasurePreserving.ae
      (hVol.ae_le ((innerSL ℝ a).coeFn_compLpL (F (S z)))))
  have hAfter := (innerSL ℝ a).coeFn_compLpL (F (S (P d z)))
  have hPair : (fun x => ⟪a,F (S (P d z)) x⟫_ℝ) =ᵐ[μ] fun x => ⟪a,F (S z) (x+d)⟫_ℝ :=
    hF.mono fun _ hx => congrArg (fun r : H => ⟪a,r⟫_ℝ) hx
  exact hAfter.trans (hPair.trans (EventuallyEq.symm hBefore))

private theorem scalarFibreTrace_ae (hT : 0 < T) (a : H) (g : G) :
    let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ₁
    (fun t => scalarFibreTrace hν hr j hT a g (projIcc 0 T hT.le t)) =ᵐ[τ]
      fun t => scalarFibreObservation hν hr j a (g.val.1 t) := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ₁
  let M := (innerSL ℝ a).compLpL 2 μ
  let c := scalarFibreTrace hν hr j hT a
  have hClamp : clampTimeInterval hT.le =ᵐ[τ] projIcc 0 T hT.le := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t' ht
    have ht' : t' ∈ Icc 0 T := Ioc_subset_Icc_self ht
    exact (clampTimeInterval_apply_of_mem hT.le ht').trans (projIcc_of_mem hT.le ht').symm
  have hr := (mem_timeContinuousImageGraph_iff hT.le S (zeroTracePivotTrace hT.le S g) g.val.1).mp
    (zeroTracePivotTrace_spec hT.le S g).2.1
  exact (hClamp.fun_comp (c g)).symm.trans (hr.mono fun _ he => congrArg (M.comp F) he)

/-- Differentiability of the heavy price orbit identifies the ordinary weak
price derivative of every scalar square-root-fibre trace at each date. -/
theorem cirHeavyPriceOrbit_sqrtFibre_weakTest (hT : 0 < T) (u v : G)
    (hD : HasDerivAt (fun d => cirZeroTracePriceShift hν hr j true d u) v 0)
    (a : H) (t : Θ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    (∫ x, ⟪a,F (zeroTracePivotTrace hT.le S v t) x⟫_ℝ*φ x) =
      -(∫ x, ⟪a,F (zeroTracePivotTrace hT.le S u t) x⟫_ℝ*deriv φ x) := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ₁
  let M := scalarFibreObservation hν hr j a
  let c := scalarFibreTrace hν hr j hT a
  have hw : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < w x := Real.exp_pos _
  have hWeak := continuousMomentTrace_weakPriceDerivative hT hw hp J P Q
    (fun d => hilbertPivotMass_comp_cirPriceShift hν hr j d true) M
    (scalarFibreObservation_priceShift_ae hν hr j a) u v
    (cirZeroTracePriceShift_zero_apply hν hr j true u) hD (c u) (c v)
    (scalarFibreTrace_ae hν hr j hT a u) (scalarFibreTrace_ae hν hr j hT a v) hφ hC t
  have hAC : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hU := hAC.ae_eq ((innerSL ℝ a).coeFn_compLpL (F (zeroTracePivotTrace hT.le S u t)))
  have hV := hAC.ae_eq ((innerSL ℝ a).coeFn_compLpL (F (zeroTracePivotTrace hT.le S v t)))
  exact (integral_congr_ae (hV.symm.mono fun x hx => congrArg (·*φ x) hx)).trans
    (hWeak.trans (congrArg Neg.neg (integral_congr_ae (hU.mono fun x hx => congrArg (·*deriv φ x) hx))))

/-- The physical heavy strong price derivative yields a continuous square-root
fibre band with the explicit uniform price-band and zero-trace pivot budgets. -/
theorem exists_cirHeavyPriceOrbitContinuousSquareRootFibreBand (hT : 0 < T) (u v : G)
    (hD : HasDerivAt (fun d => cirZeroTracePriceShift hν hr j true d u) v 0) :
    ∃ r : C(Θ,C(Icc j (j+1),H)), ‖r‖ ≤ (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*
      (Real.sqrt 2*max ‖u‖ ‖v‖) ∧
      ∀ t, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc j (j+1), r t ⟨x,hx⟩ = F (zeroTracePivotTrace hT.le S u t) x := by
  let U := zeroTracePivotTrace hT.le S u
  let V' := zeroTracePivotTrace hT.le S v
  have h := exists_cirHeavyPivotContinuousSquareRootFibreBand hν hr j hT.le U V'
    (zeroTracePivotTrace_spec hT.le S u).1 (zeroTracePivotTrace_spec hT.le S v).1
    (ae_of_all _ fun t => mem_weightedHilbertPriceSobolevGraph_of_weakTests _ _ _ _
      (fun a φ hφ hφC => cirHeavyPriceOrbit_sqrtFibre_weakTest hν hr j hT u v hD a
        (clampTimeInterval hT.le t) φ hφ hφC))
  have hBound (g : G) : ‖zeroTracePivotTrace hT.le S g‖ ≤ Real.sqrt 2*‖g‖ :=
    ((zeroTracePivotTrace hT.le S).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (norm_zeroTracePivotTrace_le hT.le S) (norm_nonneg g))
  refine ⟨h.choose,h.choose_spec.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),h.choose_spec.2⟩
  exact max_le ((hBound u).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)))
    ((hBound v).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)))

end DufetelleMath.MathematicalFinance
