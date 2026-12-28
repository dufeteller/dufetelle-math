/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherSobolevCurrents
import DufetelleMath.MathematicalFinance.TangentTimeContinuation
import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyEmbedding

/-! Compatibility with the weak energy operators and injectivity on the higher graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev Smooth := smoothPeriodicFunctions 1 1
private abbrev HigherForm (s : ℕ) := periodicSobolevHn 1 1 (s + 2) →L[ℝ] periodicSobolevHn 1 1 s

local instance (s : ℕ) : NormedAddCommGroup (HigherForm s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (periodicSobolevHn 1 1 (s + 2))
    (periodicSobolevHn 1 1 s) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The strong negative divergence and the weak energy form for the same
physical currents agree under the higher-to-energy embeddings. It is
enough to identify both operators on the smooth periodic core. -/
theorem tangentHigherSpatialOperator_compatible_with_energy (s : ℕ) (d : TorusLSVData)
    (B : HigherForm s) (A : periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1)
    (hB : ∀ (u : Smooth), ∃ (v : Smooth),
      v.val = (fun z => -(partialX (tangentPriceCurrent d u.val) z +
        partialY (tangentFactorCurrent d u.val) z)) ∧
      B (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v)
    (hA : ∀ (u v : Smooth),
      A (smoothPeriodicSobolevLinearJet 1 1 u) (smoothPeriodicSobolevLinearJet 1 1 v) =
        -(∫ z, v.val z * (partialX (tangentPriceCurrent d u.val) z +
          partialY (tangentFactorCurrent d u.val) z) ∂rectangleMeasure 1 1)) :
    (periodicSobolevHnToHminusOne 1 1 s).comp B =
      A.comp (periodicSobolevHnToH1 1 1 (show 1 ≤ s + 2 by omega)) := by
  let Q := periodicSobolevHnToHminusOne 1 1 s
  let R := periodicSobolevHnToH1 1 1 (show 1 ≤ s + 2 by omega)
  let X := Q.comp B
  let Y := A.comp R
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)
  let j₀ := smoothPeriodicHigherSobolevLinearMap 1 1 s
  let j₁ := smoothPeriodicSobolevLinearJet 1 1
  let ν := (cellMeasure 1).prod (cellMeasure 1)
  have em : ν = rectangleMeasure 1 1 := by
    change (cellMeasure 1).prod (cellMeasure 1) = rectangleMeasure 1 1
    rw [normalized_rectangle_measure]
    simp
  apply ContinuousLinearMap.ext
  intro u
  change X u = Y u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)).induction_on u
    (isClosed_eq X.continuous Y.continuous) fun f => ?_
  obtain ⟨w, hw, hBw⟩ := hB f
  have hRf : R (j f) = j₁ f := rfl
  apply ContinuousLinearMap.ext
  intro v
  change X (j f) v = Y (j f) v
  refine (denseRange_smoothPeriodicSobolevLinearJet 1 1).induction_on v
    (isClosed_eq (X (j f)).continuous (Y (j f)).continuous) fun g => ?_
  change Q (B (j f)) (j₁ g) = A (R (j f)) (j₁ g)
  rw [hBw, hRf, hA, periodicSobolevHnToHminusOne_apply, L2.inner_def, ← em]
  let α₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
  have ew : (j₀ w).val α₀ =ᵐ[ν] w.val := by
    change smoothPeriodicHigherSobolevJet 1 1 s w α₀ =ᵐ[(cellMeasure 1).prod (cellMeasure 1)] w.val
    simpa only [α₀, Fin.val_zero, mixedPartial, repeatedPartialX, repeatedPartialY]
      using smoothPeriodicHigherSobolevJet_coe 1 1 s w α₀
  have eg : (j₁ g).val.1 =ᵐ[ν] g.val :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 g.prop.1.continuous)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [ew, eg] with z h₁ h₂
  change ⟪(j₀ w).val α₀ z, (j₁ g).val.1 z⟫_ℝ = _
  rw [h₁,h₂,Real.inner_apply,congrFun hw z]
  ring

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Along the physical interpolation, injectivity on the energy graph
implies injectivity on the higher parabolic graph when the mixed
coefficient jets defining that graph vary jointly continuously. -/
theorem exists_injective_interpolatedTangentHigherFamily {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d)
    (hjets : ∀ (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)),
      Continuous (fun w : (↥(Icc (0 : ℝ) 1) × ↥(Icc 0 T)) × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
        mixedPartial (α.val.1.val,α.val.2.val)
          (tangentHigherSmoothCoefficients (interpolateTangentReference w.1.1 (d w.1.2))
            (hx w.1.2) (hy w.1.2) i).val w.2.val))
    (hweak : ∀ θ, (interpolatedTangentParabolicFamily hT d hy hd θ).IsInvertible) :
    ∃ B : ↥(Icc (0 : ℝ) 1) → BoundedContinuousFunction ℝ (HigherForm s),
      Continuous (fun θ => periodicHigherTimeOperatorPath 1 1 T s (B θ)) ∧
      (∀ θ t (ht : t ∈ Icc 0 T) (u : Smooth), ∃ v : Smooth,
        v.val = (fun z => -(partialX (tangentPriceCurrent (interpolateTangentReference θ (d ⟨t,ht⟩)) u.val) z +
          partialY (tangentFactorCurrent (interpolateTangentReference θ (d ⟨t,ht⟩)) u.val) z)) ∧
        B θ t (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
          smoothPeriodicHigherSobolevLinearMap 1 1 s v) ∧
      ∀ θ, Function.Injective (periodicHigherTimeOperatorPath 1 1 T s (B θ)) := by
  let P := ↥(Icc (0 : ℝ) 1)
  let C := P × ↥(Icc (0 : ℝ) T)
  let q (w : C) := interpolateTangentReference w.1 (d w.2)
  let R := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hcx : ∀ p : C, (q p).Lx = 1 := fun p => hx p.2
  have hcy : ∀ p : C, (q p).Ly = 1 := fun p => hy p.2
  have hcoeff : Continuous (fun w : C × R => tangentCurrentCoefficientVector (q w.1) w.2.val) :=
    (continuous_tangentCurrentCoefficientVector q 1 hcy hd.interpolate).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨B, _, hB, hBc⟩ := exists_continuous_tangentHigherParabolicFamily hT s q hcx hcy hjets
  refine ⟨B, hBc, hB, ?_⟩
  intro θ
  let A := tangentSpatialTimePath q hcoeff hT θ
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hcomp : ∀ᵐ t ∂μ, ∀ (v : periodicSobolevHn 1 1 (s + 2)),
      periodicSobolevHnToHminusOne 1 1 s (B θ t v) =
        A t (periodicSobolevHnToH1 1 1 (show 1 ≤ s + 2 by omega) v) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    have hA (u v : Smooth) :
        A t (smoothPeriodicSobolevLinearJet 1 1 u) (smoothPeriodicSobolevLinearJet 1 1 v) =
        -(∫ z, v.val z * (partialX (tangentPriceCurrent (q (θ,⟨t,ht'⟩)) u.val) z +
          partialY (tangentFactorCurrent (q (θ,⟨t,ht'⟩)) u.val) z) ∂rectangleMeasure 1 1) :=
      tangentSpatialTimePath_on_smooth q hcoeff hT hcx hcy θ t ht' u.val v.val
        u.prop.1 v.prop.1 u.prop.2 v.prop.2
    exact DFunLike.congr_fun
      (tangentHigherSpatialOperator_compatible_with_energy s (q (θ,⟨t,ht'⟩)) (B θ t) (A t) (hB θ t ht') hA)
  exact periodicHigherTimeOperatorPath_injective_of_energy zero_lt_one zero_lt_one hT s (B θ) A
    hcomp (hweak θ).bijective.1

end
end DufetelleMath.MathematicalFinance
