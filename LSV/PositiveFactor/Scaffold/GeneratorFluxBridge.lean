/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PhysicalFluxBridge
import LSV.Heston.Model.MartingaleProblem

/-! assemble the physical generator on the log cylinder and pass
bounded-continuous past observations. No continuity of the Borel coefficients
is needed. The compact martingale identity for the approximants must be
proved for their genuine G0 laws, not an independently chosen family. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- The factor drift, both diagonal covariances and the mixed covariance
are the physical coefficients evaluated at (t,x,exp z). -/
def positiveGenerator (A B C b : PositiveSpaceTime → ℝ)
    (φ : ℝ × ℝ → ℝ) (w : PositiveSpaceTime) : ℝ :=
  let z := (w.2.1,Real.exp w.2.2)
  A w*(partialX (partialX φ) z-partialX φ z)/2 +
    C w*partialY (partialX φ) z + B w*partialY (partialY φ) z/2 + b w*partialY φ z

/-- Four physical flux convergences suffice for every smooth compact test.
Only derivatives of the test function appear here. -/
theorem positive_generator_flux_L1 (T : ℝ)
    (pn An Bn Cn bn : ℕ → PositiveSpaceTime → ℝ) (p A B C b : PositiveSpaceTime → ℝ)
    (hA : FluxConvergesL1 T (fun n w => An n w*pn n w) (fun w => A w*p w))
    (hB : FluxConvergesL1 T (fun n w => Bn n w*pn n w) (fun w => B w*p w))
    (hC : FluxConvergesL1 T (fun n w => Cn n w*pn n w) (fun w => C w*p w))
    (hb : FluxConvergesL1 T (fun n w => bn n w*pn n w) (fun w => b w*p w))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    FluxConvergesL1 T
      (fun n w => positiveGenerator (An n) (Bn n) (Cn n) (bn n) φ w*pn n w)
      (fun w => positiveGenerator A B C b φ w*p w) := by
  let J := fun (i : Fin 6) (w : PositiveSpaceTime) => spatialTestJet φ i (spaceTimeExp w).2
  have hj (i : Fin 6) : Measurable (J i) :=
    (spatialTestJet_smooth φ hφ i).continuous.measurable.comp
      (measurable_snd.comp spaceTimeExp_measurable)
  have hK (i : Fin 6) : ∃ K : ℝ, ∀ w, |J i w| ≤ K := by
    obtain ⟨K,hK⟩ := (spatialTestJet_smooth φ hφ i).continuous.bounded_above_of_compact_support
      (spatialTestJet_compact φ hc i)
    exact ⟨K,fun w => by simpa only [Real.norm_eq_abs] using hK (spaceTimeExp w).2⟩
  have mulJ {fn : ℕ → PositiveSpaceTime → ℝ} {f : PositiveSpaceTime → ℝ}
      (h : FluxConvergesL1 T fn f) (i : Fin 6) :
      FluxConvergesL1 T (fun n w => J i w*fn n w) (fun w => J i w*f w) := by
    obtain ⟨K,hK⟩ := hK i
    exact h.mul_bounded (fun _ => J i) (J i) K (fun _ => hj i) (hj i)
      (fun _ => ae_of_all _ hK) (ae_of_all _ (fun _ => tendsto_const_nhds))
  have hP := ((mulJ hA 3).add ((mulJ hA 1).const_mul (-1))).const_mul (1/2)
  have hM := mulJ hC 4
  have hY := (mulJ hB 5).const_mul (1/2)
  have hD := mulJ hb 2
  have h := ((hP.add hM).add hY).add hD
  apply positive_flux_congr h
  · exact ae_of_all _ (fun w => by
      let z := (w.2.1,Real.exp w.2.2)
      let x := partialX φ z
      let xx := partialX (partialX φ) z
      let xy := partialY (partialX φ) z
      let dy := partialY φ z
      let yy := partialY (partialY φ) z
      change 1/2*(xx*(A w*p w)+(-1)*(x*(A w*p w))) + xy*(C w*p w) +
        1/2*(yy*(B w*p w)) + dy*(b w*p w) =
        (A w*(xx-x)/2 + C w*xy + B w*yy/2 + b w*dy)*p w
      ring)
  · intro n
    exact ae_of_all _ (fun w => by
      let z := (w.2.1,Real.exp w.2.2)
      let x := partialX φ z
      let xx := partialX (partialX φ) z
      let xy := partialY (partialX φ) z
      let dy := partialY φ z
      let yy := partialY (partialY φ) z
      change 1/2*(xx*(An n w*pn n w)+(-1)*(x*(An n w*pn n w))) + xy*(Cn n w*pn n w) +
        1/2*(yy*(Bn n w*pn n w)) + dy*(bn n w*pn n w) =
        (An n w*(xx-x)/2 + Cn n w*xy + Bn n w*yy/2 + bn n w*dy)*pn n w
      ring)

/-- Integral of a Borel test generator under the canonical occupation. -/
def positivePathOccupation (T : ℝ) (hT : 0 ≤ T) (Q : ProbabilityMeasure (PositivePath T)) :
    Measure PositiveSpaceTime :=
  (compactTimeMeasure T) ⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
    (planarPathMarginal_continuous T hT Q)

def positiveObservation (T : ℝ) (hT : 0 ≤ T) (φ : (ℝ × ℝ) →ᵇℝ)
    (F : PositivePath T →ᵇℝ) (s t : Icc (0 : ℝ) T)
    (f : PositiveSpaceTime → ℝ) (u : PositivePath T) : ℝ :=
  F u * (φ (u t)-φ (u s)-planarPathCoefficientIntegral f T hT t u+
    planarPathCoefficientIntegral f T hT s u)

/-- Transfer a martingale observation from the genuine approximate laws
using their strong occupation products. This applies to Borel f and fn;
continuous approximants are constructed inside the existing lemma. -/
theorem positive_borel_observation_limit (T : ℝ) (hT : 0 ≤ T)
    (Qn : ℕ → ProbabilityMeasure (PositivePath T)) (Q : ProbabilityMeasure (PositivePath T))
    (hQ : Tendsto Qn atTop (𝓝 Q))
    (pn : ℕ → PositiveSpaceTime → ℝ) (p : PositiveSpaceTime → ℝ)
    (hpm : Measurable p) (hpnm : ∀ n, Measurable (pn n))
    (hp0 : ∀ w, 0 ≤ p w) (hpn0 : ∀ n w, 0 ≤ pn n w)
    (hp : FluxConvergesL1 T pn p)
    (hocc : positivePathOccupation T hT Q =
      (positiveCylinder T).withDensity (fun w => ENNReal.ofReal (p w)))
    (hoccn : ∀ n, positivePathOccupation T hT (Qn n) =
      (positiveCylinder T).withDensity (fun w => ENNReal.ofReal (pn n w)))
    (φ : (ℝ × ℝ) →ᵇℝ) (F : PositivePath T →ᵇℝ) (s t : Icc (0 : ℝ) T)
    (fn : ℕ → PositiveSpaceTime → ℝ) (f : PositiveSpaceTime → ℝ)
    (hfm : Measurable f) (hfnm : ∀ n, Measurable (fn n))
    (hflux : FluxConvergesL1 T (fun n w => fn n w*pn n w) (fun w => f w*p w))
    (hz : ∀ n, (∫ u, positiveObservation T hT φ F s t (fn n) u ∂(Qn n : Measure _)) = 0) :
    (∫ u, positiveObservation T hT φ F s t f u ∂(Q : Measure _)) = 0 := by
  have hi : Integrable f (positivePathOccupation T hT Q) := by
    rw [hocc,integrable_withDensity_iff hpm.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    refine hflux.integrable.congr (ae_of_all _ (fun w => ?_))
    change f w * p w = f w * (ENNReal.ofReal (p w)).toReal
    rw [ENNReal.toReal_ofReal (hp0 w)]
  have hin (n : ℕ) : Integrable (fn n) (positivePathOccupation T hT (Qn n)) := by
    rw [hoccn n,integrable_withDensity_iff (hpnm n).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    refine (hflux.approximants_integrable n).congr (ae_of_all _ (fun w => ?_))
    change fn n w * pn n w = fn n w * (ENNReal.ofReal (pn n w)).toReal
    rw [ENNReal.toReal_ofReal (hpn0 n w)]
  have h := full_borel_observation_limit T hT Q Qn hQ φ F s t f fn hfm hfnm hi hin hz (fun δ hδ => by
    obtain ⟨g,hg,hgn⟩ := occupation_products_approximate_continuously (positiveCylinder T) p pn
      hpm hpnm hp0 hpn0 hp.integrable hp.approximants_integrable f fn hflux.integrable
      hflux.approximants_integrable hp.tendsto hflux.tendsto δ hδ
    refine ⟨g,?_,?_⟩
    · change (∫ w, |f w-g w| ∂positivePathOccupation T hT Q) ≤ δ
      rw [hocc]
      exact hg
    · filter_upwards [hgn] with n hn
      change (∫ w, |fn n w-g w| ∂positivePathOccupation T hT (Qn n)) ≤ δ
      rw [hoccn n]
      exact hn)
  exact h

end
end LSV.PositiveFactor.Scaffold
