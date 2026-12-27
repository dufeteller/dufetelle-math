/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FiniteEntropySignedFields
import LSV.StrongExistence.FiniteFullEntropySourceIdentification
import LSV.StrongExistence.ActualFullEntropyTime

/-! Exact integration of the full sampled production and source, and
the absolute mass required by the time-quadrature estimate. -/

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

namespace LSV

/-- An integrable space-time field with a stepwise spatial integral gives
the same time-tested integral as its exact finite interpolation. The sum
of absolute slice masses is bounded by the joint absolute mass. -/
theorem finiteCell_spatial_pairing (T Lx Ly τ : ℝ) {N : ℕ} (hτ : 0 < τ)
    (hT : (N:ℝ)*τ = T) (F : ℝ × (ℝ × ℝ) → ℝ)
    (U : Fin N → ℝ) (hi : Integrable F (activeRectMeasure T Lx Ly))
    (hU : ∀ᵐ t ∂activeTimeMeasure T,
      (∫ z, F (t,z) ∂rectangleMeasure Lx Ly) = finiteCellStep τ U t) :
    (∀ β : scalarCompactTests, (∫ w, β w.1*F w ∂activeRectMeasure T Lx Ly) =
      ∫ t, β t*finiteCellStep τ U t) ∧
    (∑ i, τ*|U i|) ≤ ∫ w, |F w| ∂activeRectMeasure T Lx Ly := by
  let μ := activeRectMeasure T Lx Ly
  let ν := rectangleMeasure Lx Ly
  have he (V : Fin N → ℝ) (b : ℝ → ℝ) :
      (∫ t, b t*finiteCellStep τ V t ∂activeTimeMeasure T)=
        ∫ t, b t*finiteCellStep τ V t := by
    unfold activeTimeMeasure
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [finiteCellStep_outside _ hτ.le _ t (by rwa [hT]),mul_zero]
  constructor
  · intro β
    have hc : Continuous (fun w : ℝ × (ℝ × ℝ) => β w.1) :=
      β.property.1.continuous.comp continuous_fst
    have hβ := periodicTimeTest_product_integrable T Lx Ly F hi (fun w => β w.1) hc
    have Hβ : Integrable (fun w => β w.1*F w) ((activeTimeMeasure T).prod ν) := by
      exact hβ.congr (ae_of_all _ (fun w => mul_comm (F w) (β w.1)))
    change (∫ w, β w.1*F w ∂(activeTimeMeasure T).prod ν) = _
    rw [integral_prod _ Hβ, ← he U β]
    apply integral_congr_ae
    filter_upwards [hU] with t ht
    rw [integral_const_mul,ht]
  · have hb : ∀ᵐ t ∂activeTimeMeasure T,
        finiteCellStep τ (fun i => |U i|) t ≤ ∫ z, |F (t,z)| ∂ν := by
      filter_upwards [hU,ae_restrict_mem measurableSet_Ioc] with t hU ht
      change t ∈ Ioc 0 T at ht
      rw [← hT] at ht
      obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
      simp only [finiteCellStep_on_cell _ hτ _ i t hi] at hU ⊢
      rw [← hU]
      exact abs_integral_le_integral_abs
    have hfi := (finiteCellStep_integrable τ (fun i => |U i|)).mono_measure
      (μ := activeTimeMeasure T) Measure.restrict_le_self
    have hh := integral_mono_ae hfi hi.abs.integral_prod_left hb
    have hu := he (fun i => |U i|) (fun _ => 1)
    simp only [one_mul] at hu
    rw [hu,finiteCellStep_integral _ hτ.le _] at hh
    change _ ≤ ∫ w, |F w| ∂(activeTimeMeasure T).prod ν
    rwa [integral_prod _ hi.abs]

namespace ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

def finiteEntropyProduction (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (S.finiteEntropyPriceField n w)^2+
    2*g.sampledField (n+1) g.timeRho w*S.finiteEntropyPriceField n w*S.finiteEntropyFactorField n w+
    (S.finiteEntropyFactorField n w)^2

def finiteEntropySourcePairing (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  S.finiteEntropyPriceField n w*S.finiteEntropyPriceSource n w+
    S.finiteEntropyFactorField n w*S.finiteEntropyFactorSource n w

/-- Integration of the true unabsorbed grid terms gives the terms used by
the finite time inequality, without changing either source or correlation. -/
theorem finite_full_entropy_spatial_integrals (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫ z, S.finiteEntropyProduction n (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly) =
        finiteCellStep (g.tau (n+1)) (fun i => ((S.trajectory n).D i.succ).fullConditionalDissipation) t ∧
      (∫ z, S.finiteEntropySourcePairing n (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly) =
        finiteCellStep (g.tau (n+1)) (fun i => ((S.trajectory n).D i.succ).fullConditionalSource) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change t ∈ Ioc 0 g.T at ht
  rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at ht
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
  let d := (S.trajectory n).D i.succ
  have hτ := g.tau_positive _ (Nat.succ_pos n)
  have hc (z : ℝ × ℝ) := S.finiteFullEntropySources_on_cell hg n i t hi z
  have hx : d.Lx = g.initial.Lx := (S.trajectory n).profile i.succ |>.1
  have hy : d.Ly = g.initial.Ly := (S.trajectory n).profile i.succ |>.2.1
  have he (z : ℝ × ℝ) : S.finiteEntropyProduction n (t,z) =
      d.p z*(d.A z^2+2*d.rho z*d.A z*d.B z+d.B z^2) := by
    unfold finiteEntropyProduction finiteEntropyPriceField finiteEntropyFactorField
    rw [(hc z).2.2]
    simp only [finiteCellStep_on_cell _ hτ _ i t hi]
    change (d.priceEntropyScore z)^2+2*d.rho z*d.priceEntropyScore z*d.factorEntropyScore z+
      (d.factorEntropyScore z)^2 = _
    unfold TorusLSVData.priceEntropyScore TorusLSVData.factorEntropyScore
    have hs := Real.sq_sqrt (d.pp z).le
    calc
      _ = (Real.sqrt (d.p z))^2*(d.A z^2+2*d.rho z*d.A z*d.B z+d.B z^2) := by ring
      _ = _ := by rw [hs]
  have hg' (z : ℝ × ℝ) : S.finiteEntropySourcePairing n (t,z) =
      d.p z*(d.A z*d.conditionalPriceSource z+d.B z*d.driftRem z.2) := by
    unfold finiteEntropySourcePairing finiteEntropyPriceField finiteEntropyFactorField
    rw [(hc z).1,(hc z).2.1]
    simp only [finiteCellStep_on_cell _ hτ _ i t hi]
    change d.priceEntropyScore z*(Real.sqrt (d.p z)*d.conditionalPriceSource z)+
      d.factorEntropyScore z*(Real.sqrt (d.p z)*d.driftRem z.2) = _
    unfold TorusLSVData.priceEntropyScore TorusLSVData.factorEntropyScore
    have hs := Real.sq_sqrt (d.pp z).le
    calc
      _ = (Real.sqrt (d.p z))^2*(d.A z*d.conditionalPriceSource z+d.B z*d.driftRem z.2) := by ring
      _ = _ := by rw [hs]
  constructor
  · simp only [he,finiteCellStep_on_cell _ hτ _ i t hi]
    unfold TorusLSVData.fullConditionalDissipation
    rw [hx,hy]
    symm
    exact rectIntegral_eq_product_integral _ _
      (fun z => d.p z*(d.A z^2+2*d.rho z*d.A z*d.B z+d.B z^2))
      (d.sp.continuous.mul (((d.smooth_A.continuous.pow 2).add
        (((continuous_const.mul d.srho.continuous).mul d.smooth_A.continuous).mul d.smooth_B.continuous)).add
        (d.smooth_B.continuous.pow 2)))
  · simp only [hg',finiteCellStep_on_cell _ hτ _ i t hi]
    unfold TorusLSVData.fullConditionalSource
    rw [hx,hy]
    symm
    have hA := d.smooth_aw.continuous.sqrt
    have hB : Continuous (fun z : ℝ × ℝ => d.ellX z-d.n z.1) :=
      d.smooth_ellX.continuous.sub (d.smooth_n.continuous.comp continuous_fst)
    have hC : Continuous (fun z : ℝ × ℝ => d.coeff z.1/d.a z.1) :=
      (d.smooth_coeff.continuous.div d.sa.continuous (fun x => (d.pa x).ne')).comp continuous_fst
    have hW : Continuous (fun z => (d.w z)⁻¹-1) :=      (d.smooth_w.continuous.inv₀ (fun z => (d.w_pos z).ne')).sub continuous_const
    have hsrc : Continuous d.conditionalPriceSource :=
      (d.smooth_k.continuous.neg.sub ((hA.mul hB).div_const 2)).add (((hA.mul hC).mul hW).div_const 2)
    exact rectIntegral_eq_product_integral _ _
      (fun z => d.p z*(d.A z*d.conditionalPriceSource z+d.B z*d.driftRem z.2))
      (d.sp.continuous.mul ((d.smooth_A.continuous.mul hsrc).add
        (d.smooth_B.continuous.mul (d.smooth_driftRem.continuous.comp continuous_snd))))

end ClassicalSelectedFiniteDensitySequence
end LSV
