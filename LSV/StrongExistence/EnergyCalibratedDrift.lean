/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyConditionalMoment
import LSV.StrongExistence.WeakCalibratedEntropyFields

/-! The drift and diffusion terms in the periodic energy entropy
identity. These fields use the original conditional variance. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace LSV

def energyPriceVariance (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (d w.1).a w.2.1*(d w.1).V w.2/M (w.1,w.2.1)

def energyMixedVariance (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (d w.1).classicalMixedKernel w.2/Real.sqrt (M (w.1,w.2.1))

def energyPriceDriftBase (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let f := fun z : ℝ × ℝ => (d w.1).a z.1*(d w.1).V z
  (partialX f w.2+f w.2)/M (w.1,w.2.1)/2+
    partialY (d w.1).classicalMixedKernel w.2/Real.sqrt (M (w.1,w.2.1))

def energyPriceDrift (d : ℝ → PeriodicLSVCoefficients) (M m : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  energyPriceDriftBase d M w-energyPriceVariance d M w*m (w.1,w.2.1)/2

def energyFactorDrift (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  partialY (fun z : ℝ × ℝ => ((d w.1).eta z.2)^2) w.2/2-(d w.1).b w.2.2

/-- The price drift has exactly the logarithmic-moment term of (15.39). -/
theorem energyPriceDrift_eq (d : ℝ → PeriodicLSVCoefficients) (M m : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) :
    energyPriceDrift d M m w =
      energyPriceVariance d M w/2*
        (deriv (d w.1).a w.2.1/(d w.1).a w.2.1+
          partialX (d w.1).V w.2/(d w.1).V w.2+1-m (w.1,w.2.1))+
      partialY (d w.1).classicalMixedKernel w.2/Real.sqrt (M (w.1,w.2.1)) := by
  unfold energyPriceDrift energyPriceDriftBase energyPriceVariance
  dsimp only
  rw [PeriodicLSVCoefficients.partialX_priceKernel]
  ring

/-- Twice the two currents of (15.42), in the weak divergence
convention used by the energy theorem. -/
theorem CalibratedDensityFields.energy_current_eq (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (M m : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) :
    (p.priceFluxDerivative d M m w+p.priceFlux d M w+2*p.mixedFluxDerivative d M w) =
        energyPriceVariance d M w*p.priceDerivative w+
          2*energyMixedVariance d M w*p.factorDerivative w+2*energyPriceDrift d M m w*p.density w ∧
    (p.factorFluxDerivative d w-2*p.driftFlux d w) =
        ((d w.1).eta w.2.2)^2*p.factorDerivative w+2*energyFactorDrift d w*p.density w := by
  constructor
  · unfold priceFluxDerivative priceFlux mixedFluxDerivative energyPriceVariance energyMixedVariance
      energyPriceDrift energyPriceDriftBase
    dsimp only [energyPriceVariance]
    ring
  · unfold factorFluxDerivative driftFlux energyFactorDrift
    ring

/-- The covariance between the price and the factor has the book's
coefficient, since the conditional variance is shared by the two forms. -/
theorem energyMixedVariance_eq (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) :
    energyMixedVariance d M w=(d w.1).rho w.2*(d w.1).eta w.2.2*Real.sqrt (energyPriceVariance d M w) := by
  unfold energyMixedVariance energyPriceVariance PeriodicLSVCoefficients.classicalMixedKernel
  rw [Real.sqrt_div (mul_pos ((d w.1).pa _) ((d w.1).pV _)).le]
  ring

theorem energy_quadratic_lower {κ A η ρ ρstar x y : ℝ}
    (hA : κ ≤ A) (hη : κ ≤ η^2) (hκ : 0 ≤ κ) (hρ : |ρ| ≤ ρstar) (hs : ρstar ≤ 1) :
    ((1-ρstar)*κ/2)*(x^2+y^2) ≤ (A*x^2+2*(ρ*η*Real.sqrt A)*x*y+η^2*y^2)/2 := by
  have hh := correlation_coercivity_uniform ρ ρstar (Real.sqrt A*x) (η*y) hρ
  rw [mul_pow,Real.sq_sqrt (hκ.trans hA),mul_pow] at hh
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg x))
      (mul_le_mul_of_nonneg_right hη (sq_nonneg y))) (sub_nonneg.mpr hs)
  nlinarith only [h,hh]

private theorem energy_memLp_top_bound {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (f : Z → ℝ) (hf : MemLp f ∞ μ) : ∃ B : ℝ≥0, ∀ᵐ z ∂μ, |f z|≤B := by
  have E := hf.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at E
  obtain ⟨B,hB⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 E
  have hh : ∀ᵐ z ∂μ, ‖f z‖₊≤B := hB
  exact ⟨B,hh.mono (fun z hz => by
    have hh : ‖f z‖≤(B:ℝ) := NNReal.coe_le_coe.mpr hz
    rwa [Real.norm_eq_abs] at hh)⟩

/-- Smooth elliptic coefficients give bounded diffusion terms and
bounded drift coefficients apart from the logarithmic-moment term. -/
theorem calibrated_energy_coefficient_bounds {T Lx Ly v₀ : ℝ}
    (d : ℝ → PeriodicLSVCoefficients) (M m : ℝ × ℝ → ℝ)
    (hT : 0 < T) (hv₀ : 0 < v₀) (hd : SmoothPeriodicCoefficientFamily d T)
    (hM : AEStronglyMeasurable M (activePriceMeasure T Lx))
    (hML : ∀ᵐ tx ∂activePriceMeasure T Lx, v₀≤M tx)
    (hm : AEStronglyMeasurable m (activePriceMeasure T Lx)) :
    let μ := activeRectMeasure T Lx Ly
    MemLp (energyPriceVariance d M) ∞ μ ∧ MemLp (energyMixedVariance d M) ∞ μ ∧
    MemLp (fun w => ((d w.1).eta w.2.2)^2) ∞ μ ∧
    AEStronglyMeasurable (energyPriceDrift d M m) μ ∧ AEStronglyMeasurable (energyFactorDrift d) μ ∧
    ∃ B : ℝ, ∀ᵐ w ∂μ,
      |energyPriceDrift d M m w|≤B*(1+|m (w.1,w.2.1)|) ∧
      |energyFactorDrift d w|≤B*(1+|m (w.1,w.2.1)|) := by
  intro μ
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let a := fun w : ℝ × (ℝ × ℝ) => (d w.1).a w.2.1*(d w.1).V w.2
  let ax := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => a (w.1,z)) w.2
  let C := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalMixedKernel w.2
  let Cy := fun w : ℝ × (ℝ × ℝ) => partialY (d w.1).classicalMixedKernel w.2
  let H := fun w : ℝ × (ℝ × ℝ) => ((d w.1).eta w.2.2)^2
  let b := fun w : ℝ × (ℝ × ℝ) => (d w.1).b w.2.2
  let I := fun w : ℝ × (ℝ × ℝ) => (M (w.1,w.2.1))⁻¹
  let Iroot := fun w : ℝ × (ℝ × ℝ) => (Real.sqrt (M (w.1,w.2.1)))⁻¹
  let ml := fun w : ℝ × (ℝ × ℝ) => m (w.1,w.2.1)
  have ss : S ⊆ Icc (0:ℝ) T ×ˢ (univ : Set (ℝ × ℝ)) := fun w hw => ⟨hw.1,mem_univ _⟩
  have sa : ContDiffOn ℝ ∞ a (Icc 0 T ×ˢ univ) :=
    (hd.price.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).mul hd.variance
  have sH : ContDiffOn ℝ ∞ H (Icc 0 T ×ˢ univ) :=
    (hd.factor.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).pow 2
  have ba : MemLp a ∞ μ := memLp_top_of_continuousOn_cylinder (sa.continuousOn.mono ss)
  have bx : MemLp ax ∞ μ := memLp_top_of_continuousOn_cylinder
    ((continuousOn_spatial_fderiv hT (sa.of_le (by simp)) (1,0)).mono ss)
  have bC : MemLp C ∞ μ := memLp_top_of_continuousOn_cylinder (hd.mixedKernel.continuousOn.mono ss)
  have bCy : MemLp Cy ∞ μ := memLp_top_of_continuousOn_cylinder
    ((continuousOn_spatial_fderiv hT (hd.mixedKernel.of_le (by simp)) (0,1)).mono ss)
  have bH : MemLp H ∞ μ := memLp_top_of_continuousOn_cylinder (sH.continuousOn.mono ss)
  have hD : ContinuousOn (energyFactorDrift d) S :=
    (((continuousOn_spatial_fderiv hT (sH.of_le (by simp)) (0,1)).mono ss).div_const 2).sub
      (hd.drift.continuousOn.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
        (fun w hw => ⟨hw.1,mem_univ _⟩))
  have bD : MemLp (energyFactorDrift d) ∞ μ := memLp_top_of_continuousOn_cylinder hD
  have bI : MemLp I ∞ μ := PeriodicFisherDensity.memLp_top_price_lift
    hM.aemeasurable.inv.aestronglyMeasurable v₀⁻¹
      (hML.mono (fun w hw => by
        change ‖(M w)⁻¹‖ ≤ v₀⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hv₀.le.trans hw))]
        exact inv_anti₀ hv₀ hw))
  have bIr : MemLp Iroot ∞ μ := PeriodicFisherDensity.memLp_top_price_lift
    (Real.continuous_sqrt.comp_aestronglyMeasurable hM).aemeasurable.inv.aestronglyMeasurable
      (Real.sqrt v₀)⁻¹ (hML.mono (fun w hw => by
        change ‖(Real.sqrt (M w))⁻¹‖ ≤ (Real.sqrt v₀)⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hv₀) (Real.sqrt_le_sqrt hw)))
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have mlm : AEStronglyMeasurable ml μ :=
    hm.comp_fst.comp_quasiMeasurePreserving e.symm.quasiMeasurePreserving
  have hA : MemLp (energyPriceVariance d M) ∞ μ := by
    unfold energyPriceVariance
    exact (ba.mul (r := ∞) bI).ae_eq (ae_of_all _ (fun _ => (div_eq_mul_inv _ _).symm))
  have hC : MemLp (energyMixedVariance d M) ∞ μ := by
    unfold energyMixedVariance
    exact (bC.mul (r := ∞) bIr).ae_eq (ae_of_all _ (fun _ => (div_eq_mul_inv _ _).symm))
  have Bx : MemLp (energyPriceDriftBase d M) ∞ μ := by
    refine ((((bx.add ba).mul (r := ∞) bI).mul_const ((2:ℝ)⁻¹)).add (bCy.mul (r := ∞) bIr)).ae_eq ?_
    exact ae_of_all _ (fun w => by
      change (ax w+a w)*I w*(2:ℝ)⁻¹+Cy w*Iroot w=(ax w+a w)/M (w.1,w.2.1)/2+Cy w/Real.sqrt (M (w.1,w.2.1))
      simp only [div_eq_mul_inv,I,Iroot])
  have mx : AEStronglyMeasurable (energyPriceDrift d M m) μ := by
    change AEStronglyMeasurable (fun w => energyPriceDriftBase d M w-energyPriceVariance d M w*ml w/2) μ
    have H := (hA.aemeasurable.mul mlm.aemeasurable).div (aemeasurable_const (b := (2:ℝ)))
    exact (Bx.aemeasurable.sub H).aestronglyMeasurable
  refine ⟨hA,hC,bH,mx,bD.aestronglyMeasurable,?_⟩
  obtain ⟨A,hA⟩ := energy_memLp_top_bound _ hA
  obtain ⟨B,hB⟩ := energy_memLp_top_bound _ Bx
  obtain ⟨D,hD⟩ := energy_memLp_top_bound _ bD
  refine ⟨(A:ℝ)+(B:ℝ)+(D:ℝ),?_⟩
  filter_upwards [hA,hB,hD] with w hA hB hD
  have hA' : |energyPriceVariance d M w|/2≤(A:ℝ) :=
    (half_le_self (abs_nonneg _)).trans hA
  have hA'' : |energyPriceVariance d M w*m (w.1,w.2.1)/2|≤(A:ℝ)*|m (w.1,w.2.1)| := by
    rw [abs_div,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_mul,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hA' (abs_nonneg _)
  have h₀ : 0 ≤ (A:ℝ)+(B:ℝ)+(D:ℝ) := by positivity
  have B₀ : 0 ≤ (B:ℝ) := B.coe_nonneg
  have D₀ : 0 ≤ (D:ℝ) := D.coe_nonneg
  have hm₀ := abs_nonneg (m (w.1,w.2.1))
  constructor
  · exact (abs_sub _ _).trans ((add_le_add hB hA'').trans (by
      nlinarith only [mul_nonneg B₀ hm₀,mul_nonneg D₀ hm₀,A.coe_nonneg,D₀]))
  · exact hD.trans (by nlinarith only [mul_nonneg h₀ hm₀,A.coe_nonneg,B₀])

/-- The symmetric diffusion quadratic form appearing in (15.41). -/
def energyDiffusionQuadratic (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (gx gy : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (energyPriceVariance d M w*gx w^2+2*energyMixedVariance d M w*gx w*gy w+
    ((d w.1).eta w.2.2)^2*gy w^2)/2

private theorem abs_energy_quadratic_le {A C E X Y a c e : ℝ}
    (hA : |A|≤a) (hC : |C|≤c) (hE : |E|≤e) :
    |(A*X^2+2*C*X*Y+E*Y^2)/2|≤(a+c+e)*(X^2+Y^2) := by
  have ha := (abs_nonneg A).trans hA
  have hc := (abs_nonneg C).trans hC
  have he := (abs_nonneg E).trans hE
  have hxy : 2 * |X| * |Y|≤X^2+Y^2 := by
    nlinarith only [sq_nonneg (|X| - |Y|),sq_abs X,sq_abs Y]
  have h₁ : |A*X^2|≤a*X^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg X)]
    exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have h₂ : |2*C*X*Y|≤c*(X^2+Y^2) := by
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    calc
      _ = |C| * (2 * |X| * |Y|) := by ring
      _ ≤ c*(2 * |X| * |Y|) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ c*(X^2+Y^2) := mul_le_mul_of_nonneg_left hxy hc
  have h₃ : |E*Y^2|≤e*Y^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg Y)]
    exact mul_le_mul_of_nonneg_right hE (sq_nonneg _)
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  have h := (abs_add_le (A*X^2+2*C*X*Y) (E*Y^2)).trans
    (add_le_add (abs_add_le (A*X^2) (2*C*X*Y)) (le_rfl : |E*Y^2|≤|E*Y^2|))
  nlinarith only [h,h₁,h₂,h₃,mul_nonneg ha (sq_nonneg Y),mul_nonneg he (sq_nonneg X),
    mul_nonneg (add_nonneg (add_nonneg ha hc) he) (add_nonneg (sq_nonneg X) (sq_nonneg Y))]

/-- The calibrated diffusion has the positive coercivity of (15.40)
under the original uniform ellipticity and correlation bounds. -/
theorem calibrated_energy_quadratic_bounds {T Lx Ly a₀ v₀ v₁ η₀ ρstar : ℝ}
    (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (gx gy : ℝ × (ℝ × ℝ) → ℝ) (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (hv₁ : 0 < v₁) (hη₀ : 0 < η₀) (hρstar : ρstar < 1)
    (hm : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, M (w.1,w.2.1) ∈ Icc v₀ v₁)
    (hEll : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly,
      a₀ ≤ (d w.1).a w.2.1 ∧ v₀ ≤ (d w.1).V w.2 ∧ η₀ ≤ (d w.1).eta w.2.2 ∧ |(d w.1).rho w.2|≤ρstar)
    (hA : MemLp (energyPriceVariance d M) ∞ (activeRectMeasure T Lx Ly))
    (hC : MemLp (energyMixedVariance d M) ∞ (activeRectMeasure T Lx Ly))
    (hE : MemLp (fun w => ((d w.1).eta w.2.2)^2) ∞ (activeRectMeasure T Lx Ly))
    (hX : MemLp gx 2 (activeRectMeasure T Lx Ly)) (hY : MemLp gy 2 (activeRectMeasure T Lx Ly)) :
    let Q := energyDiffusionQuadratic d M gx gy
    Integrable Q (activeRectMeasure T Lx Ly) ∧ ∃ κ B : ℝ, 0<κ ∧
      ∀ᵐ w ∂activeRectMeasure T Lx Ly, κ*(gx w^2+gy w^2)≤Q w ∧ Q w≤B*(gx w^2+gy w^2) := by
  intro Q
  obtain ⟨A,bA⟩ := energy_memLp_top_bound _ hA
  obtain ⟨C,bC⟩ := energy_memLp_top_bound _ hC
  obtain ⟨E,bE⟩ := energy_memLp_top_bound _ hE
  let B := (A:ℝ)+(C:ℝ)+(E:ℝ)
  let κ₀ := min (a₀*v₀/v₁) (η₀^2)
  let κ := (1-ρstar)*κ₀/2
  have hκ₀ : 0 < κ₀ := by
    dsimp only [κ₀]
    exact lt_min (div_pos (mul_pos ha₀ hv₀) hv₁) (pow_pos hη₀ 2)
  have hκ : 0 < κ := div_pos (mul_pos (sub_pos.mpr hρstar) hκ₀) (by norm_num)
  have hb : ∀ᵐ w ∂activeRectMeasure T Lx Ly, |Q w|≤B*(gx w^2+gy w^2) := by
    filter_upwards [bA,bC,bE] with w h₁ h₂ h₃
    exact abs_energy_quadratic_le h₁ h₂ h₃
  have mq : AEStronglyMeasurable Q (activeRectMeasure T Lx Ly) := by
    unfold Q energyDiffusionQuadratic
    have H := ((hA.aestronglyMeasurable.mul (hX.aestronglyMeasurable.pow 2)).add
      (((hC.aestronglyMeasurable.const_mul 2).mul hX.aestronglyMeasurable).mul hY.aestronglyMeasurable)).add
      (hE.aestronglyMeasurable.mul (hY.aestronglyMeasurable.pow 2))
    exact (H.aemeasurable.div (aemeasurable_const (b := (2:ℝ)))).aestronglyMeasurable
  have iQ : Integrable Q (activeRectMeasure T Lx Ly) := by
    refine ((hX.integrable_sq.add hY.integrable_sq).const_mul B).mono' mq ?_
    filter_upwards [hb] with w hw
    change ‖Q w‖ ≤ B*(gx w^2+gy w^2)
    rwa [Real.norm_eq_abs]
  refine ⟨iQ,κ,B,hκ,?_⟩
  filter_upwards [hm,hEll,hb] with w hm hEll hB
  have hq : a₀*v₀/v₁≤energyPriceVariance d M w := by
    unfold energyPriceVariance
    exact (div_le_div_of_nonneg_left (mul_nonneg ha₀.le hv₀.le) (hv₀.trans_le hm.1) hm.2).trans
      (div_le_div_of_nonneg_right (mul_le_mul hEll.1 hEll.2.1 hv₀.le (ha₀.le.trans hEll.1))
        (hv₀.le.trans hm.1))
  have hEta : κ₀≤((d w.1).eta w.2.2)^2 :=
    (min_le_right _ _).trans (pow_le_pow_left₀ hη₀.le hEll.2.2.1 2)
  have hl := energy_quadratic_lower ((min_le_left _ _).trans hq) hEta hκ₀.le hEll.2.2.2 hρstar.le
    (x := gx w) (y := gy w)
  rw [← energyMixedVariance_eq d M w] at hl
  exact ⟨hl,(le_abs_self _).trans hB⟩

end LSV
