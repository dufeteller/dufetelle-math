/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogFibre
import LSV.Calibration.V5.Sequence

/-!
# Bounding logarithmic powers by the same budget as the entropy production
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (D : Directions d) (r : ℝ)

def logDer (z : Inputs d ι) :=
  (∫ y, A.weight z y * (D.l (z.1,z.2.2,y) + rawPrice φ z y) ∂A.law z) -
    ∫ y, rawPrice φ z y ∂A.law z

theorem logDer_eq (v : ι → ℝ) (x : ℝ) :
    A.logDer φ D (A.input v x) = A.logSlope φ v D x := by
  simp only [logDer,logSlope,tiltedMean,Directions.rawSlope,A.price_first,A.first_eq]
  rfl

theorem logDer_measurable : Measurable (A.logDer φ D) := by
  have hm := D.ml.comp (by fun_prop : Measurable
    (fun w : Inputs d ι × ℝ => ((w.1.1:ℝ),w.1.2.2,w.2)))
  exact (A.law_measurable (f := fun z y => A.weight z y *
    (D.l (z.1,z.2.2,y) + rawPrice φ z y))
      (A.weight_measurable.mul (hm.add (raw_measurable φ)))).sub
        (A.law_measurable (f := rawPrice φ) (raw_measurable φ))

def logTerms (z : Inputs d ι) :=
  |log (A.mean d.normalized z)|^r + |A.logDer φ D z|^r

theorem logTerms_measurable : Measurable (A.logTerms φ D r) :=
  ((A.mean_measurable d.measurable_normalized).log.norm.pow_const _).add
    ((A.logDer_measurable φ D).norm.pow_const _)

theorem logTerms_nonneg (z : Inputs d ι) : 0 ≤ A.logTerms φ D r z := by
  unfold logTerms
  positivity

end Stage

private theorem combine {r D C U J a c t : ℝ} (hr : 1 ≤ r) (hd : 0 ≤ D)
    (hC : 0 < C) (hU : 0 < U) (hJ : 0 < J) (ha : 0 < a) (hc : c ≤ C*r) :
    1+4*(2+c) + U*(1+c+J*(a*t^2*D+c)) ≤
      (9+U+(4+U*(1+J))*C+8*U*J*a) * (r + t^2/8*D) := by
  have hr' := zero_le_one.trans hr
  have hk : 0 < 9+U+(4+U*(1+J))*C := by positivity
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 9+U by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 4+U*(1+J) by positivity),
    mul_nonneg hk.le (mul_nonneg (sq_nonneg t) hd),
    mul_nonneg (show 0 ≤ 8*U*J*a by positivity) hr']

theorem Bounds.log_budget (B : Bounds P D) (H : Target d)
    {r δ : ℝ} (hr : B.Allows r) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
      ∀ {ι : Type} [Fintype ι] (A : Stage P ι) (φ : ι → smoothCompactTests),
      A.t = t → δ ≤ t → (P.rate + 4*P.alpha)*d.T^2 ≤ A.L → ∀ v,
      let z := A.input v x
      A.logTerms φ D r z ≤ K *
        (A.mean (Potential.lift P.R) z + t^2/8*A.dissipationMean φ z) := by
  obtain ⟨C,hC,h⟩ := B.coefficient_control hr.one_lt_ratio hr.2.2
  let U : ℝ := 2^(r-1)
  let J := (δ^r)⁻¹
  let a := H.amin⁻¹ + 1
  have hU : 0 < U := by unfold U; positivity
  have hJ : 0 < J := by unfold J; positivity
  have ha : 0 < a := by have := H.amin_pos; unfold a; positivity
  refine ⟨9+U+(4+U*(1+J))*C+8*U*J*a,by positivity,?_⟩
  filter_upwards [h,B.good_sections] with t ht ht'
  filter_upwards [ht,ht'] with x hx hx'
  intro ι inst A φ hA hδ' hL v
  subst t
  let z := A.input v x
  have hi := A.law_integrable hL P.growth.1 z
  have hc := hx _ inferInstance (A.law_ac z) hi
  dsimp only at hc
  have he : A.mean d.normalized z = ∫ y, d.normalized (A.t,x,y) ∂A.law z := A.mean_law _ z
  rw [← he] at hc
  have hR : 1 ≤ A.mean (Potential.lift P.R) z := by
    rw [A.mean_law]
    have hh := integral_mono_ae (integrable_const 1) hi
      ((A.supported z).mono fun y hy => P.R_one (w := (A.t,x,y)) ⟨Ioc_subset_Icc_self A.ht,hy⟩)
    rwa [integral_const,probReal_univ,one_smul] at hh
  dsimp only
  rw [Stage.logTerms,A.logDer_eq]
  refine (A.log_conditional φ v hL H hr hδ hδ' hx' hc.2.2.1).trans
    (combine hR (A.dissipation_nonneg φ z) hC hU hJ ha ?_)
  rw [A.mean_law (Potential.lift P.R)]
  exact hc.2.2.2

end
end LSV.Calibration.V5
