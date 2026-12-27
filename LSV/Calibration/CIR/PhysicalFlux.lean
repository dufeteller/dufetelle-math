/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootPairing
import LSV.Calibration.CIR.PhysicalCurve

/-!
# Integrable physical fluxes follow from the first moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Cylinder Model point measurable_point)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference.Curve
variable {F : Reference D P μ} (h : F.Curve)


open V5 (dx dy boundedTest priceTest factorTest)
open scoped BoundedContinuousFunction

theorem generator_fluxes :
    Integrable ((D.data P).priceFlux h.p) (D.model P).cylinder ∧
    Integrable ((D.data P).driftFlux h.p) (D.model P).cylinder ∧
    Integrable ((D.data P).factorFlux h.p) (D.model P).cylinder ∧
    Integrable ((D.data P).mixedFlux h.p) (D.model P).cylinder := by
  have hd := (D.model P).ae_domain
  have ha (z : Cylinder) (hz : point z ∈ (D.data P).domain) : 0 < (D.data P).a z.1 :=
    (D.target P).amin_pos.trans_le ((D.target P).bounds _ hz.1 _).1
  have hx : Integrable ((D.data P).priceFlux h.p) (D.model P).cylinder := by
    refine h.calibrated.1.bdd_mul ((D.data P).ma.comp measurable_fst).aestronglyMeasurable
      (c := (D.target P).amax) ?_
    filter_upwards [hd] with z hz
    rw [Real.norm_of_nonneg (ha z hz).le]
    exact ((D.target P).bounds _ hz.1 _).2
  have hb : Integrable ((D.data P).driftFlux h.p) (D.model P).cylinder := by
    refine ((h.density.const_mul (P.κ*P.θ)).sub
      (h.weighted_density.const_mul P.κ)).congr (ae_of_all _ fun z => ?_)
    change P.κ*P.θ*h.p z-P.κ*(z.2*h.p z) = P.κ*(P.θ-z.2)*h.p z
    ring
  have hy : Integrable ((D.data P).factorFlux h.p) (D.model P).cylinder := by
    refine (h.weighted_density.const_mul (P.σ^2)).congr ?_
    filter_upwards [hd] with z hz
    change P.σ^2*(z.2*h.p z) = (P.σ*√z.2)^2*h.p z
    rw [mul_pow,sq_sqrt (show 0 < z.2 from hz.2).le,mul_assoc]
  have hi := sqrt_memLp_two _ hx ((hd.and h.calibrated.2).mono fun z hz =>
    mul_nonneg (ha z hz.1).le hz.2)
  have hj := sqrt_memLp_two _ hy (h.limit_nonnegative.mono fun _ hz => mul_nonneg (sq_nonneg _) hz)
  refine ⟨hx,hb,hy,(square_product hi hj).bdd_mul ((D.data P).mrho.comp measurable_point).aestronglyMeasurable
    (c := 1) ?_⟩
  filter_upwards [hd] with z hz
  rw [Real.norm_eq_abs]
  exact ((D.data P).correlation _ hz.1 _ _ hz.2).le

theorem current (g : smoothCompactTests) :
    Integrable ((D.data P).current h.p g) (D.model P).cylinder := by
  have hu {p : Cylinder → ℝ} (hi : Integrable p (D.model P).cylinder) (f : ℝ × ℝ →ᵇ ℝ) :
      Integrable (fun z => V5.Tests.lift f z*p z) (D.model P).cylinder :=
    hi.bdd_mul (f.continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
        (c := ‖f‖) (ae_of_all _ fun z => f.norm_coe_le_norm (z.1.2,z.2))
  obtain ⟨ha,hb,he,hm⟩ := h.generator_fluxes
  exact (((hu ha (priceTest g)).add (hu hb (boundedTest (dy g)))).add
    (hu he (factorTest g))).add (hu hm (boundedTest (dy (dx g))))

theorem effective_fluxes :
    ((D.data P).priceFlux h.p =ᵐ[(D.model P).cylinder] fun z =>
      Physical.variance D h.p z * h.p z) ∧
    ((D.data P).mixedFlux h.p =ᵐ[(D.model P).cylinder] fun z =>
      D.ρ z.1 * (P.σ*√z.2) * √(Physical.variance D h.p z) * h.p z) := by
  have he : (D.data P).priceFlux h.p =ᵐ[(D.model P).cylinder] fun z =>
      Physical.variance D h.p z * h.p z := by
    filter_upwards [h.identify.2] with z hz
    rw [V5.Data.priceFlux,Physical.calibrated_eq,← hz,Physical.variance]
    change D.a z.1 * (z.2 * h.p z / Physical.mean h.p z.1) = _
    ring
  refine ⟨he,?_⟩
  filter_upwards [(D.model P).ae_domain,he] with z hz hmix
  exact (D.data P).mixed_eq hz (h.nonnegative z) _
    (Physical.variance_pos D h.p hz.1 hz.2).le hmix

theorem current_eq (g : smoothCompactTests) :
    (D.data P).current h.p g =ᵐ[(D.model P).cylinder]
      fun z => h.p z * (D.data P).operator (Physical.variance D h.p z) g (point z) := by
  obtain ⟨ha,hm⟩ := h.effective_fluxes
  filter_upwards [ha,hm] with z hz hz'
  exact (D.data P).current_eq h.p g _ hz hz'

end Reference.Curve

end
end LSV.Calibration.CIR
