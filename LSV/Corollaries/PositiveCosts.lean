/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.ValueRates

/-!
# Directional estimates on a common set of full measure
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

open Powers
namespace PositiveProfile
variable {d : Model} {s : Point → ℝ} {J : Sections d s} {ν γ ω : ℝ}
  {μ : ProbabilityMeasure (ℝ × ℝ)} (H : PositiveProfile J ν γ ω) (S : Series d μ ν)

def regular : Set Point :=
  {w | w ∈ d.domain ∧ |J.l w| ≤ H.C ∧ |w.2.2*J.sy w| ≤ H.C*(1+w.2.2^H.e) ∧
    |w.2.2*J.ry w| ≤ H.C*(1+w.2.2^H.e) ∧ |w.2.2*J.ly w| ≤ H.C*(1+w.2.2^H.e)}

theorem subset : H.regular ⊆ d.domain := fun _ h => h.1

theorem full : ∀ᵐ w ∂volume.restrict d.domain, w ∈ H.regular :=
  (ae_restrict_mem (domain_measurable d)).and H.derivatives

theorem weighted {f : Point → ℝ}
    (h : ∀ w ∈ H.regular, |w.2.2 * f w| ≤ H.C*(1+w.2.2^H.e)) :
    Rate H.regular (weight S.potential) (fun w => w.2.2 * f w) 0 :=
  (((poly S H.e0).scale H.C).restrict H.subset).mono
    (fun w hw => (h w hw).trans (le_abs_self _))

theorem eta_deriv {w : Point} (hw : w ∈ d.domain) :
    H.jet.sy w = (w.2.2*J.sy w + s w/2)*(√w.2.2)⁻¹ := by
  have hy := H.ypos hw
  have hs := sqrt_pos.mpr hy
  change J.sy w * √w.2.2 + s w * (1/(2*√w.2.2)) = _
  field_simp
  rw [sq_sqrt hy.le]
  ring

theorem mixed_deriv {w : Point} (hw : w ∈ d.domain) :
    H.jet.k w = (w.2.2*J.ry w*s w + d.rho w*(w.2.2*J.sy w + s w/2) +
      d.rho w*s w*(w.2.2*J.ly w)/2)*(√w.2.2)⁻¹ := by
  have hy := H.ypos hw
  have hs := sqrt_pos.mpr hy
  change J.ry w * d.eta w + d.rho w * H.jet.sy w + d.rho w * d.eta w * J.ly w / 2 = _
  rw [H.diffusion _ hw,H.eta_deriv hw]
  field_simp
  rw [sq_sqrt hy.le]
  ring

theorem sy_rate : Rate H.regular (weight S.potential)
    (fun w => w.2.2*J.sy w + s w/2) 0 :=
  (H.weighted S (fun _ hw => hw.2.2.1)).add (((H.s_rate S).restrict H.subset).divConst 2)

def costs : Costs S.potential H.jet (1/ν*(1/2)) (1/ν*ω) (1/ν*γ) where
  S := H.regular
  subset := H.subset
  full := H.full
  na := by have := nu_pos H.one_lt; positivity
  nv := mul_nonneg (one_div_nonneg.mpr (nu_pos H.one_lt).le) H.omega
  ni := mul_nonneg (one_div_nonneg.mpr (nu_pos H.one_lt).le) H.gamma
  drift := ((poly S H.m0).scale H.C).mono (fun w hw =>
    (H.absolute w hw).trans (le_abs_self _))
  diff := H.eta_rate S
  inv := H.eta_recip S
  variance := H.V_rate S
  reciprocal := H.V_recip S
  price := Rate.bounded H.C (fun _ hw => hw.2.1)
  factor := by
    apply ((H.sy_rate S).left ((invSqrt S).restrict H.subset)).mono
    intro w hw
    rw [H.eta_deriv (H.subset hw)]
  mixed := by
    have hr : Rate H.regular (weight S.potential) d.rho 0 := Rate.bounded d.rhoStar
      (fun w hw => d.correlation _ hw.1.1 _ _ hw.1.2)
    have hs := (H.s_rate S).restrict H.subset
    have h₁ := H.weighted S (f := J.ry) (fun _ hw => hw.2.2.2.1)
    have h₂ := H.weighted S (f := J.ly) (fun _ hw => hw.2.2.2.2)
    apply ((((h₁.left hs).add (hr.left (H.sy_rate S))).add
      (((hr.left hs).left h₂).divConst 2)).left ((invSqrt S).restrict H.subset)).mono
    intro w hw
    rw [H.mixed_deriv (H.subset hw)]

theorem bounds :
    ∃ B : Bounds S.potential H.jet.dirs, B.betaMax = ↑(ν / gStar γ ω) := by
  have hg : 1 ≤ gStar γ ω := le_max_left _ _
  have hg' : γ+ω ≤ gStar γ ω := le_max_right _ _
  have hp := zero_lt_one.trans_le hg
  have hn := nu_pos H.one_lt
  have hi := H.strict
  have hm : 1 < ν / gStar γ ω := (one_lt_div hp).mpr hi
  refine (H.costs S).assemble ((1+ν/gStar γ ω)/2) _ (by linarith)
    (WithTop.coe_lt_coe.mpr (by linarith)) ?_ ?_ ?_
  · field_simp
    linarith [H.one_lt]
  · field_simp
    linarith
  intro β hb hβ
  have hh := (lt_div_iff₀ hp).mp (WithTop.coe_lt_coe.mp hβ)
  have he : 0 < β := by linarith
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

end PositiveProfile

end
end LSV.Interval.Corollaries
