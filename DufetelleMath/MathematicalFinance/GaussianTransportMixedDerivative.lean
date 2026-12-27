/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores

/-! The mixed second relative density score for nonlinear Gaussian terminal transport. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The second relative density derivative is the Gaussian integration-by-parts
weight of the mixed terminal flux divided by the terminal Jacobian. -/
theorem hasDerivAt_gaussianTransportDensity_mixed_score
    {g J q A : ℝ → ℝ} {θ P P₁ P₂ Q₁ Q₂ Zkl Zgkl B : ℝ}
    (hJ : 0 < J θ)
    (hg : HasDerivAt g (-P/J θ) θ)
    (hD : HasDerivAt J (P₁-A θ*P/J θ) θ)
    (hq : HasDerivAt q (Zkl-Q₁*P/J θ) θ)
    {q₁ : ℝ → ℝ} (hQ₁ : q₁ θ = Q₁) (hq₁ : HasDerivAt q₁ (Zgkl-Q₂*P/J θ) θ)
    (hA : HasDerivAt A (P₂-B*P/J θ) θ) :
    let I := gaussianIntegrationByPartsWeight
    let j := J θ
    let x := g θ
    let Q := q θ
    let j₁ := A θ
    let A₀ := P*Q
    let A₁ := P₁*Q+P*Q₁
    let A₂ := P₂*Q+2*P₁*Q₁+P*Q₂
    let Y := A₀/j
    let Y₁ := A₁/j-A₀*j₁/j^2
    let Y₂ := A₂/j-2*A₁*j₁/j^2-A₀*B/j^2+2*A₀*j₁^2/j^3
    let flux := Zkl+I x Y Y₁
    let flux₁ := Zgkl+Y+I x Y₁ Y₂
    HasDerivAt
      (fun t => gaussianTransportDensity (g t) (J t)*
        I (g t) (q t/J t) (q₁ t/J t-q t*A t/(J t)^2))
      (gaussianTransportDensity x j*I x (flux/j) (flux₁/j-flux*j₁/j^2)) θ := by
  intro I j x Q j₁ A₀ A₁ A₂ Y Y₁ Y₂ flux flux₁
  have hQJ := hq.div hD hJ.ne'
  have hQ₁J := hq₁.div hD hJ.ne'
  have hJA := (hq.mul hA).div (hD.pow 2) (pow_ne_zero _ hJ.ne')
  have hT := ((hg.mul hQJ).sub hQ₁J).add hJA
  have hDen := hasDerivAt_gaussianTransportDensity_score hJ rfl hg hD
  have hProduct := hDen.mul hT
  convert hProduct using 1
  · funext t
    simp only [I,gaussianIntegrationByPartsWeight,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply]
    ring
  · simp only [I,j,x,Q,j₁,A₀,A₁,A₂,Y,Y₁,Y₂,flux,flux₁,gaussianIntegrationByPartsWeight,
      gaussianTransportDensity,hQ₁,Nat.cast_ofNat,Pi.add_apply,Pi.mul_apply,
      Pi.sub_apply,Pi.div_apply,Pi.pow_apply]
    field_simp [hJ.ne']
    ring

end DufetelleMath.MathematicalFinance
