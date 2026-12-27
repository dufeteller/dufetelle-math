/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianPathLimit
import LSV.PlanarEulerMartingaleLimit

/-! Adapted from LSV.Classical.WholeSpaceGaussianMartingaleLimit for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- The localized regularization of the same Fokker--Planck curve has a
genuine continuous martingale law. Bounds, Lipschitz constants, tightness,
the limit and the five martingale identities are all produced, rather than
supplied as auxiliary premises. Identifying the positive-time marginals
with the unlocalized curve requires a separate killed-law comparison. -/
theorem localizedGaussianEuler_exists_martingale_limit
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃K : ℝ,0≤K ∧ ∃P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>C.localizedGaussianEulerContinuousLaw H ε m (σ n))
        atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      (C.localizedGaussianField H ε m).PathCovarianceMartingales T hT.le P ∧
      (∀v : ℝ×ℝ,v=(1,0) ∨ v=(0,1) → ∀s t : Icc (0:ℝ) T,
        (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
          (v.1*(f s).1+v.2*(f s).2))^4)
          ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
          ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*(t.1-s.1)^2)) := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H  ε hε m
  obtain ⟨P,σ,hσ,hlim,hinit,hmart,hm⟩:=
    (C.localizedGaussianField H ε m).euler_exists_martingale_limit ε K T hε hK hT L
      (hb.mono (fun t ht i=>(ht.1 i).1))
      (hb.mono (fun t ht i=>(ht.1 i).2))
      (hb.mono (fun t ht i=>(ht.2 i).1))
      (hb.mono (fun t ht i=>(ht.2 i).2))
      (C.localizedGaussianCovariance_elliptic H ε hε m) (C.timeGaussianLaw ε 0)
  rw [C.timeGaussianLaw_initial] at hinit
  exact ⟨K,hK,P,σ,hσ,hlim,hinit,hmart,hm⟩

end Interval.LinearCurve
end
end LSV
