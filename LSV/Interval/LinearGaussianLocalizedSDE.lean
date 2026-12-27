/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PathHorizon
import LSV.Interval.LinearGaussianMartingaleLimit
import LSV.PlanarPathOriginalSDE

/-! Adapted from LSV.Classical.WholeSpaceGaussianLocalizedSDE for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- A genuine weak SDE for each localized Gaussian regularization, on the
same continuous path law constructed from Euler. The five martingales and
all coefficient budgets are proved upstream from C; none is an input here.
This result does not identify positive-time marginals with the uncut curve. -/
theorem localizedGaussianEuler_exists_path_sde
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>C.localizedGaussianEulerContinuousLaw H ε m (σ n))
        atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      (C.localizedGaussianField H ε m).PathCovarianceMartingales T hT.le P ∧
      (pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε m) P := by
  let : Fact ((0:ℝ)≤(pathHorizon T).T):=⟨hT.le⟩
  obtain ⟨K₀,hK₀,P,σ,hσ,hlim,hinit,hmart,hm⟩:=
    C.localizedGaussianEuler_exists_martingale_limit H  ε hε m
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H  ε hε m
  refine ⟨P,σ,hσ,hlim,hinit,hmart,?_⟩
  exact (pathHorizon T).planar_path_martingales_original_sde hT (C.localizedGaussianField H ε m)
    ε K L hε hK (hb.mono (fun t ht i=>(ht.1 i).1))
    (hb.mono (fun t ht i=>(ht.2 i).1)) (hb.mono (fun t ht i=>(ht.2 i).2))
    (C.localizedGaussianCovariance_elliptic H ε hε m) P
    hmart.1 hmart.2.1 hmart.2.2.1 hmart.2.2.2

end Interval.LinearCurve
end
end LSV
