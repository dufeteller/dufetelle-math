/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianEuler
import LSV.PlanarContinuousPathLimit

/-! Adapted from LSV.Classical.WholeSpaceGaussianPathLimit for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- Continuous interpolants of the actual localized Euler scheme, with
the initial law of the same Gaussian-regularized density curve. -/
def localizedGaussianEulerContinuousLaw (H : C.Equation)
    (ε : ℝ) (m n : ℕ) : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ) :=
  (C.localizedGaussianField H ε m).eulerContinuousLaw T (n+1)
    (planarEulerMesh T n) (C.timeGaussianLaw ε 0)

theorem localizedGaussianEulerContinuousLaw_initial (H : C.Equation)
    (ε : ℝ) (m n : ℕ) :
    (C.localizedGaussianEulerContinuousLaw H ε m n).map
      (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε := by
  rw [localizedGaussianEulerContinuousLaw,
    PlanarCoefficientField.eulerContinuousLaw_initial _ _ hT.le _ _
      (planarEulerMesh_pos T hT n).ne',C.timeGaussianLaw_initial]

/-- A genuine continuous-path probability is constructed from C and its
normalized bound on the coefficient means. No tightness, path law, increment estimate or
moment of the initial price is supplied as an additional premise. This
theorem does not yet identify the martingale problem of the path limit. -/
theorem localizedGaussianEuler_exists_continuous_path_limit
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃K : ℝ,0≤K ∧ ∃P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>C.localizedGaussianEulerContinuousLaw H ε m (σ n))
        atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      (∀v : ℝ×ℝ,v=(1,0) ∨ v=(0,1) → ∀s t : Icc (0:ℝ) T,
        (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
          (v.1*(f s).1+v.2*(f s).2))^4)
          ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
          ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*(t.1-s.1)^2)) := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H  ε hε m
  obtain ⟨P,σ,hσ,hlim,hinit,hm⟩:=
    (C.localizedGaussianField H ε m).euler_exists_continuous_path_limit ε K T hε hK hT
      (hb.mono (fun t ht i=>(ht.1 i).1))
      (hb.mono (fun t ht i=>(ht.2 i).1))
      (C.localizedGaussianCovariance_elliptic H ε hε m) (C.timeGaussianLaw ε 0)
  rw [C.timeGaussianLaw_initial] at hinit
  exact ⟨K,hK,P,σ,hσ,hlim,hinit,hm⟩

end Interval.LinearCurve
end
end LSV
