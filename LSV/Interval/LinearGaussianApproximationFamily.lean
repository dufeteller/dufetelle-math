/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianKilledComparison
import LSV.Interval.LinearGaussianSpatialResidual
import LSV.Interval.LinearGaussianKilledExhaustion

/-! Adapted from LSV.Classical.WholeSpaceGaussianApproximationFamily for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- A single family of actual localized diffusions carries the initial
law, the Brownian SDE, comparison, mass exhaustion and the correct marginal
limits. This intermediate result takes convergence of the positive Euler
defect sums for each localization as input. The final theorem in this
file supplies this convergence. The path laws need no coupling. -/
theorem localizedGaussianEuler_family_with_test_martingales_of_defects
    (H : C.Equation) (ε : ℝ) (hε : 0<ε)
    (hdef : ∀n : ℕ,Tendsto
      (C.localizedGaussianEulerDestinationDefectSum H ε (4*n+3) (2*((n:ℝ)+1)))
      atTop (𝓝 0)) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,(pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) T,planarKilledLaw T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) ∧
      (∀n,∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.localizedGaussianField H ε (4*n+3)).pathGeneratorCompensated φ T hT.le)
          (planarNaturalPathFiltration T) (P n:Measure _)) := by
  classical
  have hex := fun n=>C.localizedGaussianEuler_exists_exit_dynkin_subsequence H  ε hε n
  choose P σ hσ hlim hinit hsde hdy using hex
  have hd (n : ℕ) (t : Icc (0:ℝ) T) :
      planarKilledLaw T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ)) :=
    C.localizedGaussianEuler_killed_comparison_of_defects H ε (4*n+3)
      (2*((n:ℝ)+1)) (σ n) (hσ n) (P n) (hlim n)
      ((hdef n).comp (hσ n).tendsto_atTop) t
  refine ⟨P,hinit,hsde,hd,?_,?_,?_⟩
  · exact planarPath_terminal_exit_probability_tendsto T hT.le P
      (fun n=>2*((n:ℝ)+1))
      (C.timeGaussianKilled_exhaustion H ε hε P hd hdy ⟨T,hT.le,le_rfl⟩).1
  · intro t
    exact C.timeGaussianLocalizedMarginals_converge_of_comparison H ε hε P hd hdy t
  · intro n φ hφ hcφ
    obtain ⟨K,hK,L,hb⟩ := C.localizedGaussianField_uniform_global_budget H  ε hε (4*n+3)
    exact (C.localizedGaussianField H ε (4*n+3)).euler_limit_generator_martingales
      ε K T hε hK hT L (hb.mono (fun t ht i=>(ht.1 i).1))
      (hb.mono (fun t ht i=>(ht.1 i).2)) (hb.mono (fun t ht i=>(ht.2 i).1))
      (hb.mono (fun t ht i=>(ht.2 i).2)) (C.localizedGaussianCovariance_elliptic H ε hε (4*n+3))
      (C.timeGaussianLaw ε 0) (σ n) (hσ n) (P n) (hlim n) φ hφ hcφ

/-- Retain the original interface for callers that need only the laws and
their comparison; the richer construction above carries test martingales too. -/
theorem localizedGaussianEuler_family_of_defects
    (H : C.Equation) (ε : ℝ) (hε : 0<ε)
    (hdef : ∀n : ℕ,Tendsto
      (C.localizedGaussianEulerDestinationDefectSum H ε (4*n+3) (2*((n:ℝ)+1))) atTop (𝓝 0)) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,(pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) T,planarKilledLaw T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) := by
  obtain ⟨P,hi,hs,hd,he,hm,_⟩ :=
    C.localizedGaussianEuler_family_with_test_martingales_of_defects H  ε hε hdef
  exact ⟨P,hi,hs,hd,he,hm⟩

/-- The same constructed family, with all compact-test martingales retained. -/
theorem localizedGaussianEuler_family_with_test_martingales
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,(pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) T,planarKilledLaw T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) ∧
      (∀n,∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.localizedGaussianField H ε (4*n+3)).pathGeneratorCompensated φ T hT.le)
          (planarNaturalPathFiltration T) (P n:Measure _)) :=
  C.localizedGaussianEuler_family_with_test_martingales_of_defects H  ε hε
    (fun n=>C.localizedGaussianEuler_defects_tendsto_of_near_error H  ε hε n
      (C.localizedGaussianEuler_near_error_tendsto H  ε hε n))

/-- Localized diffusion laws with the comparison and exhaustion proved
from the actual Euler kernels. -/
theorem localizedGaussianEuler_family
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,(pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) T,planarKilledLaw T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) :=
  C.localizedGaussianEuler_family_of_defects H  ε hε
    (fun n => C.localizedGaussianEuler_defects_tendsto_of_near_error H  ε hε n
      (C.localizedGaussianEuler_near_error_tendsto H  ε hε n))

end Interval.LinearCurve
end
end LSV
