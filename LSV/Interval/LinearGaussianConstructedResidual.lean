/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PlanarOriginalStoppedPiece
import LSV.Interval.LinearGaussianKilledCoefficientEquality

/-! Adapted from LSV.Classical.WholeSpaceGaussianConstructedResidual for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- Construct the truncated coordinate integral for the actual localized
SDE and bound its distance to the original stopped integral. No integral
certificate, residual identity or residual convergence is an input. -/
theorem localizedGaussian_constructed_residual
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) (n : ℕ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hS : (pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) P)
    (hd : ∀s:Icc (0:ℝ) T, planarKilledLaw T P (2*((n:ℝ)+1)) s ≤
      (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ)))
    (i : Fin 2) (K : ℝ) (hK : 0≤K) :
    let F := C.localizedGaussianField H ε (4*n+3)
    let k : Fin 3 := if i=0 then 0 else 2
    let j : Fin 4 := if i=0 then 0 else 2
    let τ := planarPathExit T hT.le (2*((n:ℝ)+1))
    let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration T)
    ∃ W I B : C(Icc (0:ℝ) T,ℝ×ℝ) → C(Icc (0:ℝ) T,ℝ),
      FiniteHorizonBrownian T hT.le (P:Measure _) ℱ (fun t u=>W u t) ∧
      (∀ᵐu∂(P:Measure _), ∀t : Icc (0:ℝ) T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral (F.drift i) T hT.le t u+I u t) ∧
      (pathHorizon T).LocalizedBracketIntegralPiece hT.le (P:Measure _) ℱ (fun t u=>W u t)
        (fun s u=>Real.sqrt (clip K (F.covariance k (s,u (scalarTimeClamp T hT.le s))-ε)+ε))
        (fun _ _=>1) τ B ∧
      Integrable (fun u=>‖scalarStoppedPath (τ u) (I u)-B u‖^2) (P:Measure _) ∧
      (∫u, ‖scalarStoppedPath (τ u) (I u)-B u‖^2 ∂(P:Measure _)) ≤
        4*(∫w, |C.generatorCoefficientVector j w-clip K (C.generatorCoefficientVector j w)|
          ∂((compactTimeMeasure T)⊗ₘ narrowContinuousKernel C.law C.continuous)) := by
  let F := C.localizedGaussianField H ε (4*n+3)
  let k : Fin 3 := if i=0 then 0 else 2
  obtain ⟨W₀,W₁,I₀,I₁,hW₀,hW₁,_,hI₀,hI₁,he⟩ := hS
  have hex : ∃ W I : C(Icc (0:ℝ) T,ℝ×ℝ) → C(Icc (0:ℝ) T,ℝ),
      FiniteHorizonBrownian T hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration T)) (fun t u=>W u t) ∧
      (pathHorizon T).IsContinuousLocalUnitClockItoIntegral hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration T)) (fun t u=>W u t)
        (fun s u=>Real.sqrt (F.covariance k (s,u (scalarTimeClamp T hT.le s)))) I ∧
      (∀ᵐu∂(P:Measure _), ∀t : Icc (0:ℝ) T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral (F.drift i) T hT.le t u+I u t) := by
    fin_cases i
    · refine ⟨W₀,I₀,hW₀,hI₀,?_⟩
      exact he.mono (fun u hu t => congrArg Prod.fst (hu t))
    · refine ⟨W₁,I₁,hW₁,hI₁,?_⟩
      exact he.mono (fun u hu t => congrArg Prod.snd (hu t))
  obtain ⟨W,I,hW,hI,heI⟩ := hex
  obtain ⟨M,hM,L,hbounds⟩ := C.localizedGaussianField_uniform_global_budget H  ε hε (4*n+3)
  have hb : ∀ᵐs∂volume, ∀z, |F.covariance k (s,z)|≤M :=
    hbounds.mono (fun s hs z => by simpa only [Real.norm_eq_abs] using (hs.2 k).1 z)
  obtain ⟨hocc,hbudget⟩ := C.localizedGaussian_diffusion_residual_occupation H ε hε n P hd
    ⟨T,hT.le,le_rfl⟩ i K hK
  obtain ⟨B,hB,hi,hmax⟩ := (pathHorizon T).planar_local_diffusion_residual_bound hT P W I hW
    (F.covariance k) (F.covariance_measurable k) M hM hb hI
    (2*((n:ℝ)+1)) K ε hK hocc
  exact ⟨W,I,B,hW,heI,hB,hi,hmax.trans (mul_le_mul_of_nonneg_left hbudget (by norm_num))⟩

end Interval.LinearCurve
end
end LSV
