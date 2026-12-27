/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianConstructedResidual

/-! Adapted from LSV.Classical.WholeSpaceGaussianUniformStochasticResidual for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- One clipping threshold works for both coordinates, every smoothing
parameter and every localized SDE law dominated before exit. All stochastic
approximants are constructed, and the residual is small uniformly in time
in probability. No initial price moment is required. -/
theorem localizedGaussian_uniform_stochastic_residual
    (H : C.Equation) (a δ : ℝ) (ha : 0<a) (hδ : 0<δ) :
    ∃ K : ℕ, ∀ ε : ℝ, 0<ε → ∀ n : ℕ,
      ∀ P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),
      (pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) P →
      (∀s:Icc (0:ℝ) T, planarKilledLaw T P (2*((n:ℝ)+1)) s ≤
        (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ))) →
      ∀ i : Fin 2,
      let F := C.localizedGaussianField H ε (4*n+3)
      let k : Fin 3 := if i=0 then 0 else 2
      let τ := planarPathExit T hT.le (2*((n:ℝ)+1))
      let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration T)
      ∃ W I B : C(Icc (0:ℝ) T,ℝ×ℝ) → C(Icc (0:ℝ) T,ℝ),
        FiniteHorizonBrownian T hT.le (P:Measure _) ℱ (fun t u=>W u t) ∧
        (∀ᵐu∂(P:Measure _), ∀t : Icc (0:ℝ) T,
          planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
            planarPathCoefficientIntegral (F.drift i) T hT.le t u+I u t) ∧
        (pathHorizon T).LocalizedBracketIntegralPiece hT.le (P:Measure _) ℱ (fun t u=>W u t)
          (fun s u=>Real.sqrt (clip (K:ℝ) (F.covariance k (s,u (scalarTimeClamp T hT.le s))-ε)+ε))
          (fun _ _=>1) τ B ∧
        (P:Measure _).real {u | a≤‖scalarStoppedPath (τ u) (I u)-B u‖} < δ := by
  have htol : 0<a^2*δ/4 := by positivity
  have he (j : Fin 4) := (C.occupation_clip_error_tendsto (C.generatorCoefficientVector j)
    (C.generatorCoefficientVector_measurable H j)
    (C.generatorCoefficientVector_integrable_occupation H j)).eventually (Iio_mem_nhds htol)
  obtain ⟨K,hK₀,hK₂⟩ := ((he 0).and (he 2)).exists
  refine ⟨K,?_⟩
  intro ε hε n P hS hd i
  obtain ⟨W,I,B,hW,heI,hB,hi,hmax⟩ := C.localizedGaussian_constructed_residual
    H  ε hε n P hS hd i (K:ℝ) (Nat.cast_nonneg K)
  refine ⟨W,I,B,hW,heI,hB,?_⟩
  have htail : (∫w, |C.generatorCoefficientVector (if i=0 then 0 else 2) w-
      clip (K:ℝ) (C.generatorCoefficientVector (if i=0 then 0 else 2) w)|
      ∂((compactTimeMeasure T)⊗ₘ narrowContinuousKernel C.law C.continuous)) < a^2*δ/4 := by
    fin_cases i
    · exact hK₀
    · exact hK₂
  have hsmall : (∫u, ‖scalarStoppedPath
      (planarPathExit T hT.le (2*((n:ℝ)+1)) u) (I u)-B u‖^2 ∂(P:Measure _)) < a^2*δ := by
    have hh := mul_lt_mul_of_pos_left htail (by norm_num : (0:ℝ)<4)
    linarith
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (P:Measure _) (fun u=>sq_nonneg ‖scalarStoppedPath
      (planarPathExit T hT.le (2*((n:ℝ)+1)) u) (I u)-B u‖)) hi (a^2)
  have hevent : {u | a^2≤‖scalarStoppedPath
      (planarPathExit T hT.le (2*((n:ℝ)+1)) u) (I u)-B u‖^2} =
      {u | a≤‖scalarStoppedPath (planarPathExit T hT.le (2*((n:ℝ)+1)) u) (I u)-B u‖} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg (scalarStoppedPath
        (planarPathExit T hT.le (2*((n:ℝ)+1)) u) (I u)-B u)]
    · intro h
      exact pow_le_pow_left₀ ha.le h 2
  rw [hevent] at hm
  by_contra! hn
  have hge := mul_le_mul_of_nonneg_left hn (sq_nonneg a)
  exact (not_lt_of_ge hge) (hm.trans_lt hsmall)

end Interval.LinearCurve
end
end LSV
