/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianUniformStochasticResidual
import LSV.ClippedIntegralPathTightness
import LSV.TightnessUniformApproximation

/-! Adapted from LSV.Classical.WholeSpaceGaussianStoppedMartingaleTightness for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- The original stopped coordinate martingale laws are tight. A single
family of original integrals is fixed before choosing the truncation; the
SDE coordinate identity identifies all later choices with this family. -/
theorem localizedGaussian_stopped_integral_laws_isTight
    (H : C.Equation) (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (hε₁ : ∀m, ε m≤1) (n : ℕ→ℕ)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hS : ∀m,(pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m))
    (hd : ∀m,∀s:Icc (0:ℝ) T,planarKilledLaw T (P m) (2*((n m:ℝ)+1)) s≤
      (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ)))
    (i : Fin 2) (I : ℕ→C(Icc (0:ℝ) T,ℝ×ℝ)→C(Icc (0:ℝ) T,ℝ))
    (hIm : ∀m,Measurable (I m))
    (hIe : ∀m,∀ᵐu∂(P m:Measure _),∀t:Icc (0:ℝ) T,
      planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
        planarPathCoefficientIntegral ((C.localizedGaussianField H (ε m) (4*n m+3)).drift i)
          T hT.le t u+I m u t) :
    IsTightMeasureSet (range (fun m=>(P m:Measure _).map
      (fun u=>scalarStoppedPath (planarPathExit T hT.le (2*((n m:ℝ)+1)) u) (I m u)))) := by
  let : Fact ((0:ℝ)≤(pathHorizon T).T) := ⟨hT.le⟩
  let τ := fun m=>planarPathExit T hT.le (2*((n m:ℝ)+1))
  let X := fun m u=>scalarStoppedPath (τ m u) (I m u)
  have hjoint : Continuous (fun w:Icc (0:ℝ) T×C(Icc (0:ℝ) T,ℝ)=>
      scalarStoppedPath w.1 w.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun w:(Icc (0:ℝ) T×C(Icc (0:ℝ) T,ℝ))×Icc (0:ℝ) T=>
      w.1.2 (min w.2 w.1.1))
    fun_prop
  have hXm (m) : Measurable (X m) := hjoint.measurable.comp
    ((planarPathExit_measurable T hT.le _).prodMk (hIm m))
  apply isTight_of_uniform_approximation_in_probability P X hXm
  intro r δ hr hδ
  obtain ⟨K,hK⟩ := C.localizedGaussian_uniform_stochastic_residual H  r δ hr hδ
  have hex (m) := hK (ε m) (hε m) (n m) (P m) (hS m) (hd m) i
  choose W J B hW hJe hB hprob using hex
  have heq (m) : ∀ᵐu∂(P m:Measure _),J m u=I m u := by
    filter_upwards [hIe m,hJe m] with u h₀ h₁
    apply ContinuousMap.ext
    intro t
    have hh₀ := h₀ t
    have hh₁ := h₁ t
    linarith
  refine ⟨B,fun m=>(hB m).measurable_integral,?_,?_⟩
  · exact (pathHorizon T).clipped_integral_path_laws_isTight hT P
      (fun m=>relativeCompletedFiltration (P m:Measure _) (planarNaturalPathFiltration T))
      (fun m t u=>W m u t)
      (fun m s u=>(C.localizedGaussianField H (ε m) (4*n m+3)).covariance
        (if i=0 then 0 else 2) (s,u (scalarTimeClamp T hT.le s)))
      τ B (K:ℝ) (Nat.cast_nonneg K) ε hε₁ hB
  · intro m
    have hsub : ∀ᵐu∂(P m:Measure _), u∈{u | r<dist (X m u) (B m u)} →
        u∈{u | r≤‖scalarStoppedPath (τ m u) (J m u)-B m u‖} := by
      filter_upwards [heq m] with u hu
      intro h
      rw [hu]
      exact le_of_lt (by simpa only [X,dist_eq_norm] using h)
    have hb : (P m:Measure _) {u | r≤‖scalarStoppedPath (τ m u) (J m u)-B m u‖} ≤
        ENNReal.ofReal δ := by
      have hh := ENNReal.ofReal_le_ofReal (hprob m).le
      simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
    exact (measure_mono_ae hsub).trans hb

/-- The needed original integral family and its measurability are extracted
from the already constructed localized SDEs. They are not extra hypotheses
in this assembled stopped-martingale tightness result. -/
theorem localizedGaussian_exists_tight_stopped_integrals
    (H : C.Equation) (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (hε₁ : ∀m, ε m≤1) (n : ℕ→ℕ)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hS : ∀m,(pathHorizon T).HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m))
    (hd : ∀m,∀s:Icc (0:ℝ) T,planarKilledLaw T (P m) (2*((n m:ℝ)+1)) s≤
      (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ))) (i : Fin 2) :
    ∃ I : ℕ→C(Icc (0:ℝ) T,ℝ×ℝ)→C(Icc (0:ℝ) T,ℝ),
      (∀m,Measurable (I m)) ∧
      (∀m,∀ᵐu∂(P m:Measure _),∀t:Icc (0:ℝ) T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral ((C.localizedGaussianField H (ε m) (4*n m+3)).drift i)
            T hT.le t u+I m u t) ∧
      IsTightMeasureSet (range (fun m=>(P m:Measure _).map
        (fun u=>scalarStoppedPath (planarPathExit T hT.le (2*((n m:ℝ)+1)) u) (I m u)))) := by
  have hex (m) : ∃ I : C(Icc (0:ℝ) T,ℝ×ℝ)→C(Icc (0:ℝ) T,ℝ),
      Measurable I ∧ (∀ᵐu∂(P m:Measure _),∀t:Icc (0:ℝ) T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral ((C.localizedGaussianField H (ε m) (4*n m+3)).drift i)
            T hT.le t u+I u t) := by
    obtain ⟨W,B,I,J,_,_,_,hI,hJ,he⟩ := hS m
    fin_cases i
    · exact ⟨I,hI.measurable,he.mono (fun u hu t=>congrArg Prod.fst (hu t))⟩
    · exact ⟨J,hJ.measurable,he.mono (fun u hu t=>congrArg Prod.snd (hu t))⟩
  choose I hIm hIe using hex
  exact ⟨I,hIm,hIe,C.localizedGaussian_stopped_integral_laws_isTight
    H  ε hε hε₁ n P hS hd i I hIm hIe⟩

end Interval.LinearCurve
end
end LSV
