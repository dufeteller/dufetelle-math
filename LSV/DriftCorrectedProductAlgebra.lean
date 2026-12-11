import LSV.MartingalePrimitiveProduct
import LSV.ScalarIntegralProductRule
import DufetelleMath.StochasticCalculus.DriftCorrectedProduct

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section

/-- Product rule for the actual Lebesgue primitives of two L1 fields.
No derivative of either field is assumed. -/
theorem setIntegral_primitive_product (g h:ℝ→ℝ) (t:ℝ) (ht:0≤t)
    (hg:IntegrableOn g (Ioc 0 t)) (hh:IntegrableOn h (Ioc 0 t)) :
    (∫s in Ioc 0 t,g s)*(∫s in Ioc 0 t,h s)=
      ∫s in Ioc 0 t,((∫r in Ioc 0 s,g r)*h s+(∫r in Ioc 0 s,h r)*g s) := by
  exact DufetelleMath.Analysis.setIntegral_primitive_product ht hg hh

namespace OriginalLSVCoefficientValues

def progressivePrimitive (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (U:Icc (0:ℝ) d.T→Ω→ℝ) (t:Icc (0:ℝ) d.T) (u:Ω) : ℝ :=
  ∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u

theorem progressivePrimitive_continuous (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (U:Icc (0:ℝ) d.T→Ω→ℝ) (u:Ω)
    (hi:IntegrableOn (fun s=>d.progressiveRealExtension hT U s u) (Ioc 0 d.T)) :
    Continuous (fun t=>d.progressivePrimitive hT U t u) := by
  exact DufetelleMath.Probability.progressivePrimitive_continuous hT U u hi

theorem progressivePrimitive_product (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (U V:Icc (0:ℝ) d.T→Ω→ℝ) (u:Ω) (t:Icc (0:ℝ) d.T)
    (hU:IntegrableOn (fun s=>d.progressiveRealExtension hT U s u) (Ioc 0 d.T))
    (hV:IntegrableOn (fun s=>d.progressiveRealExtension hT V s u) (Ioc 0 d.T)) :
    d.progressivePrimitive hT U t u*d.progressivePrimitive hT V t u=
      ∫s in Ioc 0 t.1,
        d.progressiveRealExtension hT (d.progressivePrimitive hT U) s u*d.progressiveRealExtension hT V s u+
        d.progressiveRealExtension hT (d.progressivePrimitive hT V) s u*d.progressiveRealExtension hT U s u := by
  exact DufetelleMath.Probability.progressivePrimitive_product hT U V u t hU hV

/-- The raw product compensation of the two centered coordinates M+A
and N+B, before removing the two finite-variation drifts. -/
def driftAddedRawProduct (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (M N U V c:Icc (0:ℝ) d.T→Ω→ℝ) (t:Icc (0:ℝ) d.T) (u:Ω) : ℝ :=
  (M t u+d.progressivePrimitive hT U t u)*(N t u+d.progressivePrimitive hT V t u)-
    ∫s in Ioc 0 t.1,
      (d.progressiveRealExtension hT M s u+d.progressiveRealExtension hT (d.progressivePrimitive hT U) s u)*
        d.progressiveRealExtension hT V s u+
      (d.progressiveRealExtension hT N s u+d.progressiveRealExtension hT (d.progressivePrimitive hT V) s u)*
        d.progressiveRealExtension hT U s u+d.progressiveRealExtension hT c s u

/-- Subtracting both drift-product martingales leaves exactly the desired
quadratic/cross compensator. The finite-variation product rule is proved
from L1 primitives rather than assumed as a stochastic-calculus identity. -/
theorem driftCorrectedProduct_eq (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (M N U V c:Icc (0:ℝ) d.T→Ω→ℝ) (u:Ω) (t:Icc (0:ℝ) d.T)
    (hM:Continuous (M · u)) (hN:Continuous (N · u))
    (hU:IntegrableOn (fun s=>d.progressiveRealExtension hT U s u) (Ioc 0 d.T))
    (hV:IntegrableOn (fun s=>d.progressiveRealExtension hT V s u) (Ioc 0 d.T))
    (hc:IntegrableOn (fun s=>d.progressiveRealExtension hT c s u) (Ioc 0 d.T)) :
    M t u*N t u-d.progressivePrimitive hT c t u=
      d.driftAddedRawProduct hT M N U V c t u-
        d.martingalePrimitiveProduct hT N U t u-d.martingalePrimitiveProduct hT M V t u := by
  have hs : Ioc (0 : ℝ) t.1 ⊆ Ioc 0 d.T := Ioc_subset_Ioc le_rfl t.2.2
  have hX : Continuous (fun s => d.progressiveRealExtension hT M s u) :=
    hM.comp (scalarTimeClamp d.T hT).continuous
  have hY : Continuous (fun s => d.progressiveRealExtension hT N s u) :=
    hN.comp (scalarTimeClamp d.T hT).continuous
  exact DufetelleMath.StochasticCalculus.driftCorrectedProduct_eq hT M N U V c u t hU hV hc
    ((hU.mono_set hs).mul_continuousOn_of_subset hY.continuousOn measurableSet_Ioc
      isCompact_Icc Ioc_subset_Icc_self)
    ((hV.mono_set hs).mul_continuousOn_of_subset hX.continuousOn measurableSet_Ioc
      isCompact_Icc Ioc_subset_Icc_self)

/-- A raw coordinate-product martingale yields the genuine compensator
of the drift-subtracted coordinates. No square or cross compensator of M,N
is assumed: only the raw generator identity is used, together with the
proved drift-product martingales. This is the bounded localized step. -/
theorem driftCorrectedProduct_martingale (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M N:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ) (hN:Martingale N ℱ μ)
    (hMc:∀u,Continuous (M · u)) (hNc:∀u,Continuous (N · u))
    (K:ℝ) (hMb:∀ᵐu∂μ,∀t,‖M t u‖≤K) (hNb:∀ᵐu∂μ,∀t,‖N t u‖≤K)
    (U V c:Icc (0:ℝ) d.T→Ω→ℝ)
    (hU:IsStronglyProgressive ℱ U) (hV:IsStronglyProgressive ℱ V) (hc:IsStronglyProgressive ℱ c)
    (hiU:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (hiV:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT V w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (hic:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT c w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (hR:Martingale (d.driftAddedRawProduct hT M N U V c) ℱ μ) :
    Martingale (fun t u=>M t u*N t u-d.progressivePrimitive hT c t u) ℱ μ := by
  exact DufetelleMath.StochasticCalculus.driftCorrectedProduct_martingale hT μ ℱ M N hM hN
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc)
    (hN.stronglyAdapted.isStronglyProgressive_of_continuous hNc)
    K hMb hNb U V c hU hV hc hiU hiV hic hR

end OriginalLSVCoefficientValues
end
end LSV
