/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogBarrier
import LSV.Calibration.V5.PathLaw
import LSV.Interval.PathBarrier

/-!
# Compact tests obtained from the logarithmic barrier
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

open LSV.Interval (Profile UpperCut primitive plateauTest)

abbrev BarrierTest (d : Data) := LSV.Interval.FactorTest d.scalarModel

def BarrierTest.rate (J : BarrierTest d) (w : Point) :=
  J.ut (Potential.ty w) + d.b w * J.uy (Potential.ty w) +
    d.eta w^2/2 * J.uyy (Potential.ty w)

theorem realization (L : UpperCut) (P : Potential d) :
    ∃ J : BarrierTest d, ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      J.u (t,y) = L.f (P.phi (t,y)) ∧
      J.ut (t,y) = L.g (P.phi (t,y)) * (P.Ut (t,y) / P.U (t,y)) ∧
      J.uy (t,y) = L.g (P.phi (t,y)) * P.phiY (t,y) ∧
      J.uyy (t,y) = L.h (P.phi (t,y)) * P.phiY (t,y) * P.phiY (t,y) +
        L.g (P.phi (t,y)) * P.phiYY (t,y) := by
  obtain ⟨K,hk,hi,hl⟩ := P.proper (exp L.N)
  have hz (t : ℝ) (ht : t ∈ Icc 0 d.T) (y : ℝ) (hy : y ∈ d.I) (ha : y ∉ K) :
      L.N < P.phi (t,y) :=
    (Real.lt_log_iff_exp_lt (P.positive_U ht hy)).mpr (lt_of_not_ge fun h => ha (hl t ht y hy h))
  have cu : ContinuousOn P.U d.scalarModel.strip := P.continuous _ (by simp)
  have ct : ContinuousOn P.Ut d.scalarModel.strip := P.continuous _ (by simp)
  have cy : ContinuousOn P.Uy d.scalarModel.strip := P.continuous _ (by simp)
  have ce : ContinuousOn P.Uyy d.scalarModel.strip := P.continuous _ (by simp)
  have hpos : ∀ w ∈ d.scalarModel.strip, P.U w ≠ 0 := fun _ hw => (P.positive_U hw.1 hw.2).ne'
  have cp : ContinuousOn P.phi d.scalarModel.strip := cu.log hpos
  have cpy : ContinuousOn P.phiY d.scalarModel.strip := cy.div cu hpos
  have cpyy : ContinuousOn P.phiYY d.scalarModel.strip :=
    ((ce.mul cu).sub (cy.mul cy)).div (cu.pow 2) fun w hw => pow_ne_zero _ (hpos w hw)
  have cf : Continuous L.f := continuous_iff_continuousAt.mpr fun s => (L.df s).continuousAt
  have cg : Continuous L.g := continuous_iff_continuousAt.mpr fun s => (L.dg s).continuousAt
  let u := fun z => L.f (P.phi z)
  let ut := fun z => L.g (P.phi z) * (P.Ut z / P.U z)
  let uy := fun z => L.g (P.phi z) * P.phiY z
  let uyy := fun z => L.h (P.phi z) * P.phiY z * P.phiY z + L.g (P.phi z) * P.phiYY z
  have hf : Profile d.scalarModel K (d.scalarModel.fill u) := d.scalarModel.fill_profile hk hi (cf.comp_continuousOn cp)
    (fun t ht y hy ha => L.zero _ (hz t ht y hy ha))
  have ht' : Profile d.scalarModel K (d.scalarModel.fill ut) := by
    apply d.scalarModel.fill_profile hk hi ((cg.comp_continuousOn cp).mul (ct.div cu hpos))
    intro t ht y hy ha
    exact mul_eq_zero_of_left (L.vanish (hz t ht y hy ha)).2.1 _
  have hy' : Profile d.scalarModel K (d.scalarModel.fill uy) := by
    apply d.scalarModel.fill_profile hk hi ((cg.comp_continuousOn cp).mul cpy)
    intro t ht y hy ha
    exact mul_eq_zero_of_left (L.vanish (hz t ht y hy ha)).2.1 _
  have he' : Profile d.scalarModel K (d.scalarModel.fill uyy) := by
    apply d.scalarModel.fill_profile hk hi ((((L.cont.comp_continuousOn cp).mul cpy).mul cpy).add
      ((cg.comp_continuousOn cp).mul cpyy))
    intro t ht y hy ha
    obtain ⟨_,hg,he⟩ := L.vanish (hz t ht y hy ha)
    change uyy (t,y) = 0
    simp only [uyy,hg,he,zero_mul,add_zero]
  have hdt : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivWithinAt (fun s => u (s,y)) (ut (t,y)) (Icc 0 d.T) t :=
    fun t ht y hy => (L.df _).comp_hasDerivWithinAt t (P.log_derivatives ht hy).1
  have hdy : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivAt (fun z => u (t,z)) (uy (t,y)) y :=
    fun t ht y hy => (L.df _).comp y (P.log_derivatives ht hy).2.1
  have hdy' : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivAt (fun z => uy (t,z)) (uyy (t,y)) y := by
    intro t ht y hy
    obtain ⟨_,h₁,h₂⟩ := P.log_derivatives ht hy
    exact ((L.dg _).comp y h₁).mul h₂
  refine ⟨⟨K,hk,hi,_,_,_,_,hf,ht',hy',he',d.scalarModel.fill_time hdt,d.scalarModel.fill_space hk hi hf hy' hdy,
    d.scalarModel.fill_space hk hi hy' he' hdy'⟩,fun t ht y hy => ?_⟩
  exact ⟨d.scalarModel.fill_eq ht hy u,d.scalarModel.fill_eq ht hy ut,d.scalarModel.fill_eq ht hy uy,d.scalarModel.fill_eq ht hy uyy⟩

theorem Potential.primitive_profile (P : Potential d) (n : ℕ) :
    ∃ J : BarrierTest d,
      (∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, J.u (t,y) =
        primitive n (P.phi (t,y)) - primitive n (n+1)) ∧
      ∀ w ∈ d.domain, J.rate w = P.truncatedAction n w := by
  obtain ⟨J,hJ⟩ := realization (plateauTest n) P
  refine ⟨J,fun t ht y hy => (hJ t ht y hy).1,fun w hw => ?_⟩
  obtain ⟨_,ht,hy,he⟩ := hJ w.1 hw.1 w.2.2 hw.2
  rw [P.truncated_logAction_eq]
  unfold BarrierTest.rate Potential.ty
  rw [ht,hy,he]
  simp only [plateauTest]

end
end LSV.Calibration.V5
