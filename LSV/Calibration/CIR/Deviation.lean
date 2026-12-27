/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Curvature
import LSV.Calibration.CIR.ScalarTests

/-!
# Compact price tests obtained by subtracting the far-field partition level
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open scoped ContDiff

def supportSet := ⋃ i, Prod.fst '' tsupport ((A.test i) : ℝ × ℝ → ℝ)

omit [Fintype ι] in
theorem support_compact [Finite ι] : IsCompact A.supportSet :=
  isCompact_iUnion fun i => IsCompact.image (A.test i).property.2 continuous_fst

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem slice_outside {x : ℝ} (hx : x ∉ A.supportSet) :
    A.slice (t,v,x) = A.slice (t,0,0) := by
  have he : A.z v x = A.z 0 0 := by
    funext y
    have hz (i : ι) : A.test i (x,y) = 0 := by
      by_contra hn
      exact hx (mem_iUnion.mpr ⟨i,(x,y),subset_tsupport _ hn,rfl⟩)
    simp [z,hz]
  unfold slice
  dsimp only
  simp only [he]

def deviation (x : ℝ) := (A.slice (t,v,x)).psi - (A.slice (t,0,0)).psi

theorem dx_deviation : deriv (A.deviation t v) = fun x => A.slopeX (t,v,x) := by
  funext x
  exact ((A.psi_dx t v x).sub_const _).deriv

theorem dxx_deviation : deriv (deriv (A.deviation t v)) = fun x => A.slopeXX (t,v,x) := by
  rw [A.dx_deviation]
  exact funext fun x => (A.slopeX_diff t v x).deriv

theorem spatial_test : ContDiff ℝ 2 (A.deviation t v) ∧ HasCompactSupport (A.deviation t v) := by
  constructor
  · rw [← one_add_one_eq_two,contDiff_succ_iff_deriv,A.dx_deviation]
    refine ⟨fun x => ((A.psi_dx t v x).sub_const _).differentiableAt,by simp,?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (A.slopeX_diff t v x).differentiableAt,?_⟩
    rw [show deriv (fun x => A.slopeX (t,v,x)) = fun x => A.slopeXX (t,v,x) from
      funext fun x => (A.slopeX_diff t v x).deriv]
    exact A.continuous_slopeXX.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · apply HasCompactSupport.intro A.support_compact
    intro x hx
    rw [deviation,A.slice_outside t v hx,sub_self]

def difference (x : ℝ) := A.slopeXX (t,v,x) - A.slopeX (t,v,x)

theorem difference_eq : A.difference t v = fun x =>
    deriv (deriv (A.deviation t v)) x - deriv (A.deviation t v) x := by
  rw [A.dxx_deviation,A.dx_deviation]
  rfl

theorem difference_outside {x : ℝ} (hx : x ∉ A.supportSet) : A.difference t v x = 0 := by
  have h : A.deviation t v =ᶠ[𝓝 x] 0 := by
    filter_upwards [A.support_compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [deviation,A.slice_outside t v hy,sub_self,Pi.zero_apply]
  rw [A.difference_eq]
  dsimp only
  rw [h.deriv.deriv.eq_of_nhds,h.deriv.eq_of_nhds]
  simp

open LSV.Interval (primitive_increment)

theorem scalar_increment {d : V5.Data} (H : V5.Target d) {Q : ℝ → ProbabilityMeasure ℝ}
    (hq : V5.PriceEquation d.a d.T Q) :
    IntegrableOn (d.priceAverage Q (A.difference t v)) (Icc 0 d.T) ∧
    ∀ s ∈ Icc 0 d.T, ∀ r ∈ Icc 0 d.T, s ≤ r →
      A.Z (Q r) t v - A.Z (Q s) t v =
        ∫ u in Ioc s r, d.priceAverage Q (A.difference t v) u := by
  obtain ⟨hs,hk⟩ := A.spatial_test t v
  have hc : Continuous (A.difference t v) :=
    (A.continuous_slopeXX.sub A.continuous_slopeX).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hl : HasCompactSupport (A.difference t v) := by
    rw [A.difference_eq]
    exact hk.deriv.deriv.sub hk.deriv
  obtain ⟨C,hC⟩ := hl.exists_bound_of_continuous hc
  have hi : IntegrableOn (d.priceAverage Q (A.difference t v)) (Icc 0 d.T) :=
    H.priceAverage_integrable hq.1 (g := fun w => A.difference t v w.2)
      (hc.measurable.comp measurable_snd) le_rfl (fun _ _ => hC)
  have hh (s : ℝ) (hs' : s ∈ Icc 0 d.T) :
      A.Z (Q s) t v - (A.slice (t,0,0)).psi =
      (∫ x, A.deviation t v x ∂(Q 0 : Measure ℝ)) +
        ∫ r in Ioc 0 s, d.priceAverage Q (A.difference t v) r := by
    rw [A.difference_eq,← Price.equation H hq hs hk hs']
    unfold deviation Z
    rw [integral_sub (A.psi_integrable (Q s) t v) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  refine ⟨hi,fun s hs' r hr hsr => ?_⟩
  rw [← primitive_increment hi hs' hr hsr]
  linarith [hh s hs',hh r hr]

end Stage
end
end LSV.Calibration.CIR
