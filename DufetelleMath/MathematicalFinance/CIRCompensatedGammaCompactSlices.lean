/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGammaWeakFactor
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianWeakPriceEquation
import Mathlib.MeasureTheory.Integral.Prod

/-! Compact tests and partial derivatives on the compensated positive factor strip. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace DufetelleMath.MathematicalFinance

/-- A price slice through a compactly supported joint test has compact support. -/
theorem hasCompactSupport_cirPriceSlice {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) (y : ℝ) :
    HasCompactSupport (fun x => f (x,y)) := by
  apply (hf.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hf.image continuous_fst).isClosed
  intro x hx
  by_contra hn
  exact hx (image_eq_zero_of_notMem_tsupport (fun h => hn ⟨(x,y),h,rfl⟩))

/-- A factor slice through a compact interior joint test keeps the compact interior support. -/
theorem cirFactorSlice_compact_positive_support {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f)
    (hP : tsupport f ⊆ Prod.snd ⁻¹' Ioi 0) (x : ℝ) :
    HasCompactSupport (fun y => f (x,y)) ∧ tsupport (fun y => f (x,y)) ⊆ Ioi 0 := by
  have hK := hf.image (f := Prod.snd) continuous_snd
  have hSub : tsupport (fun y => f (x,y)) ⊆ Prod.snd '' tsupport f := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hn
    exact hy (image_eq_zero_of_notMem_tsupport (fun h => hn ⟨(x,y),h,rfl⟩))
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) hSub,hSub.trans ?_⟩
  rintro y ⟨z,hz,rfl⟩
  exact hP hz

/-- The factor density times a continuous compact interior profile is integrable on the physical strip. -/
theorem integrable_cirGamma_compactJointProfile {f : ℝ × ℝ → ℝ} (hC : Continuous f)
    (hf : HasCompactSupport f) (hP : tsupport f ⊆ Prod.snd ⁻¹' Ioi 0) (ν rate : ℝ) :
    Integrable (fun z => f z*gammaPDFReal ν rate z.2) (volume.prod (volume.restrict (Ioi 0))) := by
  let F (z : ℝ × ℝ) := f z * gammaPDFReal ν rate z.2
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz : z ∈ tsupport f
    · have hG := (DufetelleMath.Probability.hasDerivAt_gammaPDFReal_interior ν rate z.2 (hP hz)).continuousAt
      exact hC.continuousAt.mul (hG.comp continuous_snd.continuousAt)
    · have hE : F =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport f) |>.mem_nhds hz] with w hw
        rw [show F w = f w * gammaPDFReal ν rate w.2 from rfl, image_eq_zero_of_notMem_tsupport hw,zero_mul]
      exact continuousAt_const.congr hE.symm
  have hK : HasCompactSupport F := hf.mul_right
  have hi : Integrable F (volume.prod volume) := hF.integrable_of_hasCompactSupport hK
  exact hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

/-- A coordinate derivative keeps the support of a compact joint test in the positive interior. -/
theorem tsupport_cirJointPartial_subset {f : ℝ × ℝ → ℝ} (e : ℝ × ℝ) :
    tsupport (fun z => fderiv ℝ f z e) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro z hz
  by_contra hc
  apply hz
  change fderiv ℝ f z e = 0
  rw [fderiv_of_notMem_tsupport ℝ hc,ContinuousLinearMap.zero_apply]

/-- The price derivative of a joint test agrees with the derivative of its price slice. -/
theorem cirPriceSlice_deriv_eq {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun z => f (z,y)) x = fderiv ℝ f (x,y) (1,0) :=
  ((hf (x,y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv

/-- The factor derivative of a joint test agrees with the derivative of its factor slice. -/
theorem cirFactorSlice_deriv_eq {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun z => f (x,z)) y = fderiv ℝ f (x,y) (0,1) :=
  ((hf (x,y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv

end DufetelleMath.MathematicalFinance
