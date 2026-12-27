/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Model
import Foundations.Analysis.WeakDerivativeSections
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scalar regularity in the interval theorem

The absolutely continuous representation in (H) is equivalent to the two
local integrability conditions and the scalar distributional identity.
The joint estimate is recovered from the section estimate by Fubini.
-/

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval

/-- Neither direction requires the chosen version of the first derivative
to be continuous at every price. -/
theorem sectionDerivative_univ_iff (f D : ℝ → ℝ) :
    SectionDerivative univ f D ↔
      LocallyIntegrable f volume ∧ LocallyIntegrable D volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ x, D x * φ x) = -(∫ x, f x * deriv φ x) := by
  simp only [SectionDerivative, Measure.restrict_univ, mem_univ, forall_const]
  constructor
  · rintro ⟨F, he, hac, hd⟩
    have hc : Continuous F := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hn : uIcc (x - 1) (x + 1) ∈ 𝓝 x := by
        rw [uIcc_of_le (by linarith)]
        exact Icc_mem_nhds (by linarith) (by linarith)
      exact ((hac _ _).continuousOn x (mem_of_mem_nhds hn)).continuousAt hn
    have hD := hd.mono fun _ hx => hx.deriv
    refine ⟨hc.locallyIntegrable.congr he, ?_, ?_⟩
    · intro x
      refine ⟨Ioc (x-1) (x+1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
      exact (hac _ _).intervalIntegrable_deriv.1.congr (ae_restrict_of_ae hD)
    · intro φ hs hk
      rw [ac_weak_derivative_test hac hD φ hs hk]
      congr 1
      exact integral_congr_ae (he.mono fun x hx => congrArg (· * deriv φ x) hx)
  · rintro ⟨hf, hD, htest⟩
    obtain ⟨c, he, hac, _⟩ := weak_derivative_has_ac_representative f D hf hD htest
    exact ⟨_, he.symm, hac, (LocallyIntegrable.ae_hasDerivAt_integral hD).mono
      (fun _ hx => (hx 0).const_add c)⟩

variable {d : Model}

/-- The bound on a common space-time set, with a nonnegative constant
even when one has not recorded a separate sign condition on K. -/
theorem Target.joint_derivatives (H : Target d) :
    ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T},
      |H.ax z| + |H.axx z| ≤ max H.K 0 := by
  have he : {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T} = Icc 0 d.T ×ˢ (univ : Set ℝ) := by
    ext z
    simp
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    rfl
  have hm : MeasurableSet {z | |H.ax z| + |H.axx z| ≤ max H.K 0} := by
    simp only [← Real.norm_eq_abs]
    exact measurableSet_le (H.mx.norm.add H.mxx.norm) measurable_const
  rw [he, hvol, ← Measure.prod_restrict, Measure.restrict_univ]
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact H.sections.mono fun _ ht => ht.2.2.2.mono fun _ hx => hx.trans (le_max_left _ _)

end LSV.Interval
