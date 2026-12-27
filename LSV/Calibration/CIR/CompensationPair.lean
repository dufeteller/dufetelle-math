/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationLayer

/-!
# Integrability of the two-slot kernel and its sections
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

variable {g : ℝ → ℝ} (A : Columns T R)


theorem Field.test_int (f : Field T R) (hg : Continuous g) (x : ℝ) :
    Integrable (fun z => f z * g (x-z.2)) (box T R) := by
  have hc : Continuous (fun y => g (x-y)) := by fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hc.continuousOn
  exact f.integrable.mul_bdd (hc.measurable.comp measurable_snd).aestronglyMeasurable
    (in_box.mono fun z hz => hC z.2 hz.2)

theorem kernel_int (hg : ContDiff ℝ ∞ g) (x : ℝ) : Integrable (kernel A g x) (box T R) :=
  ((A.F.test_int hg.continuous x).sub (A.H.test_int (show ContDiff ℝ ∞ (deriv g) from hg.deriv').continuous x)).fun_add
    (A.V.test_int (show ContDiff ℝ ∞ (deriv (deriv g)) from hg.deriv'.deriv').continuous x)

theorem Field.pair_int (f h : Field T R) (hg : Continuous g) :
    Integrable (fun p : Site × Site => f p.1*(h p.2*g (p.1.2-p.2.2)))
      ((box T R).prod (box T R)) := by
  have hc : Continuous (fun w : ℝ × ℝ => g (w.1-w.2)) := by fun_prop
  have hk := (isCompact_Icc (a := -R) (b := R))
  obtain ⟨C,hC⟩ := (hk.prod hk).exists_bound_of_continuousOn hc.continuousOn
  simp_rw [← mul_assoc]
  refine (f.integrable.mul_prod h.integrable).mul_bdd
    (hg.measurable.comp (measurable_fst.snd.sub measurable_snd.snd)).aestronglyMeasurable
    (c := C) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae in_box,
    Measure.quasiMeasurePreserving_snd.ae in_box] with p ha hb
  exact hC (p.1.2,p.2.2) ⟨ha.2,hb.2⟩

theorem weighted_int (f : Field T R) (hg : ContDiff ℝ ∞ g) :
    Integrable (fun p : Site × Site => f p.1*kernel A g p.1.2 p.2)
      ((box T R).prod (box T R)) := by
  simp only [kernel,mul_add,mul_sub]
  exact ((f.pair_int A.F hg.continuous).sub (f.pair_int A.H (show ContDiff ℝ ∞ (deriv g) from hg.deriv').continuous)).fun_add
    (f.pair_int A.V (show ContDiff ℝ ∞ (deriv (deriv g)) from hg.deriv'.deriv').continuous)

def pair (g : ℝ → ℝ) (z w : Site) :=
  A.F z*kernel A g z.2 w + A.H z*kernel A (deriv g) z.2 w +
    A.V z*kernel A (deriv (deriv g)) z.2 w

theorem pair_int (hg : ContDiff ℝ ∞ g) :
    Integrable (Function.uncurry (pair A g)) ((box T R).prod (box T R)) :=
  ((weighted_int A A.F hg).fun_add (weighted_int A A.H hg.deriv')).fun_add
    (weighted_int A A.V hg.deriv'.deriv')

theorem pair_formula (hg : ContDiff ℝ ∞ g) (z : Site) (E : Set Site) :
    (∫ w in E, pair A g z w ∂box T R) =
      A.F z*(∫ w in E, kernel A g z.2 w ∂box T R) +
      A.H z*(∫ w in E, kernel A (deriv g) z.2 w ∂box T R) +
      A.V z*(∫ w in E, kernel A (deriv (deriv g)) z.2 w ∂box T R) := by
  have hf := ((kernel_int A hg z.2).const_mul (A.F z)).integrableOn (s := E)
  have hh := ((kernel_int A hg.deriv' z.2).const_mul (A.H z)).integrableOn (s := E)
  have hv := ((kernel_int A hg.deriv'.deriv' z.2).const_mul (A.V z)).integrableOn (s := E)
  unfold pair
  rw [integral_add (hf.fun_add hh) hv,integral_add hf hh]
  simp only [integral_const_mul]

end Compensation

end
end LSV.Calibration.CIR
