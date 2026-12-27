/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Weight
import LSV.Calibration.CIR.PotentialGrowth
import LSV.Calibration.CIR.EntropyTest

/-!
# Actual vertical logarithmic derivative and the CIR density flux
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

variable (w : Inputs ι) (B : Barrier A.P A.U)

def g (y : ℝ) :=
  (A.testY w B y - A.U.mode.first y * A.logRatio w y) / A.U.mode.w y

variable {y : ℝ}

theorem logRatio_dy (hy : 0 < y) : HasDerivAt (A.logRatio w) (A.g w B y) y := by
  have hw := (A.U.mode.bounds hy).1
  have hd := (A.test_dy w B hy).div (A.U.mode.derivative hy) hw.ne'
  have he : A.logRatio w =ᶠ[𝓝 y] A.testEntropy w / A.U.mode.w := by
    filter_upwards [lt_mem_nhds hy] with z hz
    rw [Pi.div_apply,testEntropy,mul_div_cancel_left₀ _ (A.U.mode.bounds hz).1.ne']
  convert hd.congr_of_eventuallyEq he using 1
  unfold g testEntropy
  field_simp

theorem testY_eq (hy : 0 < y) :
    A.testY w B y = A.U.mode.w y*A.g w B y + A.U.mode.first y*A.logRatio w y := by
  rw [g,mul_div_cancel₀ _ (A.U.mode.bounds hy).1.ne',sub_add_cancel]

theorem flux_dy (hy : 0 < y) :
    HasDerivAt (fun z => z*(A.slice w).u z)
      ((A.P.ν+y*A.g w B y)*(A.slice w).u y) y := by
  let S := A.slice w
  have he (z : ℝ) (hz : 0 < z) :
      z*S.u z = S.L*(z^A.P.ν*exp (A.logRatio w z)) := by
    rw [A.logRatio_eq w hz]
    change z * (S.L*(z^(A.P.ν-1)*exp (S.exponent S.psi z))) = _
    rw [rpow_sub_one hz.ne']
    field_simp
    rfl
  have hd := ((hasDerivAt_rpow_const (p := A.P.ν) (Or.inl hy.ne')).mul
    (A.logRatio_dy w B hy).exp).const_mul S.L
  have hh : (fun z => z*S.u z) =ᶠ[𝓝 y] (fun z => S.L*(z^A.P.ν*exp (A.logRatio w z))) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact he z hz
  convert hd.congr_of_eventuallyEq hh using 1
  rw [rpow_sub_one hy.ne']
  have hu : S.u y = S.L*(y^A.P.ν*exp (A.logRatio w y))/y := by
    rw [← he y hy,mul_div_cancel_left₀ _ hy.ne']
  change (A.P.ν+y*A.g w B y)*S.u y = _
  rw [hu]
  field_simp

open Mode.Growth (bounded const inv_weight)

theorem jet_growth (φ : ι → smoothCompactTests) : A.U.mode.Growth (jet φ w) := by
  obtain ⟨K,_,h⟩ := A.jet_bound φ w
  exact bounded (jet_measurable φ w) (fun y _ => h.self_of_nhds y)

variable (hp : B.Polynomial)

include hp in
theorem testY_growth : A.U.mode.Growth (A.testY w B) :=
  ((A.jet_growth w _).sub hp.first).div_const _

include hp in
theorem testYY_growth : A.U.mode.Growth (A.testYY w B) :=
  ((A.jet_growth w _).sub hp.second).div_const _

theorem testX_growth : A.U.mode.Growth (A.testX w) :=
  ((A.jet_growth w _).sub (const _)).div_const _

theorem testXY_growth : A.U.mode.Growth (A.testXY w) :=
  (A.jet_growth w _).div_const _

include hp in
theorem logRatio_growth : A.U.mode.Growth (A.logRatio w) := by
  have h := ((((A.jet_growth w A.test).sub hp.value).sub (const (A.slice w).psi)).div_const
    w.1.val).mul inv_weight
  obtain ⟨n,C,hC,hb⟩ := h.bound
  refine ⟨?_,n,C,hC,fun y hy => ?_⟩
  · unfold logRatio
    exact ((A.slice w).measurable_u.div (measurable_const.mul (measurable_id.pow_const _))).log
  rw [A.logRatio_eq w hy]
  change |(jet A.test w y - A.U.U y - (A.slice w).psi)/(w.1.val*A.U.mode.w y)| ≤ _
  rw [← div_div,div_eq_mul_inv _ (A.U.mode.w y)]
  exact hb _ hy

include hp in
theorem g_growth : A.U.mode.Growth (A.g w B) := by
  unfold g
  simp only [div_eq_mul_inv]
  exact ((A.testY_growth w B hp).sub (A.U.mode.first_growth.mul
    (A.logRatio_growth w B hp))).mul inv_weight

end Stage

end
end LSV.Calibration.CIR
