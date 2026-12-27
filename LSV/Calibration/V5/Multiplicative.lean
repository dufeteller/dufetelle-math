/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Theorem
import LSV.Autonomous.Application

/-!
# Positive multiplicative volatility with a Lipschitz target (Remark 1)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries
namespace Multiplicative
variable (H : Interval.Multiplicative) {m : ℝ} (hm : 2 < m)

def data : Data where
  T := H.T
  T_pos := H.Tpos
  I := H.model.I
  isOpen := H.model.isOpen
  interval := H.model.interval
  left := 1
  right := 2
  lt := by norm_num
  segment := fun _ h => zero_lt_one.trans_le h.1
  a := H.a
  b := H.model.b
  eta := H.model.eta
  V := H.model.V
  rho := H.model.rho
  ma := H.ma
  mb := H.model.mb
  meta' := H.model.meta'
  mV := H.model.mV
  mrho := H.model.mrho
  eta_pos := H.model.eta_pos
  V_pos := H.model.V_pos
  correlation := fun _ ht _ _ _ => (H.corr _ ht _).trans_lt H.gap

def potential : Potential (data H) where
  U := (H.potential hm).U
  Ut := (H.potential hm).Ut
  Uy := (H.potential hm).Uy
  Uyy := (H.potential hm).Uyy
  R := (H.potential hm).R
  mU := (H.potential hm).mU
  mt := (H.potential hm).mt
  my := (H.potential hm).my
  myy := (H.potential hm).myy
  mR := (H.potential hm).mR
  continuous := (H.potential hm).continuous
  dt := (H.potential hm).dt
  dy := (H.potential hm).dy
  dyy := (H.potential hm).dyy
  C := (H.potential hm).C
  C_pos := (H.potential hm).C_pos
  lower := fun _ ht _ hy => (H.potential hm).one_le ht hy
  upper := (H.potential hm).upper
  proper := (H.potential hm).proper
  drift := (H.potential hm).drift
  rate := 1
  rate_pos := one_pos
  G y := exp (-(H.potential hm).c*y^2)
  integrable := (integrable_exp_neg_mul_sq (H.potential hm).c_pos).integrableOn
  majorant := fun t ht y hy => exp_le_exp.mpr (by linarith [(H.potential hm).lower t ht y hy])
  alpha := 1
  alpha_pos := one_pos
  envelope := by
    let P := H.potential hm
    obtain ⟨A,hA,h⟩ := P.envelope 1 one_pos
    refine ⟨3*A,by positivity,fun t ht y hy => ?_⟩
    have hu := P.one_le ht hy
    have hr := P.upper t ht y hy
    linarith [h t ht y hy,abs_nonneg (P.Ut (t,y)),abs_nonneg (P.Uy (t,y)),abs_nonneg (P.Uyy (t,y))]

def scale := (data H).scale.c (0,0)

def directions : Directions (data H) where
  l := H.jet.dirs.l
  aY := H.jet.dirs.aY
  kY w := H.jet.dirs.kY w / √(scale H)
  ml := H.jet.dirs.ml
  maY := H.jet.dirs.maY
  mkY := H.jet.dirs.mkY.div_const _
  logV := ae_of_all _ fun _ => ae_of_all _ fun y => sec_const univ (log (y/scale H))
  factor := by
    filter_upwards [H.jet.dirs.factor] with t ht
    filter_upwards [ht] with x hx
    refine ⟨hx.1,sec_change (hx.2.mul (sec_const _ (√(scale H))⁻¹))
      H.model.isOpen.measurableSet ?_ ?_⟩
    · intro y hy
      change _ * (√(scale H))⁻¹ = H.model.rho (t,x,y)*H.model.eta (t,x,y)*√(y/scale H)
      rw [Real.sqrt_div (show 0 ≤ y from le_of_lt hy)]
      change _ * √y * _ = _
      ring
    intro y _
    simp only [mul_zero,add_zero,div_eq_mul_inv]

theorem mixed (w : Point) : (directions H).mixed w = H.jet.dirs.mixed w := by
  have hc : 0 < scale H := (data H).scale.positive _
  change (H.jet.dirs.kY w / √(scale H)) / √(w.2.2/scale H) = H.jet.dirs.kY w / √w.2.2
  rw [Real.sqrt_div' _ hc.le,div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hc).ne']

theorem unique (μ : ProbabilityMeasure (ℝ × ℝ)) : FactorUnique (data H) μ := by
  intro Ω _ ν _ ℱ W X Y hw hX hY hXI hYI hdx hdy hx hy _ h₀
  exact H.unique ν ℱ W X Y ⟨hw.first,hw.second,hw.independent,hw.increments⟩
    hX hY hXI hYI hdx hdy hx hy h₀

end Multiplicative

end
end LSV.Calibration.V5
