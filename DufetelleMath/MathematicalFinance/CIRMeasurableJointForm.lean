/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMeasurableLocalForm
import DufetelleMath.MathematicalFinance.CIRJointCurrentLocality
import DufetelleMath.MathematicalFinance.CIRLightFluxEquation

/-! Measurability of the joint price and covariance currents on a light energy band. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "Z" => (ℝ × ℝ)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false

/-- At fixed state and test the joint current form is measurable in time.
Only the coefficient representatives need to be jointly measurable. -/
theorem measurable_cirJointCurrentForm (a b c d L : ℝ → B)
    (ha : Field a) (hb : Field b) (hc : Field c) (hd : Field d) (hL : Field L) (u v : V) :
    Measurable (fun t => cirJointCurrentForm hν hr j (a t) (b t) (c t) (d t) (L t) u v) := by
  obtain ⟨A,hA,ea⟩ := ha
  obtain ⟨P,hP,eb⟩ := hb
  obtain ⟨C,hC,ec⟩ := hc
  obtain ⟨D,hD,ed⟩ := hd
  obtain ⟨R,hR,eL⟩ := hL
  let m (p : ℝ × Z) := Real.sqrt (rate*p.2.2/ν)
  let X (p : ℝ × Z) := A p / 2 * S[1] u p.2 + P p * m p * S[0] u p.2
  let Y (p : ℝ × Z) := C p / Real.sqrt (rate/ν) * S[1] u p.2 +
    D p * Real.sqrt p.2.2 * S[0] u p.2
  let G (p : ℝ × Z) := X p * (S[1] v p.2 + R p * m p * S[0] v p.2) + Y p * S[2] v p.2
  have hS (w : V) (i : Fin 3) : Measurable (fun p : ℝ × Z => S[i] w p.2) :=
    (Lp.stronglyMeasurable (S[i] w)).measurable.comp measurable_snd
  have hm : Measurable m := by unfold m; fun_prop
  have hX : Measurable X :=
    ((hA.div_const _).mul (hS u 1)).add ((hP.mul hm).mul (hS u 0))
  have hY : Measurable Y :=
    ((hC.div_const _).mul (hS u 1)).add ((hD.mul measurable_snd.snd.sqrt).mul (hS u 0))
  have hG : Measurable G :=
    (hX.mul ((hS v 1).add ((hR.mul hm).mul (hS v 0)))).add (hY.mul (hS v 2))
  have eq : (fun t => cirJointCurrentForm hν hr j (a t) (b t) (c t) (d t) (L t) u v) =
      fun t => ∫ z, G (t,z) ∂μ := by
    funext t
    rw [cirJointCurrentForm_apply,cirPhysicalFluxPairSource_light_integral]
    apply integral_congr_ae
    filter_upwards [cirLocalDivergencePair_ae hν hr j (a t) (b t) (c t) (d t) u,
      ea t,eb t,ec t,ed t,eL t] with z hz ha' hb' hc' hd' hL'
    rw [hz.1,hz.2,ha',hb',hc',hd',hL']
  rw [eq]
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

end DufetelleMath.MathematicalFinance
