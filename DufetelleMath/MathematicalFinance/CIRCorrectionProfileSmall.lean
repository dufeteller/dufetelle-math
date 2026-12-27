/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCorrectionProfile

/-! Intrinsic control of the two correction profiles despite the absence of a correlation lower bound. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "X" => (cirFactorDirections T × D × D)
local notation "V" => cirJointVarianceValue

/-- Two scalar test correlations determine both joint jets. -/
theorem IsCIRJointCorrectionProfile.unique {u : X} {f g a b : D × D}
    (h : IsCIRJointCorrectionProfile u f g) (k : IsCIRJointCorrectionProfile u a b) :
    f = a ∧ g = b := by
  have hb (t : Icc (0 : ℝ) T) (z : ℝ × ℝ) : V g.2 t z = V b.2 t z := by
    simpa only [zero_mul,zero_add] using (h.2.2 t z 0).trans (k.2.2 t z 0).symm
  have ha (t : Icc (0 : ℝ) T) (z : ℝ × ℝ) : V f.2 t z = V a.2 t z := by
    have e := (h.2.2 t z 1).trans (k.2.2 t z 1).symm
    rw [one_mul,one_mul,hb] at e
    exact add_right_cancel e
  exact ⟨Prod.ext (h.1.trans k.1.symm) (cirJointVarianceValue_ext _ _ ha),
    Prod.ext (h.2.1.trans k.2.1.symm) (cirJointVarianceValue_ext _ _ hb)⟩

variable (T s)

/-- A common smallness test on every representative of the two profiles. -/
theorem cirJointCorrectionProfile_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : X), ∀ f g : D × D, @IsCIRJointCorrectionProfile T s u f g → ‖f‖ < ε ∧ ‖g‖ < ε := by
  obtain ⟨a,b,ha,hb,ea,eb,h⟩ := exists_cirJointCorrectionProfile T s
  have h₁ := ha.continuousAt.norm.eventually (gt_mem_nhds (show ‖a 0‖ < ε by simpa only [ea,norm_zero] using hε))
  have h₂ := hb.continuousAt.norm.eventually (gt_mem_nhds (show ‖b 0‖ < ε by simpa only [eb,norm_zero] using hε))
  filter_upwards [h,h₁,h₂] with u hu hf hg f g he
  obtain ⟨rfl,rfl⟩ := he.unique hu
  exact ⟨hf,hg⟩

end DufetelleMath.MathematicalFinance
