/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointVarianceJet
import DufetelleMath.MathematicalFinance.CIRUniformMarkedFactorJet
import DufetelleMath.MathematicalFinance.CIRTotalMomentTimeJet

/-! The additional denominator in the positive factor perturbation of §19.2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformEnergyMapGraphGroup cirUniformEnergyMapGraphSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (heavy : Bool)
  [localFinite : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "S[" j "]" => @cirClosedEnergyGraph_component ν rate μ[j] (localFinite j) 0
local notation "G[" j "]" => timeContinuousImageGraph hT.le S[j]
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)
local notation "W[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos

local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "R[" t "]" =>
  max 1 (Real.sqrt t) * Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ)

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)] in
include hν hr in
private theorem marked_total_integral (j : ℤ) (b e : State → ℝ)
    (he : ∀ x y, 0 < y → b (x,y) = e (x,y)) (v u : H[j])
    (hv : ∀ᵐ z ∂μ[j], v z = 1 + u z) :
    (fun x => ∫ y, (rate*y/ν)*b (x,y)*v (x,y) ∂γ) =ᵐ[volume]
      (fun x => ∫ y, (rate*y/ν)*e (x,y)*(1 + u (x,y)) ∂γ) := by
  let _ : NullSingletonClass γ := by unfold gammaMeasure; infer_instance
  have ha := cirEnergyPivot_ae_gamma_of_ae hν hr heavy j (f := v) (g := fun z => 1 + u z) hv
  refine ha.mono fun x hx => integral_congr_ae ?_
  filter_upwards [hx,ae_nonneg_gammaMeasure ν rate,(γ).ae_ne (0 : ℝ)] with y hy hn hzy
  rw [hy,he x y (lt_of_le_of_ne hn hzy.symm)]

/-- For a smooth relative variance perturbation the extra denominator is
in the uniform scalar time space, including one more square-time price derivative.
Its trace at every date uses the physical total state in the original gamma law. -/
theorem exists_cirJointVarianceDenominator (s : ℕ) (hle : T ≤ T₀)
    (e : Θ → State → ℝ) (he : ∀ t, ContDiffOn ℝ ∞ (e t) Pos) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k ≤ s+1, ∀ t x y, 0 < y → ‖iteratedDeriv k (fun r => e t (r,y)) x‖ ≤ C)
    (hc : ∀ k ≤ s+1, ∀ x y, 0 < y → Continuous (fun t => iteratedDeriv k (fun r => e t (r,y)) x))
    (u : ∀ j : ℤ, Fin (s+1) → G[j]) {B : ℝ} (hB : 0 ≤ B)
    (hNorm : ∀ j k, ‖u j k‖ ≤ B)
    (hWeak : ∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
      (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.succ).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.castSucc).val.2)
    (hPivot : ∀ (j k : ℤ) (t : Θ),
      cirEnergyPivot_changeCenter ν₀ hr heavy j k ((u j 0).val.1 t) = (u k 0).val.1 t) :
    ∃ U : cirUniformScalarPriceTimeSpace hT.le s,
      ‖U‖ ≤ cirMarkedFactorJetBound ν s C (R[T₀]+B) ∧
      ∀ (j : ℤ) (t : Θ), ∀ᵐ x : ℝ ∂volume, ((U.val j).val.1 t).val 0 x =
        ∫ y, (rate*y/ν)*e t (x,y)*(1 + (u j 0).val.1 t (x,y)) ∂γ := by
  have h₀ := exists_cirTotalMomentTimeJet hν hr hT heavy s hle u hNorm hWeak hPivot
  have h₁ := exists_cirJointVarianceJet s e he hC hb hc
  refine h₀.elim fun v hv => h₁.elim fun b h => ?_
  have hB' : 0 ≤ R[T₀]+B := add_nonneg (by positivity) hB
  have ha := exists_cirUniformMarkedFactorJet hν hr hT heavy s b h.1 hC h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 v hB' hv.1 hv.2.1 hv.2.2.1
  refine ha.elim fun U hU => ⟨U,hU.1,fun j t => ?_⟩
  have hf := cirPivotFactorPairing_marked_ae hν hr heavy j (b 0 t) (h.1 0 t)
    (h.2.1 0 t) ((v j 0).val.1 t)
  have hg := marked_total_integral hν hr heavy j (b 0 t) (e t) (h.2.2.2.2.2 t)
    ((v j 0).val.1 t) ((u j 0).val.1 t) (hv.2.2.2 j t)
  refine (hf.and hg).mono fun x hx => ?_
  exact (congrArg (fun w : W[j] => w x) (hU.2 j t)).trans (hx.1.trans hx.2)

end DufetelleMath.MathematicalFinance
