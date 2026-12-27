/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltGammaTaylor
import DufetelleMath.MathematicalFinance.CIRMovingMarginalIncrement

/-! Quadratic zero-tilt expansion of the original-gamma moving marginal. -/

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "M" => cirClosedEnergyMarginal hν hr j heavy
local notation "F" => cirClosedEnergyFactorMoment hν hr j heavy

private theorem factorMoment_sub_profile {a b : ℝ → ℝ} (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) (u : V) :
    F ha 0 u-F hb 0 u = F (ha.sub hb) 0 u := by
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μe := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let Q := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  exact DFunLike.congr_fun (productL2FactorPairing_sub_profile w ha hb) (Q (S u))

private theorem factorMoment_smul_profile (c : ℝ) {a : ℝ → ℝ} (ha : MemLp a 2 γ) (u : V) :
    F (ha.const_smul c) 0 u = c • F ha 0 u := by
  apply Lp.ext
  have h₀ := cirClosedEnergyFactorMoment_ae hν hr j heavy (ha.const_smul c) 0 u
  have h₁ := cirClosedEnergyFactorMoment_ae hν hr j heavy ha 0 u
  filter_upwards [h₀,h₁,Lp.coeFn_smul c (F ha 0 u)] with x he hf hs
  rw [hs,Pi.smul_apply,smul_eq_mul,he,hf]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (c*a y)*S u (x,y) = c*(a y*S u (x,y))
    ring

/-- At either physical weight the derivative of the tilt-removal marginal
at zero is minus one half of the first factor moment. The remainder is
controlled by the fourth gamma moment and the physical graph norm. -/
theorem norm_cirClosedEnergyMarginal_inverseTilt_remainder_zero_le (α : ℝ) (hα : 0 ≤ α) (u : V) :
    let y₂ := (memLp_cirGammaFactorSq ν₀ hr).toLp (fun y : ℝ => y^2)
    let K := F (memLp_cirGammaFactor ν₀ hr) 0 u
    ‖M (cirEnergyGraph_inverseTilt hν hr j heavy α hα u)-
      M (cirEnergyGraph_inverseTilt hν hr j heavy 0 le_rfl u)+(α/2) • K‖ ≤
      ((α^2/8)*‖y₂‖)*‖u‖ := by
  intro y₂ K
  let hA := memLp_cirInverseTilt_gamma ν₀ hr α hα
  let hB := memLp_cirInverseTilt_gamma ν₀ hr 0 le_rfl
  let hy := memLp_cirGammaFactor ν₀ hr
  let hy' := hy.const_smul (α/2)
  let hB' := hB.sub hy'
  have he : F hB' 0 u = F hB 0 u-(α/2) • K := by
    change F (hB.sub (hy.const_smul (α/2))) 0 u = F hB 0 u-(α/2) • F hy 0 u
    rw [← factorMoment_sub_profile hν hr j heavy hB (hy.const_smul (α/2)) u,
      factorMoment_smul_profile hν hr j heavy (α/2) hy u]
  have hg := norm_cirClosedEnergyFactorMoment_sub_profile_le hν hr j heavy hA hB' 0 u
  rw [he,sub_sub_eq_add_sub] at hg
  have hR : ‖(hA.sub hB').toLp _‖ ≤ (α^2/8)*‖y₂‖ := by
    rw [MemLp.toLp_sub hA hB',MemLp.toLp_sub hB hy',MemLp.toLp_const_smul (α/2) hy]
    have he : hA.toLp _ - (hB.toLp _ - (α/2) • hy.toLp _) =
        hA.toLp _-hB.toLp _+(α/2) • hy.toLp _ := by abel
    rw [he]
    exact norm_cirInverseTiltGammaClass_remainder_zero_le ν₀ hr α hα
  rw [cirClosedEnergyMarginal_inverseTilt_eq_factorMoment,cirClosedEnergyMarginal_inverseTilt_eq_factorMoment]
  have hSwap : F hA 0 u-F hB 0 u+(α/2) • K = F hA 0 u+(α/2) • K-F hB 0 u := by abel
  rw [hSwap]
  exact hg.trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

/-- The original-gamma moving marginal is right differentiable at zero tilt
in the price pivot, with the explicit negative half-factor-moment derivative. -/
theorem hasDerivWithinAt_cirClosedEnergyMarginal_inverseTilt_zero (u : V) :
    let f (α : ℝ) := if h : 0 ≤ α then M (cirEnergyGraph_inverseTilt hν hr j heavy α h u) else M u
    HasDerivWithinAt f ((-(1/2 : ℝ)) • F (memLp_cirGammaFactor ν₀ hr) 0 u) (Ici 0) 0 := by
  intro f
  let K := F (memLp_cirGammaFactor ν₀ hr) 0 u
  let y₂ := (memLp_cirGammaFactorSq ν₀ hr).toLp (fun y : ℝ => y^2)
  let B := ‖y₂‖*‖u‖/8
  let remainder (α : ℝ) := f α-f 0-α • ((-(1/2 : ℝ)) • K)
  have hB : remainder =O[𝓝[Ici (0 : ℝ)] 0] (fun α : ℝ => α^2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨B, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hp : 0 ≤ α := hα
    have z₀ : f 0 = M (cirEnergyGraph_inverseTilt hν hr j heavy 0 le_rfl u) := dite_eq_left le_rfl
    have zα : f α = M (cirEnergyGraph_inverseTilt hν hr j heavy α hp u) := dite_eq_left hp
    change ‖f α-f 0-α • ((-(1/2 : ℝ)) • K)‖ ≤ B*‖α^2‖
    have he : α • ((-(1/2 : ℝ)) • K) = -((α/2) • K) := by
      rw [smul_smul,show α * -(1/2 : ℝ) = -(α/2) by ring,neg_smul]
    rw [z₀,zα,he,sub_neg_eq_add,Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_cirClosedEnergyMarginal_inverseTilt_remainder_zero_le hν hr j heavy α hp u
    exact h.trans_eq (by dsimp only [B]; ring)
  have hLittle : remainder =o[𝓝[Ici (0 : ℝ)] 0] (fun α : ℝ => α) :=
    hB.trans_isLittleO ((Asymptotics.isLittleO_pow_id (by decide : 1 < 2)).mono nhdsWithin_le_nhds)
  apply hasDerivWithinAt_iff_isLittleO.mpr
  simpa only [sub_zero] using hLittle

end DufetelleMath.MathematicalFinance
