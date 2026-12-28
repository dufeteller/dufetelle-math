/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import Foundations.MeasureTheory.LpTopMultiplierContinuity

/-! The normalized perturbed vertical current acts on the closed CIR energy graph. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirVerticalFluxGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVerticalFluxGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "M" => lpTopMultiplier μ 2
local notation "Q[" i "]" => cirClosedEnergyGraph_hardyMul hν hr j heavy i

/-- After division by the factor square root, the extra vertical current is a
linear combination of the vertical graph coordinate and the two Hardy multipliers.
Here `q` represents the diffusion perturbation, `d` half its Euler derivative,
and `e` the drift perturbation. -/
noncomputable def cirPerturbedVerticalFluxHardy (q d e : B) : V →L[ℝ] H :=
  (M ((1/2 : ℝ) • q)).comp Y + (M ((ν/2) • q+d-e)).comp Q[true] +
    (M ((-rate/2) • q-e)).comp Q[false]

/-- The factor form of the normalized current holds for the actual closed graph classes. -/
theorem cirPerturbedVerticalFluxHardy_ae (q d e : B) (u : V) :
    cirPerturbedVerticalFluxHardy hν hr j heavy q d e u =ᵐ[μ] fun z =>
      (q z/2)*Y u z +
        (((ν-rate*z.2)*q z/2+d z-(1+z.2)*e z)/Real.sqrt z.2)*S u z := by
  let a : B := (1/2 : ℝ) • q
  let b : B := (ν/2) • q+d-e
  let c : B := (-rate/2) • q-e
  let y := M a (Y u)
  let g := M b (Q[true] u)
  let f := M c (Q[false] u)
  let h (r : B) (w : H) : M r w =ᵐ[μ] fun z => r z*w z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable r) (ae_norm_le_Lp_top r) w
  filter_upwards [h a (Y u), h b (Q[true] u), h c (Q[false] u),
    Lp.coeFn_add y g, Lp.coeFn_add (y+g) f, Lp.coeFn_smul (1/2 : ℝ) q,
    Lp.coeFn_smul (ν/2) q, Lp.coeFn_smul (-rate/2) q, Lp.coeFn_add ((ν/2) • q) d,
    Lp.coeFn_sub ((ν/2) • q+d) e, Lp.coeFn_sub ((-rate/2) • q) e,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy true u,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with
    z hy hg hf hAdd hSum ha hb₀ hc₀ hb₁ hb₂ hc₁ hInv hSqrt hz
  change ((y+g)+f) z = _
  rw [hSum,Pi.add_apply,hAdd,Pi.add_apply,hy,hg,hf]
  have ha' : a z = (1/2 : ℝ)*q z := ha
  have hInv' : (Q[true] u) z = (Real.sqrt z.2)⁻¹*S u z := hInv
  have hSqrt' : (Q[false] u) z = Real.sqrt z.2*S u z := hSqrt
  have hb : b z = (ν/2)*q z+d z-e z := by
    change ((ν/2) • q+d-e) z = _
    rw [hb₂,Pi.sub_apply,hb₁,Pi.add_apply,hb₀]
    rfl
  have hc : c z = (-rate/2)*q z-e z := by
    change ((-rate/2) • q-e) z = _
    rw [hc₁,Pi.sub_apply,hc₀]
    rfl
  rw [ha',hb,hc,hInv',hSqrt']
  have hn := (Real.sqrt_pos.mpr hz).ne'
  field_simp [hn]
  ring_nf
  rw [Real.sq_sqrt hz.le]
  ring

/-- The Hardy bounds for this current are uniform in the price band at both factor weights. -/
theorem norm_cirPerturbedVerticalFluxHardy_le (q d e : B) :
    ‖cirPerturbedVerticalFluxHardy hν hr j heavy q d e‖ ≤
      ‖(1/2 : ℝ) • q‖+
        Real.sqrt (2*rate/(ν-1)+4/(ν-1)^2)*‖(ν/2) • q+d-e‖+
        Real.sqrt (2*(ν+1)/rate+4/rate^2)*‖(-rate/2) • q-e‖ := by
  let a : B := (1/2 : ℝ) • q
  let b : B := (ν/2) • q+d-e
  let c : B := (-rate/2) • q-e
  let K := Real.sqrt (2*rate/(ν-1)+4/(ν-1)^2)
  let L := Real.sqrt (2*(ν+1)/rate+4/rate^2)
  have hy : ‖(M a).comp Y‖ ≤ ‖a‖ :=
    ((M a).opNorm_comp_le Y).trans
      ((mul_le_mul (lpTopMultiplier_apply_norm_le a) (norm_cirClosedEnergyGraph_component_op_le 2)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  have hg : ‖(M b).comp Q[true]‖ ≤ K*‖b‖ :=
    ((M b).opNorm_comp_le Q[true]).trans
      ((mul_le_mul (lpTopMultiplier_apply_norm_le b) (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy true)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hf : ‖(M c).comp Q[false]‖ ≤ L*‖c‖ :=
    ((M c).opNorm_comp_le Q[false]).trans
      ((mul_le_mul (lpTopMultiplier_apply_norm_le c) (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hy hg)) hf)

/-- All three perturbation fields form a bounded bilinear current with the
state at each factor weight. -/
noncomputable def cirPerturbedVerticalFluxHardy_bilinear : (B × B × B) →L[ℝ] V →L[ℝ] H := by
  let q := ContinuousLinearMap.fst ℝ B (B × B)
  let r := ContinuousLinearMap.snd ℝ B (B × B)
  let d := (ContinuousLinearMap.fst ℝ B B).comp r
  let e := (ContinuousLinearMap.snd ℝ B B).comp r
  let C := (ContinuousLinearMap.compL ℝ V H H).flip
  exact ((C Y).comp M).comp ((1/2 : ℝ) • q) +
    ((C Q[true]).comp M).comp ((ν/2) • q+d-e) +
    ((C Q[false]).comp M).comp ((-rate/2) • q-e)

theorem cirPerturbedVerticalFluxHardy_bilinear_apply (q d e : B) :
    cirPerturbedVerticalFluxHardy_bilinear hν hr j heavy (q,d,e) =
      cirPerturbedVerticalFluxHardy hν hr j heavy q d e := rfl

end DufetelleMath.MathematicalFinance
