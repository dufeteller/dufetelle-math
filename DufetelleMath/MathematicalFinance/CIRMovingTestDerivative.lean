/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltCoordinates
import Foundations.Analysis.TiltIntegralDerivative

/-! The time derivative of an inverse-tilted test in the pivot pairing
is precisely the tail potential in the compensated equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "P" => cirMovingTailPotential hν hr j heavy
local notation "D[" a "," h "]" => cirEnergyGraph_inverseTilt hν hr j heavy a h

private theorem factor_mass_product (u v : V) :
    (fun z => M u z * M v z) =ᵐ[μ] fun z => z.2 * (S u z * S v z) := by
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false v] with z hz hu hv
  change M u z = Real.sqrt z.2 * S u z at hu
  change M v z = Real.sqrt z.2 * S v z at hv
  rw [hu,hv,mul_mul_mul_comm,← pow_two,Real.sq_sqrt hz.le]

private theorem tilted_test_ae (α : ℝ) (ha : 0 ≤ α) (v : V) :
    S (D[α,ha] v) =ᵐ[μ] fun z => Real.exp ((-α/2)*z.2) * S v z := by
  rw [cirEnergyGraph_inverseTilt_state]
  exact cirPivotInverseTilt_ae hν j heavy α ha (S v)

theorem cirMovingTailPotential_inverseTilt (α : ℝ) (ha : 0 ≤ α) (u v : V) :
    P u (D[α,ha] v) =
      ∫ z, (z.2 * (S u z * S v z)) * Real.exp ((-α/2)*z.2) ∂μ := by
  change inner ℝ (M u) (M (D[α,ha] v)) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [factor_mass_product hν hr j heavy u (D[α,ha] v),
    tilted_test_ae hν hr j heavy α ha v] with z hm hv
  rw [Real.inner_apply,hm,hv]
  ring

theorem hasDerivAt_cirMovingPivotTest {T R L t : ℝ} (ht : t ∈ Ioo 0 T)
    (u v : V) (p : ℝ → V) (hα : 0 < R-L*t)
    (hp : ∀ s ∈ Icc 0 T, ∃ h : 0 ≤ R-L*s, p s = D[R-L*s,h] v) :
    HasDerivAt (fun s => inner ℝ (S u) (S (p s))) (L/2 * P u (p t)) t := by
  let f (z : ℝ × ℝ) := S u z * S v z
  have hf : Integrable f μ := (Lp.memLp (S u)).integrable_mul (Lp.memLp (S v))
  have hg : Integrable (fun z => z.2 * f z) μ :=
    ((Lp.memLp (M u)).integrable_mul (Lp.memLp (M v))).congr (factor_mass_product hν hr j heavy u v)
  have he := hasDerivAt_tiltedIntegral Prod.snd f measurable_snd
    ((cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy).mono fun _ hz => hz.le)
    hf hg R L t hα
  obtain ⟨ha,hv⟩ := hp t (Ioo_subset_Icc_self ht)
  rw [hv,cirMovingTailPotential_inverseTilt]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  obtain ⟨hb,hw⟩ := hp s (Ioo_subset_Icc_self hs)
  rw [hw,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tilted_test_ae hν hr j heavy (R-L*s) hb v] with z hz
  rw [Real.inner_apply,hz]
  dsimp only [f]
  ring

end DufetelleMath.MathematicalFinance
