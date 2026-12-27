/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedHardy
import Foundations.Analysis.BochnerScalarMultiplication

/-! Bounded factor-dependent multipliers on the closed physical energy graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFactorMultiplierGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFactorMultiplierGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe
local notation "D" => cirClosedEnergyGraph_hardyMul hν hr j heavy false

private noncomputable def factorAxis : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 (2 : Fin 3) (1 : ℝ))

private noncomputable def factorMultiplierClass (b : ℝ → ℝ) (hb : Continuous b)
    {B : ℝ} (hB : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B) : Lp ℝ ⊤ μe :=
  (memLp_top_of_bound (hb.comp continuous_snd).aestronglyMeasurable B hB).toLp (fun z => b z.2)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] in
private theorem factorMultiplierClass_ae (b : ℝ → ℝ) (hb : Continuous b)
    {B : ℝ} (hB : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B) :
    factorMultiplierClass (ν := ν) (rate := rate) j heavy b hb hB =ᵐ[μe] fun z => b z.2 :=
  (memLp_top_of_bound (hb.comp continuous_snd).aestronglyMeasurable B hB).coeFn_toLp

private noncomputable def cirFactorMultipliedJet (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B C : ℝ}
    (hB : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B) (hC : ∀ᵐ z ∂μe, ‖deriv b z.2‖ ≤ C) : V →L[ℝ] H :=
  let b₀ := factorMultiplierClass (ν := ν) (rate := rate) j heavy b hb.continuous hB
  let b₁ := factorMultiplierClass (ν := ν) (rate := rate) j heavy (deriv b)
    ((contDiff_infty_iff_deriv.mp hb).2.continuous) hC
  (bochnerScalarMul b₀).comp (cirClosedEnergyGraph ν rate μe).subtypeL +
    (factorAxis.compLpL 2 μe).comp ((bochnerScalarMul b₁).comp (D))

private theorem cirFactorMultipliedJet_ae (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B C : ℝ}
    (hB : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B) (hC : ∀ᵐ z ∂μe, ‖deriv b z.2‖ ≤ C) (u : V) :
    cirFactorMultipliedJet hν hr j heavy b hb hB hC u =ᵐ[μe] fun z =>
      b z.2 • u.val z + factorAxis (deriv b z.2*Real.sqrt z.2*S 0 u z) := by
  let cb := (contDiff_infty_iff_deriv.mp hb).2.continuous
  let b₀ := factorMultiplierClass (ν := ν) (rate := rate) j heavy b hb.continuous hB
  let b₁ := factorMultiplierClass (ν := ν) (rate := rate) j heavy (deriv b) cb hC
  let f := bochnerScalarMul b₀ u.val
  let g := bochnerScalarMul b₁ ((D) u)
  let Y := factorAxis.compLpL 2 μe g
  change (f+Y : H) =ᵐ[μe] _
  filter_upwards [Lp.coeFn_add f Y,factorAxis.coeFn_compLpL g,
    bochnerScalarMul_ae b₀ u.val,bochnerScalarMul_ae b₁ ((D) u),
    factorMultiplierClass_ae (ν := ν) (rate := rate) j heavy b hb.continuous hB,
    factorMultiplierClass_ae (ν := ν) (rate := rate) j heavy (deriv b) cb hC,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z h hY hf hg h₀ h₁ hD
  change Y z = _ at hY
  change f z = _ at hf
  change g z = _ at hg
  rw [h,Pi.add_apply,hY,hf,hg,h₀,h₁,hD,smul_eq_mul,mul_assoc]
  simp

private noncomputable def cirInteriorTest_mulFactor
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (v : cirInteriorTests) : cirInteriorTests :=
  ⟨fun z => b z.2*v.val z,(hb.comp contDiff_snd).mul v.prop.1,
    v.prop.2.1.mul_left,tsupport_mul_subset_right.trans v.prop.2.2⟩

/-- Multiplication by a bounded smooth factor profile with bounded first
factor derivative is a bounded operation on the closed CIR energy graph. -/
noncomputable def cirClosedEnergyGraph_mulFactor (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B C : ℝ}
    (hB : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B) (hC : ∀ᵐ z ∂μe, ‖deriv b z.2‖ ≤ C) : V →L[ℝ] V := by
  let P := cirFactorMultipliedJet hν hr j heavy b hb hB hC
  refine P.codRestrict _ fun u => ?_
  have hClosed : IsClosed (cirClosedEnergyGraph ν rate μe : Set H) :=
    (cirInteriorTestJetLinearMap ν rate μe).range.isClosed_topologicalClosure
  refine (denseRange_cirInteriorTestOnGraph ν rate μe).induction_on u (hClosed.preimage P.continuous) ?_
  intro v
  let U := cirInteriorTestOnGraph ν rate μe v
  let W := cirInteriorTest_mulFactor b hb v
  let J := cirInteriorTestJetLinearMap ν rate μe W
  have he : P U = J := by
    apply Lp.ext
    filter_upwards [cirFactorMultipliedJet_ae hν hr j heavy b hb hB hC U,
      (memLp_cirEnergyJet ν rate μe W).coeFn_toLp,(memLp_cirEnergyJet ν rate μe v).coeFn_toLp,
      cirClosedEnergyGraph_component_on_test ν rate μe 0 v] with z hP hJ hU hS
    change P U z = _ at hP
    change J z = _ at hJ
    change U.val z = _ at hU
    change S 0 U z = v.val z at hS
    have h₁ := (hb.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    have h₂ := (v.prop.1.differentiable (by simp) z).hasFDerivAt
    have hd := (h₁.fun_mul h₂).fderiv
    change fderiv ℝ W.val z = _ at hd
    rw [hP,hJ,hU,hS]
    ext i
    fin_cases i <;> simp [cirEnergyJet,hd,factorAxis] <;> first | rfl | ring
  change P U ∈ cirClosedEnergyGraph ν rate μe
  rw [he]
  exact (cirInteriorTestOnGraph ν rate μe W).property

/-- Exact factor product rule in the actual closed graph. -/
theorem cirClosedEnergyGraph_mulFactor_ae (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B C : ℝ}
    (hB : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B) (hC : ∀ᵐ z ∂μe, ‖deriv b z.2‖ ≤ C) (u : V) :
    (cirClosedEnergyGraph_mulFactor hν hr j heavy b hb hB hC u).val =ᵐ[μe] fun z =>
      b z.2 • u.val z + factorAxis (deriv b z.2*Real.sqrt z.2*S 0 u z) :=
  cirFactorMultipliedJet_ae hν hr j heavy b hb hB hC u

/-- Observation of the multiplied pivot is pointwise multiplication of
the original density component. -/
theorem cirClosedEnergyGraph_mulFactor_value_ae (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B C : ℝ}
    (hB : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B) (hC : ∀ᵐ z ∂μe, ‖deriv b z.2‖ ≤ C) (u : V) :
    S 0 (cirClosedEnergyGraph_mulFactor hν hr j heavy b hb hB hC u) =ᵐ[μe] fun z => b z.2*S 0 u z := by
  let v := cirClosedEnergyGraph_mulFactor hν hr j heavy b hb hB hC u
  let proj := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 0
  filter_upwards [proj.coeFn_compLpL v.val,proj.coeFn_compLpL u.val,
    cirClosedEnergyGraph_mulFactor_ae hν hr j heavy b hb hB hC u] with z hV hU hv
  change S 0 v z = proj (v.val z) at hV
  change S 0 u z = proj (u.val z) at hU
  change v.val z = _ at hv
  rw [hV,hU,hv,map_add,map_smul]
  have hzero (x : ℝ) : proj (factorAxis x) = 0 := by
    change x * (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = 0
    simp
  rw [hzero,add_zero,smul_eq_mul]


end DufetelleMath.MathematicalFinance
