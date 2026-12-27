/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantStateGraph
import Foundations.Analysis.BochnerScalarMultiplication

/-! Multiplication by compact smooth tests reaching the zero-factor boundary. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The two weighted derivatives of a joint price-factor multiplier. -/
noncomputable def cirEnergyDerivativeJet (ν rate : ℝ) (b : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ),
      Real.sqrt (rate*z.2/ν)*fderiv ℝ b z (1,0),Real.sqrt z.2*fderiv ℝ b z (0,1)]

private theorem continuous_cirEnergyDerivativeJet (ν rate : ℝ) {b : (ℝ × ℝ) → ℝ}
    (hb : ContDiff ℝ ∞ b) : Continuous (cirEnergyDerivativeJet ν rate b) := by
  have hD : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
  unfold cirEnergyDerivativeJet
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact (Real.continuous_sqrt.comp (show Continuous (fun z : ℝ × ℝ => rate*z.2/ν) by fun_prop)).mul
      (hD.clm_apply continuous_const)
  · exact (Real.continuous_sqrt.comp continuous_snd).mul (hD.clm_apply continuous_const)

private theorem hasCompactSupport_cirEnergyDerivativeJet (ν rate : ℝ) {b : (ℝ × ℝ) → ℝ}
    (hC : HasCompactSupport b) : HasCompactSupport (cirEnergyDerivativeJet ν rate b) := by
  apply (hC.fderiv (𝕜 := ℝ)).mono'
  intro z hz
  by_contra hn
  have he : fderiv ℝ b z = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hz (by ext i; fin_cases i <;> simp [cirEnergyDerivativeJet,he])

private theorem cirEnergyJet_mul_joint (ν rate : ℝ) {b f : (ℝ × ℝ) → ℝ}
    (hb : Differentiable ℝ b) (hf : Differentiable ℝ f) (z : ℝ × ℝ) :
    cirEnergyJet ν rate (fun w => b w*f w) z =
      b z • cirEnergyJet ν rate f z + f z • cirEnergyDerivativeJet ν rate b z := by
  have hd := ((hb z).hasFDerivAt.fun_mul (hf z).hasFDerivAt).fderiv
  ext i
  fin_cases i <;> simp [cirEnergyJet,cirEnergyDerivativeJet,hd,smul_eq_mul] <;> ring

noncomputable local instance cirJointMultiplierGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirJointMultiplierGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ]
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

private noncomputable def rawJointMultiplier (b : (ℝ × ℝ) → ℝ) (hb₀ : MemLp b ⊤ μ)
    (hb₁ : MemLp (cirEnergyDerivativeJet ν rate b) ⊤ μ) : V →L[ℝ] H :=
  (bochnerScalarMul (hb₀.toLp b)).comp (cirClosedEnergyGraph ν rate μ).subtypeL +
    (bochnerVectorMul (hb₁.toLp (cirEnergyDerivativeJet ν rate b))).comp S

private theorem rawJointMultiplier_ae (b : (ℝ × ℝ) → ℝ) (hb₀ : MemLp b ⊤ μ)
    (hb₁ : MemLp (cirEnergyDerivativeJet ν rate b) ⊤ μ) (u : V) :
    rawJointMultiplier μ b hb₀ hb₁ u =ᵐ[μ] fun z =>
      b z • u.val z + S u z • cirEnergyDerivativeJet ν rate b z := by
  let p := hb₀.toLp b
  let q := hb₁.toLp (cirEnergyDerivativeJet ν rate b)
  let U := bochnerScalarMul p u.val
  let W := bochnerVectorMul q (S u)
  change (U+W : H) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add U W,bochnerScalarMul_ae p u.val,bochnerVectorMul_ae q (S u),
    hb₀.coeFn_toLp,hb₁.coeFn_toLp] with z h hU hW hp hq
  change U z = _ at hU
  change W z = _ at hW
  rw [h,Pi.add_apply,hU,hW,hp,hq]

/-- A smooth multiplier whose value and weighted gradient are bounded
preserves the closed graph, with the physical product rule. -/
noncomputable def cirClosedEnergyGraph_jointMultiplier (b : (ℝ × ℝ) → ℝ) (hb : ContDiff ℝ ∞ b)
    (hb₀ : MemLp b ⊤ μ) (hb₁ : MemLp (cirEnergyDerivativeJet ν rate b) ⊤ μ) : V →L[ℝ] V := by
  let P := rawJointMultiplier μ b hb₀ hb₁
  refine P.codRestrict _ fun u => ?_
  have hc : IsClosed (cirClosedEnergyGraph ν rate μ : Set H) :=
    (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u (hc.preimage P.continuous) ?_
  intro v
  let w : cirInteriorTests := ⟨fun z => b z*v.val z,hb.mul v.prop.1,
    v.prop.2.1.mul_left,tsupport_mul_subset_right.trans v.prop.2.2⟩
  let U := cirInteriorTestOnGraph ν rate μ v
  let J := cirInteriorTestJetLinearMap ν rate μ w
  have he : P U = J := by
    apply Lp.ext
    filter_upwards [rawJointMultiplier_ae μ b hb₀ hb₁ U,
      (memLp_cirEnergyJet ν rate μ v).coeFn_toLp,(memLp_cirEnergyJet ν rate μ w).coeFn_toLp,
      cirClosedEnergyGraph_component_on_test ν rate μ 0 v] with z hp hu hj hs
    change P U z = _ at hp
    change U.val z = _ at hu
    change J z = _ at hj
    change S U z = v.val z at hs
    rw [hp,hu,hj,hs]
    exact (cirEnergyJet_mul_joint ν rate (hb.differentiable (by simp)) (v.prop.1.differentiable (by simp)) z).symm
  change P U ∈ cirClosedEnergyGraph ν rate μ
  rw [he]
  exact (cirInteriorTestOnGraph ν rate μ w).prop

/-- The joint multiplier has the physical product rule on the whole closed graph. -/
theorem cirClosedEnergyGraph_jointMultiplier_ae (b : (ℝ × ℝ) → ℝ) (hb : ContDiff ℝ ∞ b)
    (hb₀ : MemLp b ⊤ μ) (hb₁ : MemLp (cirEnergyDerivativeJet ν rate b) ⊤ μ) (u : V) :
    (cirClosedEnergyGraph_jointMultiplier μ b hb hb₀ hb₁ u).val =ᵐ[μ] fun z =>
      b z • u.val z + S u z • cirEnergyDerivativeJet ν rate b z :=
  rawJointMultiplier_ae μ b hb₀ hb₁ u

/-- A smooth compact test may touch or cross the zero-factor boundary.
It still has its ordinary weighted jet in the closed CIR energy graph. -/
theorem exists_cirClosedEnergyGraph_jointCompactTest (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (b : (ℝ × ℝ) → ℝ) (hb : ContDiff ℝ ∞ b) (hC : HasCompactSupport b) :
    let μe := cirEnergyMeasure ν rate j heavy
    ∃ u : cirClosedEnergyGraph ν rate μe, u.val =ᵐ[μe] cirEnergyJet ν rate b := by
  intro μe
  obtain ⟨u,hu,hX,hY⟩ := exists_cirClosedEnergyGraph_constant_one hν hr j heavy
  have hb₀ : MemLp b ⊤ μe := hb.continuous.memLp_of_hasCompactSupport hC
  have hb₁ : MemLp (cirEnergyDerivativeJet ν rate b) ⊤ μe :=
    (continuous_cirEnergyDerivativeJet ν rate hb).memLp_of_hasCompactSupport (hasCompactSupport_cirEnergyDerivativeJet ν rate hC)
  let U := cirClosedEnergyGraph_jointMultiplier μe b hb hb₀ hb₁ u
  refine ⟨U,?_⟩
  let P (i : Fin 3) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  have hComp (i : Fin 3) : cirClosedEnergyGraph_component ν rate μe i u =ᵐ[μe] fun z => P i (u.val z) :=
    (P i).coeFn_compLpL u.val
  have h₁ : cirClosedEnergyGraph_component ν rate μe 1 u =ᵐ[μe] (0 : (ℝ × ℝ) → ℝ) :=
    hX ▸ Lp.coeFn_zero ℝ 2 μe
  have h₂ : cirClosedEnergyGraph_component ν rate μe 2 u =ᵐ[μe] (0 : (ℝ × ℝ) → ℝ) :=
    hY ▸ Lp.coeFn_zero ℝ 2 μe
  filter_upwards [cirClosedEnergyGraph_jointMultiplier_ae μe b hb hb₀ hb₁ u,
    hu,h₁,h₂,hComp 0,hComp 1,hComp 2] with z hz hs hx hy hs' hx' hy'
  change U.val z = _ at hz
  have e₀ : (u.val z).ofLp 0 = 1 := hs'.symm.trans hs
  have e₁ : (u.val z).ofLp 1 = 0 := hx'.symm.trans hx
  have e₂ : (u.val z).ofLp 2 = 0 := hy'.symm.trans hy
  have hval : u.val z = WithLp.toLp 2 ![(1 : ℝ),0,0] := by
    ext i
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
  rw [hz,hs,hval]
  ext i
  fin_cases i <;> simp [cirEnergyJet,cirEnergyDerivativeJet]

end DufetelleMath.MathematicalFinance
