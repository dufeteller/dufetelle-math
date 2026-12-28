/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorAdjointSums
import DufetelleMath.MathematicalFinance.CIRFactorMultiplierWeakPrice
import DufetelleMath.MathematicalFinance.CIRBoundedMultiplier

/-! The vertical adjoint for coefficients with a bounded Euler derivative. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open private exists_cirInteriorTest_factorMul_price
  from DufetelleMath.MathematicalFinance.CIRFactorMultiplierWeakPrice
open private continuous_cirFactorAdjoint_pair
  from DufetelleMath.MathematicalFinance.CIRClosedFactorAdjoint

attribute [local instance] cirFactorAdjointGraphGroup cirFactorAdjointGraphSpace

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)

private theorem factorMul_vertical_test (p : ℝ → ℝ)
    (hsm : ContDiffOn ℝ ∞ p (Ioi 0)) (φ : cirInteriorTests) :
    ∃ ψ : cirInteriorTests, (∀ z, ψ.val z = p z.2 * φ.val z) ∧
      ∀ z : Z, 0 < z.2 → fderiv ℝ ψ.val z (0,1) =
        deriv p z.2 * φ.val z + p z.2 * fderiv ℝ φ.val z (0,1) := by
  obtain ⟨ψ,hψ,_⟩ := exists_cirInteriorTest_factorMul_price p hsm φ
  refine ⟨ψ,hψ,?_⟩
  intro z hz
  have hd (v : cirInteriorTests) : HasDerivAt (fun y => v.val (z.1,y))
      (fderiv ℝ v.val z (0,1)) z.2 :=
    (v.prop.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have hp := ((hsm z.2 hz).contDiffAt (isOpen_Ioi.mem_nhds hz)).differentiableAt (by simp)
  exact (hd ψ).unique ((hp.hasDerivAt.fun_mul (hd φ)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => hψ (z.1,y)))

private theorem factorMul_memLp {μ : Measure Z} {p : ℝ → ℝ} (hp : IsCIRBoundedMultiplier p)
    {f : X} (hf : MemLp f 2 μ) : MemLp (fun z => p z.2 * f z) 2 μ := by
  obtain ⟨hm,M,_,hb⟩ := hp
  refine hf.of_le_mul (c := M) ((hm.comp measurable_snd).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb z.2) (norm_nonneg _))

private theorem factorMul_euler_algebra (ν rate y p d f g u v : ℝ) (hy : 0 ≤ y) :
    u * ((ν-rate*y)*(p*f) + (y*d)*f + y*(p*g)) +
      (Real.sqrt y * v) * (Real.sqrt y * (p*f)) =
    p*u * ((ν-rate*y)*f + y*g) +
      (Real.sqrt y * (d*u+p*v)) * (Real.sqrt y*f) := by
  rw [mul_mul_mul_comm (Real.sqrt y) v (Real.sqrt y),Real.mul_self_sqrt hy,
    mul_mul_mul_comm (Real.sqrt y) (d*u+p*v) (Real.sqrt y),Real.mul_self_sqrt hy]
  ring

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

/-- Only the Euler derivative of the factor profile enters the divergence. -/
noncomputable def cirFactorEulerAdjointSum (u : V) (f g : X) (p : ℝ → ℝ) (z : Z) :=
  S[0] u z * ((ν-rate*z.2)*(p z.2*f z) + (z.2*deriv p z.2)*f z + z.2*(p z.2*g z)) +
    S[2] u z * (Real.sqrt z.2 * (p z.2*f z))

include hν hr in
private theorem integral_factorEuler_test (φ : cirInteriorTests) (f g : X)
    (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (hs : ∀ x, ContDiff ℝ ∞ (fun y => f (x,y)))
    (hd : ∀ x y, HasDerivAt (fun r => f (x,r)) (g (x,y)) y)
    (p : ℝ → ℝ) (hsm : ContDiffOn ℝ ∞ p (Ioi 0)) :
    (∫ z, cirFactorEulerAdjointSum j (cirInteriorTestOnGraph ν rate μ φ) f g p z ∂μ) = 0 := by
  obtain ⟨ψ,hψ,dψ⟩ := factorMul_vertical_test p hsm φ
  let U := cirInteriorTestOnGraph ν rate μ φ
  let W := cirInteriorTestOnGraph ν rate μ ψ
  refine Eq.trans (integral_congr_ae ?_) (cirFactorAdjointSum_integral hν hr j W f g hf hg cf cg hs hd).2
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,
    cirClosedEnergyGraph_component_on_test ν rate μ 0 φ,
    cirClosedEnergyGraph_component_on_test ν rate μ 2 φ,
    cirClosedEnergyGraph_component_on_test ν rate μ 0 ψ,
    cirClosedEnergyGraph_component_on_test ν rate μ 2 ψ] with z hz h₀ h₂ k₀ k₂
  change S[0] U z = φ.val z at h₀
  change S[2] U z = Real.sqrt z.2 * fderiv ℝ φ.val z (0,1) at h₂
  change S[0] W z = ψ.val z at k₀
  change S[2] W z = Real.sqrt z.2 * fderiv ℝ ψ.val z (0,1) at k₂
  unfold cirFactorEulerAdjointSum cirFactorAdjointSum
  rw [h₀,h₂,k₀,k₂,hψ,dψ z hz]
  exact factorMul_euler_algebra ν rate z.2 (p z.2) (deriv p z.2) (f z) (g z) (φ.val z)
    (fderiv ℝ φ.val z (0,1)) hz.le

include hν hr in
/-- Vertical integration by parts on the closed light graph. The test may
meet the boundary. The multiplier needs smoothness only for positive factors
and the unweighted derivative need not be bounded at the origin. -/
theorem cirFactorAdjointSum_euler (u : V) (f g : X)
    (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (hs : ∀ x, ContDiff ℝ ∞ (fun y => f (x,y)))
    (hd : ∀ x y, HasDerivAt (fun r => f (x,r)) (g (x,y)) y)
    (p : ℝ → ℝ) (hp : IsCIRBoundedMultiplier p) (hsm : ContDiffOn ℝ ∞ p (Ioi 0))
    (hD : IsCIRBoundedMultiplier (fun y => y * deriv p y)) :
    Integrable (cirFactorEulerAdjointSum j u f g p) μ ∧
      (∫ z, cirFactorEulerAdjointSum j u f g p z ∂μ) = 0 := by
  let A (z : Z) := (ν-rate*z.2)*(p z.2*f z) + (z.2*deriv p z.2)*f z + z.2*(p z.2*g z)
  let B (z : Z) := Real.sqrt z.2 * (p z.2*f z)
  have hA : MemLp A 2 μ := by
    have hc : Continuous (fun z : Z => ν-rate*z.2) := by fun_prop
    have h₀ : MemLp (fun z : Z => (ν-rate*z.2)*f z + z.2*g z) 2 μ :=
      ((hc.mul hf).add (continuous_snd.mul hg)).memLp_of_hasCompactSupport
        (cf.mul_left.add cg.mul_left)
    have h₁ : MemLp f 2 μ := hf.memLp_of_hasCompactSupport cf
    refine (memLp_congr_ae ?_).mp ((factorMul_memLp hp h₀).add (factorMul_memLp hD h₁))
    refine ae_of_all _ fun z => ?_
    dsimp only [Pi.add_apply,A]
    ring
  have hB : MemLp B 2 μ := by
    have h₂ : MemLp (fun z : Z => Real.sqrt z.2 * f z) 2 μ :=
      ((Real.continuous_sqrt.comp continuous_snd).mul hf).memLp_of_hasCompactSupport cf.mul_left
    refine (memLp_congr_ae ?_).mp (factorMul_memLp hp h₂)
    exact ae_of_all _ fun z => mul_left_comm _ _ _
  have i₀ (v : V) := (Lp.memLp (S[0] v)).integrable_mul hA
  have i₂ (v : V) := (Lp.memLp (S[2] v)).integrable_mul hB
  refine ⟨(i₀ u).add (i₂ u),?_⟩
  have he (v : V) : (∫ z, cirFactorEulerAdjointSum j v f g p z ∂μ) =
      (∫ z, S[0] v z * A z ∂μ) + (∫ z, S[2] v z * B z ∂μ) :=
    integral_add (i₀ v) (i₂ v)
  have hc : Continuous (fun v : V => ∫ z, cirFactorEulerAdjointSum j v f g p z ∂μ) :=
    ((continuous_cirFactorAdjoint_pair j 0 hA).add
      (continuous_cirFactorAdjoint_pair j 2 hB)).congr fun v => (he v).symm
  exact (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u
    (isClosed_eq hc continuous_const)
    (fun φ => integral_factorEuler_test hν hr j φ f g hf hg cf cg hs hd p hsm)

end DufetelleMath.MathematicalFinance
