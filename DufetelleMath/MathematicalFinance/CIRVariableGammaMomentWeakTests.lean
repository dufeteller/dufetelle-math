/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompactMomentSpatialTests
import DufetelleMath.MathematicalFinance.CIRGammaMomentCutoff
import DufetelleMath.MathematicalFinance.CIRMovingMarginalIncrement
import Foundations.Analysis.AlmostEveryClosedTests
import Foundations.Analysis.WeightedScalarPriceJet
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Project weak price tests at a common date, with an arbitrary smooth gamma profile. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirVariableMomentGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVariableMomentGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "w" => cirPriceBandWeight j
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)) : Type)
local notation "X" => cirPriceValueTest ν₀ hr j heavy
local notation "D" => cirPriceWeakDerivativeTest ν₀ hr j heavy

/-- All compact physical price tests hold at the same almost-everywhere
dates, so the profile used for the tests may then depend on the date. -/
theorem cirBochnerPriceWeakTests_joint_ae (u v : Lp V 2 τ)
    (hWeak : ∀ test : cirInteriorTests, (X test).compLpL 2 τ v = (D test).compLpL 2 τ u) :
    ∀ᵐ t ∂τ, ∀ test : cirInteriorTests, X test (v t) = D test (u t) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let C (test : cirInteriorTests) : Set (V × V) := {z | X test z.2 = D test z.1}
  have hC (test : cirInteriorTests) : IsClosed (C test) :=
    isClosed_eq ((X test).continuous.comp continuous_snd) ((D test).continuous.comp continuous_fst)
  have he (test : cirInteriorTests) : ∀ᵐ t ∂τ, (u t,v t) ∈ C test := by
    filter_upwards [(X test).coeFn_compLpL v,(D test).coeFn_compLpL u] with t hv hu
    exact hv.symm.trans ((congrArg (fun y : Lp ℝ 2 τ => y t) (hWeak test)).trans hu)
  exact ae_forall_mem_of_isClosed (fun t => (u t,v t)) C hC he

private theorem tendsto_cirSpatialFactorMoment_of_profile {ι : Type*} {l : Filter ι}
    {a : ι → ℝ → ℝ} {b : ℝ → ℝ} (ha : ∀ i, MemLp (a i) 2 γ) (hb : MemLp b 2 γ)
    (h : Tendsto (fun i => (ha i).toLp (a i)) l (𝓝 (hb.toLp b))) (k : Fin 3) (u : V) :
    Tendsto (fun i => cirClosedEnergyFactorMoment hν hr j heavy (ha i) k u) l
      (𝓝 (cirClosedEnergyFactorMoment hν hr j heavy hb k u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := (tendsto_iff_norm_sub_tendsto_zero.mp h).mul_const ‖u‖
  rw [zero_mul] at hlim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
  rw [← MemLp.toLp_sub]
  exact norm_cirClosedEnergyFactorMoment_sub_profile_le hν hr j heavy (ha i) hb k u

/-- A smooth gamma profile may be chosen after selecting a date where
the compact physical weak derivative identities hold. -/
theorem cirSpatialFactorMoment_weakTest {ψ : ℝ → ℝ} (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ)
    (u v : V) (hWeak : ∀ test : cirInteriorTests, X test v = D test u)
    (φ : ScalarPriceTest) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0
    (∫ x, M v x*φ.val x) = -(∫ x, M u x*deriv φ.val x) := by
  intro M
  have hW : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hP (x : ℝ) : 0 < w x := Real.exp_pos _
  obtain ⟨L,hL⟩ := exists_weightedPriceTestPairing hW hP φ.prop.1.continuous φ.prop.2
  obtain ⟨R,hR⟩ := exists_weightedPriceTestPairing hW hP
    ((contDiff_infty_iff_deriv.mp φ.prop.1).2.continuous) φ.prop.2.deriv
  let Dφ : H →L[ℝ] ℝ := -R
  let ψε (ε : ℝ) (y : ℝ) := ψ y*cirCompactCutoff ε y
  have hε (ε : ℝ) : MemLp (ψε ε) 2 γ := memLp_cirGammaMomentCutoff hψ ε
  let A (ε : ℝ) := cirClosedEnergyFactorMoment hν hr j heavy (hε ε) 0
  have he (ε : ℝ) (hε₀ : 0 < ε) : L (A ε v) = Dφ (A ε u) := by
    have hc := cirCompactCutoff_smooth_support hε₀
    have hS : ContDiff ℝ ∞ (ψε ε) := hψS.mul hc.1
    have hC : HasCompactSupport (ψε ε) := hc.2.1.mul_left
    have hI : tsupport (ψε ε) ⊆ Ioi 0 := tsupport_mul_subset_right.trans hc.2.2
    have hg := cirGamma_compactProfile_smooth ν rate (ψε ε) hS hC hI
    let test := cirInteriorTensorTest φ.val (fun y => ψε ε y*gammaPDFReal ν rate y)
      φ.prop.1 φ.prop.2 hg.1 hg.2.1 hg.2.2
    have h₁ : X test v = ∫ x, A ε v x*φ.val x :=
      cirPriceValueTest_gammaMoment hν hr j heavy (hε ε) v φ.val φ.prop.1 φ.prop.2 hS hC hI
    have h₂ : D test u = -(∫ x, A ε u x*deriv φ.val x) :=
      cirPriceWeakDerivativeTest_gammaMoment hν hr j heavy (hε ε) u φ.val φ.prop.1 φ.prop.2 hS hC hI
    exact (hL _).trans (h₁.symm.trans ((hWeak test).trans (h₂.trans (congrArg Neg.neg (hR _)).symm)))
  have hCut : Tendsto (fun ε : ℝ => (hε ε).toLp (ψε ε)) (𝓝[>] 0) (𝓝 (hψ.toLp ψ)) :=
    tendsto_cirGammaMomentCutoff hψ
  have hL₀ : Tendsto (fun ε => L (A ε v)) (𝓝[>] 0) (𝓝 (L (M v))) :=
    (L.continuous.tendsto _).comp (tendsto_cirSpatialFactorMoment_of_profile hν hr j heavy hε hψ hCut 0 v)
  have hR₀ : Tendsto (fun ε => Dφ (A ε u)) (𝓝[>] 0) (𝓝 (Dφ (M u))) :=
    (Dφ.continuous.tendsto _).comp (tendsto_cirSpatialFactorMoment_of_profile hν hr j heavy hε hψ hCut 0 u)
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
  have hFinal := tendsto_nhds_unique_of_eventuallyEq hL₀ hR₀ (hPos.mono he)
  exact (hL _).symm.trans (hFinal.trans (congrArg Neg.neg (hR _)))

end DufetelleMath.MathematicalFinance
