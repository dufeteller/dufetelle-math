/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyEntropyFunctional

/-! Continuity of the regularized current pairing under strong L²
convergence of the density, gradient and current. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

theorem energyEntropyCurvature_memLp_top {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {ε : ℝ} (hε : 0 < ε) (p : Z → ℝ) (hp : AEStronglyMeasurable p μ) :
    MemLp (fun z => energyEntropyCurvature ε (p z)) ∞ μ :=
  memLp_top_of_bound ((energyEntropyCurvature_continuous hε).comp_aestronglyMeasurable hp)
    ε⁻¹ (ae_of_all _ (fun z => by
      have h := energyEntropyCurvature_mem_Icc hε (p z)
      simpa only [Real.norm_of_nonneg h.1] using h.2))

theorem integrable_energyEntropy_current_pairing {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {ε : ℝ} (hε : 0 < ε) (p g j : Z → ℝ) (hp : AEStronglyMeasurable p μ)
    (hg : MemLp g 2 μ) (hj : MemLp j 2 μ) :
    Integrable (fun z => energyEntropyCurvature ε (p z)*g z*j z) μ :=
  ((energyEntropyCurvature_memLp_top hε p hp).mul (r := 2) hg).integrable_mul hj

theorem tendsto_energyEntropy_current_pairing {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {ε : ℝ} (hε : 0 < ε) (p g j : ℕ → Z → ℝ) (P G J : Z → ℝ)
    (ip : ∀ n, MemLp (p n) 2 μ) (iP : MemLp P 2 μ)
    (ig : ∀ n, MemLp (g n) 2 μ) (iG : MemLp G 2 μ)
    (ij : ∀ n, MemLp (j n) 2 μ) (iJ : MemLp J 2 μ)
    (hp : Tendsto (fun n => (ip n).toLp (p n)) atTop (𝓝 (iP.toLp P)))
    (hg : Tendsto (fun n => (ig n).toLp (g n)) atTop (𝓝 (iG.toLp G)))
    (hj : Tendsto (fun n => (ij n).toLp (j n)) atTop (𝓝 (iJ.toLp J))) :
    Tendsto (fun n => ∫ z, energyEntropyCurvature ε (p n z)*g n z*j n z ∂μ) atTop
      (𝓝 (∫ z, energyEntropyCurvature ε (P z)*G z*J z ∂μ)) := by
  let c := fun p : Lp ℝ 2 μ => fun z => energyEntropyCurvature ε (p z)
  let hc := fun p : Lp ℝ 2 μ => energyEntropyCurvature_memLp_top hε p (Lp.aestronglyMeasurable p)
  let W := fun (p g : Lp ℝ 2 μ) => ((hc p).mul (r := 2) (Lp.memLp g)).toLp (fun z => c p z*g z)
  have hw : Tendsto (fun n => W ((ip n).toLp (p n)) ((ig n).toLp (g n))) atTop
      (𝓝 (W (iP.toLp P) (iG.toLp G))) := tendsto_energyEntropy_gradient hε _ _ _ _ hp hg
  have E (p g j : Z → ℝ) (ip : MemLp p 2 μ) (ig : MemLp g 2 μ) (ij : MemLp j 2 μ) :
      ⟪W (ip.toLp p) (ig.toLp g),ij.toLp j⟫_ℝ = ∫ z, energyEntropyCurvature ε (p z)*g z*j z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(((hc (ip.toLp p)).mul (r := 2) (Lp.memLp (ig.toLp g))).coeFn_toLp),
      ip.coeFn_toLp,ig.coeFn_toLp,ij.coeFn_toLp] with z h₁ h₂ h₃ h₄
    change W (ip.toLp p) (ig.toLp g) z=c (ip.toLp p) z*(ig.toLp g) z at h₁
    rw [Real.inner_apply,h₁,h₃,h₄]
    change energyEntropyCurvature ε (ip.toLp p z)*g z*j z=_
    rw [h₂]
  have h := hw.inner (𝕜 := ℝ) hj
  simpa only [E] using h

end LSV
