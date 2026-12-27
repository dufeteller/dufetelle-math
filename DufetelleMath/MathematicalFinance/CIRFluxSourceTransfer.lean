/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyWeakTestWeight
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! Flux sources and their compatibility under restriction of the CIR weight. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirFluxGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFluxGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- The dual load of a normalized flux pair at its chosen spatial weight. -/
noncomputable def cirEnergyFluxFunctional {ν rate : ℝ} {μ : Measure (ℝ × ℝ)}
    [IsLocallyFiniteMeasure μ] (F G : Lp ℝ 2 μ)
    (X Y : cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ) :
    cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ :=
  (innerSL ℝ F).comp X+(innerSL ℝ G).comp Y

/-- The two flux charges are bounded by the product of their pivot norm
and the corresponding graph test-coordinate norm. -/
theorem cirEnergyFluxFunctional_norm_le {ν rate : ℝ} {μ : Measure (ℝ × ℝ)}
    [IsLocallyFiniteMeasure μ] (F G : Lp ℝ 2 μ)
    (X Y : cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ) :
    ‖cirEnergyFluxFunctional F G X Y‖ ≤ ‖F‖*‖X‖+‖G‖*‖Y‖ := by
  unfold cirEnergyFluxFunctional
  calc
    _ ≤ ‖(innerSL ℝ F).comp X‖+‖(innerSL ℝ G).comp Y‖ :=
      norm_add_le ((innerSL ℝ F).comp X) ((innerSL ℝ G).comp Y)
    _ ≤ ‖innerSL ℝ F‖*‖X‖+‖innerSL ℝ G‖*‖Y‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = _ := by rw [innerSL_apply_norm, innerSL_apply_norm]

/-- The flux functional realizes the same pairing as the flux part of the
bilinear form. -/
theorem cirEnergyFluxFunctional_integral {ν rate : ℝ} {μ : Measure (ℝ × ℝ)}
    [IsLocallyFiniteMeasure μ] (F G : Lp ℝ 2 μ)
    (X Y : cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ)
    (v : cirClosedEnergyGraph ν rate μ) :
    cirEnergyFluxFunctional F G X Y v = ∫ z, (F z*X v z+G z*Y v z) ∂μ := by
  have hX := (Lp.memLp F).integrable_mul (Lp.memLp (X v))
  have hY := (Lp.memLp G).integrable_mul (Lp.memLp (Y v))
  change ⟪F, X v⟫_ℝ + ⟪G, Y v⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def]
  simp only [Real.inner_apply]
  exact (integral_add (f := fun z => F z*X v z) (g := fun z => G z*Y v z) hX hY).symm

/-- On a compact test, the corrected graph coordinates give the physical
weighted derivatives of that test. -/
theorem cirFluxFunctional_on_interior_test {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (F G : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)) {L σ : ℝ × ℝ → ℝ} {B C : ℝ}
    (hL : AEStronglyMeasurable L (cirEnergyMeasure ν rate j heavy))
    (hσ : AEStronglyMeasurable σ (cirEnergyMeasure ν rate j heavy))
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖L z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖σ z‖ ≤ C)
    (v : cirInteriorTests) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν)
    let y (z : ℝ × ℝ) := Real.sqrt z.2
    cirEnergyFluxFunctional F G (cirEnergyFluxTestCoordinate hν hr j heavy false hL hB)
      (cirEnergyFluxTestCoordinate hν hr j heavy true hσ hC) (cirInteriorTestOnGraph ν rate μ v) =
      ∫ z, F z*(m z*fderiv ℝ v.val z (1,0)+L z*m z*v.val z)+
        G z*(y z*fderiv ℝ v.val z (0,1)+σ z*y z*v.val z) ∂μ := by
  intro μ m y
  rw [cirEnergyFluxFunctional_integral]
  apply integral_congr_ae
  let V := cirInteriorTestOnGraph ν rate μ v
  filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j heavy false hL hB V,
    cirEnergyFluxTestCoordinate_ae hν hr j heavy true hσ hC V,
    cirClosedEnergyGraph_component_on_test ν rate μ 0 v,
    cirClosedEnergyGraph_component_on_test ν rate μ 1 v,
    cirClosedEnergyGraph_component_on_test ν rate μ 2 v] with z hx hy h₀ h₁ h₂
  change cirClosedEnergyGraph_component ν rate μ 0 V z = v.val z at h₀
  change cirClosedEnergyGraph_component ν rate μ 1 V z = m z*fderiv ℝ v.val z (1,0) at h₁
  change cirClosedEnergyGraph_component ν rate μ 2 V z = y z*fderiv ℝ v.val z (0,1) at h₂
  change cirEnergyFluxTestCoordinate hν hr j heavy false hL hB V z =
    cirClosedEnergyGraph_component ν rate μ 1 V z + L z*m z*cirClosedEnergyGraph_component ν rate μ 0 V z at hx
  change cirEnergyFluxTestCoordinate hν hr j heavy true hσ hC V z =
    cirClosedEnergyGraph_component ν rate μ 2 V z + σ z*y z*cirClosedEnergyGraph_component ν rate μ 0 V z at hy
  rw [hx,hy,h₀,h₁,h₂]

/-- Compatible normalized fluxes yield identical physical sources on a
light compact test and its divided heavy lift. -/
theorem cirFluxFunctional_heavy_light_pairing {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (F₀ G₀ : Lp ℝ 2 (cirEnergyMeasure ν rate j false))
    (F₁ G₁ : Lp ℝ 2 (cirEnergyMeasure ν rate j true))
    {L₀ L₁ σ₁ : ℝ × ℝ → ℝ} {B₀ B₁ C₁ : ℝ}
    (hL₀ : AEStronglyMeasurable L₀ (cirEnergyMeasure ν rate j false))
    (hL₁ : AEStronglyMeasurable L₁ (cirEnergyMeasure ν rate j true))
    (hσ₁ : AEStronglyMeasurable σ₁ (cirEnergyMeasure ν rate j true))
    (hB₀ : ∀ᵐ z ∂cirEnergyMeasure ν rate j false, ‖L₀ z‖ ≤ B₀)
    (hB₁ : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖L₁ z‖ ≤ B₁)
    (hC₁ : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖σ₁ z‖ ≤ C₁)
    (hF : F₁ =ᵐ[cirEnergyMeasure ν rate j false] F₀)
    (hG : G₁ =ᵐ[cirEnergyMeasure ν rate j false] G₀)
    (hL : L₁ =ᵐ[cirEnergyMeasure ν rate j false] L₀)
    (hσ : σ₁ =ᵐ[cirEnergyMeasure ν rate j true] fun z => (1+z.2)⁻¹)
    (v : cirInteriorTests) :
    let μ₀ := cirEnergyMeasure ν rate j false
    let μ₁ := cirEnergyMeasure ν rate j true
    let hσ₀ : AEStronglyMeasurable (0 : ℝ × ℝ → ℝ) μ₀ := aestronglyMeasurable_zero
    let hC₀ : ∀ᵐ z ∂μ₀, ‖(0 : ℝ × ℝ → ℝ) z‖ ≤ 0 := ae_of_all _ fun _ => norm_zero.le
    cirEnergyFluxFunctional F₁ G₁ (cirEnergyFluxTestCoordinate hν hr j true false hL₁ hB₁)
        (cirEnergyFluxTestCoordinate hν hr j true true hσ₁ hC₁)
        (cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest v)) =
      cirEnergyFluxFunctional F₀ G₀ (cirEnergyFluxTestCoordinate hν hr j false false hL₀ hB₀)
        (cirEnergyFluxTestCoordinate hν hr j false true hσ₀ hC₀) (cirInteriorTestOnGraph ν rate μ₀ v) := by
  intro μ₀ μ₁ hσ₀ hC₀
  let g := (cirHeavyDividedInteriorTest v).val
  let m (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν)
  let y (z : ℝ × ℝ) := Real.sqrt z.2
  rw [cirFluxFunctional_on_interior_test hν hr j true F₁ G₁ hL₁ hσ₁ hB₁ hC₁,
    cirFluxFunctional_on_interior_test hν hr j false F₀ G₀ hL₀ hσ₀ hB₀ hC₀]
  calc
    _ = ∫ z, F₁ z*(m z*fderiv ℝ g z (1,0)+L₁ z*m z*g z)+
        G₁ z*(y z*fderiv ℝ g z (0,1)+(1+z.2)⁻¹*y z*g z)+0*g z ∂μ₁ := by
      apply integral_congr_ae
      filter_upwards [hσ] with z hz
      simp only [hz, g, m, y, zero_mul, add_zero]
    _ = ∫ z, F₁ z*(m z*fderiv ℝ v.val z (1,0)+L₁ z*m z*v.val z)+
        G₁ z*(y z*fderiv ℝ v.val z (0,1))+0*v.val z ∂μ₀ :=
      cirHeavyDividedInteriorTest_localPairing hν hr j F₁ G₁ L₁ 0 v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF,hG,hL] with z hf hg hl
      simp only [hf,hg,hl,m,y,Pi.zero_apply,zero_mul,add_zero]

end DufetelleMath.MathematicalFinance
