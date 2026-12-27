/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy

/-! Convert a gradient and tail energy budget into the physical Gårding estimate. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DufetelleMath.MathematicalFinance

private theorem cirGraphComponent_sq_integral {ν rate : ℝ}
    {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ] (i : Fin 3) (u : cirClosedEnergyGraph ν rate μ) :
    ‖cirClosedEnergyGraph_component ν rate μ i u‖^2 =
      ∫ z, (u.val z i)^2 ∂μ := by
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  change ‖L.compLpL 2 μ u.val‖^2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL (p := 2) (μ := μ) u.val] with z hz
  change L.compLpL 2 μ u.val z = u.val z i at hz
  change ⟪L.compLpL 2 μ u.val z, L.compLpL 2 μ u.val z⟫_ℝ = _
  simp [hz, pow_two]

/-- In the closed physical graph, the graph norm is the exact sum of the
three squared component energies. -/
theorem cirClosedEnergyGraph_norm_sq_eq_components {ν rate : ℝ}
    {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ] (u : cirClosedEnergyGraph ν rate μ) :
    let C := cirClosedEnergyGraph_component ν rate μ
    ‖u‖^2 = ‖C 0 u‖^2 + ‖C 1 u‖^2 + ‖C 2 u‖^2 := by
  intro C
  change ‖u.val‖^2 = _
  have hi (i : Fin 3) : Integrable (fun z => (u.val z i)^2) μ := by
    let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
    refine (Lp.memLp (L.compLpL 2 μ u.val)).integrable_sq.congr ?_
    filter_upwards [L.coeFn_compLpL (p := 2) (μ := μ) u.val] with z hz
    change L.compLpL 2 μ u.val z = u.val z i at hz
    exact congrArg (fun t : ℝ => t^2) hz
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, cirGraphComponent_sq_integral,
    cirGraphComponent_sq_integral, cirGraphComponent_sq_integral]
  have h01 := integral_add (hi 0) (hi 1)
  have h012 := integral_add ((hi 0).add (hi 1)) (hi 2)
  simp only [Pi.add_apply] at h01 h012
  rw [← h01, ← h012]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change ⟪u.val z, u.val z⟫_ℝ = (u.val z 0)^2+(u.val z 1)^2+(u.val z 2)^2
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]

/-- A stationary tail budget linear in the variance and its square root
can be absorbed into the vertical energy when the variance is small. -/
theorem cirStationaryGarding_of_variance_tail_budget_at_weight {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {dx dy C₀ C₁ : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {a : ℝ} (ha : 0 < a)
    (ha₁ : a ≤ 1) (ha₂ : a ≤ (dy/(4*(4/rate^2)*(C₁+1)))^2)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) (energy : ℝ)
    (hEnergy : let μ := cirEnergyMeasure ν rate j heavy
      let C := cirClosedEnergyGraph_component ν rate μ
      let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
      a*dx*‖C 1 u‖^2 + dy*‖C 2 u‖^2 - C₀*‖C 0 u‖^2 -
        C₁*(a+Real.sqrt a)*‖H u‖^2 ≤ energy) :
    let κ := min (a*dx) (dy/2)
    let β := C₀ + C₁*(a+Real.sqrt a)*(2*(if heavy then ν+1 else ν)/rate) + κ
    0 < κ ∧ 0 ≤ β ∧ κ*‖u‖^2 ≤ energy +
      β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2 := by
  intro κ β
  let μ := cirEnergyMeasure ν rate j heavy
  let C := cirClosedEnergyGraph_component ν rate μ
  let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let tail := C₁*(a+Real.sqrt a)
  let v := 4/rate^2
  let m := 2*(if heavy then ν+1 else ν)/rate
  have hν₀ : 0 < ν := by linarith
  have hm : 0 ≤ m := by
    dsimp [m]
    cases heavy <;> simp <;> positivity
  have hv : 0 < v := by positivity
  have ht : 0 ≤ tail := by positivity
  have harg : 0 < dy/(4*v*(C₁+1)) := by positivity
  have hs : Real.sqrt a ≤ dy/(4*v*(C₁+1)) := (Real.sqrt_le_left harg.le).2 ha₂
  have has : a ≤ Real.sqrt a := (Real.le_sqrt ha.le ha.le).mpr (by
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha₁)])
  have htV : tail*v ≤ dy/2 := by
    have he : (C₁+1)*(2*(dy/(4*v*(C₁+1))))*v = dy/2 := by
      field_simp [hv.ne', show C₁+1 ≠ 0 by positivity]
      norm_num
    calc
      _ ≤ C₁*(2*Real.sqrt a)*v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [has]) hC₁) hv.le
      _ ≤ (C₁+1)*(2*(dy/(4*v*(C₁+1))))*v :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith only [hs])
          (by positivity) (by positivity)) hv.le
      _ = _ := he
  have htail : ‖H u‖^2 ≤ m*‖C 0 u‖^2 + v*‖C 2 u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have he : (∫ z, ⟪H u z, H u z⟫_ℝ ∂μ) =
        ∫ z, (Real.sqrt z.2*C 0 u z)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z hz
      change H u z = Real.sqrt z.2*C 0 u z at hz
      rw [Real.inner_apply, hz, pow_two]
    rw [he]
    exact (cirClosedEnergyGraph_hardy_multiplier hν hr j heavy false u).2
  have hLoss := (mul_le_mul_of_nonneg_left htail ht).trans (show
      tail * (m*‖C 0 u‖^2 + v*‖C 2 u‖^2) ≤ tail*m*‖C 0 u‖^2 + dy/2*‖C 2 u‖^2 by
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htV (sq_nonneg _)))
  have hκ : 0 < κ := lt_min (mul_pos ha hdx) (by positivity)
  have hκx : κ ≤ a*dx := min_le_left _ _
  have hκy : κ ≤ dy/2 := min_le_right _ _
  refine ⟨hκ, by dsimp [β]; positivity, ?_⟩
  rw [cirClosedEnergyGraph_norm_sq_eq_components]
  change κ * (‖C 0 u‖^2+‖C 1 u‖^2+‖C 2 u‖^2) ≤ _
  dsimp [β]
  change a*dx*‖C 1 u‖^2+dy*‖C 2 u‖^2-C₀*‖C 0 u‖^2-tail*‖H u‖^2 ≤ energy at hEnergy
  have hx := mul_le_mul_of_nonneg_right hκx (sq_nonneg ‖C 1 u‖)
  have hy := mul_le_mul_of_nonneg_right hκy (sq_nonneg ‖C 2 u‖)
  change κ * _ ≤ energy + (C₀+tail*m+κ)*‖C 0 u‖^2
  linarith only [hEnergy,hLoss,hx,hy]

/-- A stationary tail budget linear in the variance and its square root
can be absorbed into the vertical energy when the variance is small. -/
theorem cirStationaryGarding_of_variance_tail_budget {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {dx dy C₀ C₁ : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {a : ℝ} (ha : 0 < a)
    (ha₁ : a ≤ 1) (ha₂ : a ≤ (dy/(4*(4/rate^2)*(C₁+1)))^2)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) (energy : ℝ)
    (hEnergy : let μ := cirEnergyMeasure ν rate j false
      let C := cirClosedEnergyGraph_component ν rate μ
      let H := cirClosedEnergyGraph_hardyMul hν hr j false false
      a*dx*‖C 1 u‖^2 + dy*‖C 2 u‖^2 - C₀*‖C 0 u‖^2 -
        C₁*(a+Real.sqrt a)*‖H u‖^2 ≤ energy) :
    let κ := min (a*dx) (dy/2)
    let β := C₀ + C₁*(a+Real.sqrt a)*(2*ν/rate) + κ
    0 < κ ∧ 0 ≤ β ∧ κ*‖u‖^2 ≤ energy +
      β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0 u‖^2 :=
  cirStationaryGarding_of_variance_tail_budget_at_weight hν hr j false hdx hdy hC₀ hC₁ ha ha₁ ha₂ u energy hEnergy

end DufetelleMath.MathematicalFinance
