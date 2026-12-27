/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMassProfilePairing
import Foundations.MeasureTheory.BoundedRealLpMultiplier
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Time regularity of mass profiles weighted by a bounded joint test. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate T B : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "I" => Icc (0 : ℝ) T
local notation "J" => Ioo (0 : ℝ) T

private theorem exists_jointProfile_multiplier {φ : ℝ × ℝ → ℝ} (hφ : MemLp φ ⊤ μ) :
    ∃ M : H →L[ℝ] H, (∀ u y : H, inner ℝ u (M y) = inner ℝ (M u) y) ∧
      ∀ (p : ℝ → ℝ) (y Y : H), (∀ᵐ z ∂μ, y z = p z.1) →
        (∀ᵐ z ∂μ, Y z = p z.1 * φ z) → Y = M y := by
  have hb := ae_le_lpNorm_exponent_top hφ
  let M : H →L[ℝ] H := boundedRealLpMultiplier hφ.aestronglyMeasurable hb
  have hM (y : H) : ∀ᵐ z ∂μ, M y z = φ z * y z :=
    boundedRealLpMultiplier_ae hφ.aestronglyMeasurable hb y
  refine ⟨M, ?_, ?_⟩
  · intro u y
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM y, hM u] with z hy hu
    rw [Real.inner_apply, Real.inner_apply, hy, hu]
    ring
  · intro p y Y hy hY
    apply Lp.ext
    filter_upwards [hM y, hy, hY] with z hz hz' hz''
    rw [hz, hz', hz'', mul_comm]

include hν hr in
/-- A fixed essentially bounded joint test transports the time derivative
of the mass profile pairing to the weighted pairing at interior times. -/
theorem hasDerivAt_cirJointGeneratorProfile_inner (f g : ℝ → ℝ → ℝ) (v : ℝ → H)
    (hv : ∀ t ∈ I, ∀ᵐ z ∂μ, v t z = f t z.1)
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => f s x) (g t x) t)
    (hB : ∀ t ∈ J, ∀ x, ‖g t x‖ ≤ B)
    (φ : ℝ × ℝ → ℝ) (hφ : MemLp φ ⊤ μ) (V : ℝ → H)
    (hV : ∀ t ∈ I, ∀ᵐ z ∂μ, V t z = f t z.1 * φ z)
    (t : ℝ) (ht : t ∈ J) (w : H) (hw : ∀ᵐ z ∂μ, w z = g t z.1)
    (W : H) (hW : ∀ᵐ z ∂μ, W z = g t z.1 * φ z) (u : H) :
    HasDerivAt (fun s => inner ℝ u (V s)) (inner ℝ u W) t := by
  obtain ⟨M, hinner, hM⟩ := exists_jointProfile_multiplier hφ
  rw [hM (g t) w W hw hW, hinner]
  apply (hasDerivAt_cirMassProfile_inner hν hr f g v hv hd hB t ht w hw (M u)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hs' := Ioo_subset_Icc_self hs
  rw [hM (f s) (v s) (V s) (hv s hs') (hV s hs'), hinner]

include hν hr in
/-- Multiplication by a fixed essentially bounded joint test preserves
the Lipschitz estimate on the closed time interval. -/
theorem exists_cirJointGeneratorProfile_lipschitz (f g : ℝ → ℝ → ℝ) (v : ℝ → H)
    (hv : ∀ t ∈ I, ∀ᵐ z ∂μ, v t z = f t z.1)
    (hc : ∀ x, ContinuousOn (fun s => f s x) I)
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => f s x) (g t x) t)
    (hB : ∀ t ∈ J, ∀ x, ‖g t x‖ ≤ B)
    (φ : ℝ × ℝ → ℝ) (hφ : MemLp φ ⊤ μ) (V : ℝ → H)
    (hV : ∀ t ∈ I, ∀ᵐ z ∂μ, V t z = f t z.1 * φ z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ I, ∀ t ∈ I, ‖V s - V t‖ ≤ K*‖s-t‖ := by
  obtain ⟨M, _, hM⟩ := exists_jointProfile_multiplier hφ
  obtain ⟨K, hK, hLip⟩ := exists_cirMassProfile_lipschitz hν hr f g v hv hc hd hB
  have he (s : ℝ) (hs : s ∈ I) := hM (f s) (v s) (V s) (hv s hs) (hV s hs)
  refine ⟨‖M‖ * K, mul_nonneg (norm_nonneg _) hK, ?_⟩
  intro s hs t ht
  rw [he s hs, he t ht, ← map_sub, mul_assoc]
  exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hLip s hs t ht) (norm_nonneg _))

end DufetelleMath.MathematicalFinance
