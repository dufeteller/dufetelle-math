/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaPath

/-! The inverse tilted test and its horizontal partner satisfy the same matching identity as the stationary profiles. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
variable (hT : 0 < T) (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < d) (ha : ∀ t, d ≤ α t)
local notation "pt" => clampTimeInterval hT.le
local notation "P[" h "," t "]" => cirMovingGammaClass h (hd.le.trans (ha t))
local notation "path[" h "]" => cirMovingGammaPath α hd ha h
local notation "val[" h "]" => fun t => path[h] (pt t)

theorem cirMovingGammaTest_smooth (hs : ContDiff ℝ ∞ ψ) (z : ℝ) :
    ContDiff ℝ ∞ (cirMovingGammaTest z ψ) := by
  unfold cirMovingGammaTest
  fun_prop

theorem exists_cirMovingMatchedProfiles (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hs : ContDiff ℝ ∞ ψ) (hm : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y) :
    ∃ b bx : Lp H ⊤ τ, ‖b‖ ≤ ‖hψ.toLp ψ‖ ∧ ‖bx‖ ≤ ‖hψx.toLp ψx‖ ∧
      (val[hψ]) =ᵐ[τ] b ∧
      (∀ᵐ t ∂τ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ b t =ᵐ[γ] f) ∧
      ∀ᵐ t ∂τ, ∀ᵐ y ∂γ, bx t y*Real.sqrt (rate*y/ν) = b t y := by
  obtain ⟨b,hb,eb⟩ := exists_cirMovingGammaPath_class hT (path[hψ])
  obtain ⟨bx,hx,ex⟩ := exists_cirMovingGammaPath_class hT (path[hψx])
  refine ⟨b,bx,hb.trans (norm_cirMovingGammaPath_le α hd ha hψ),
    hx.trans (norm_cirMovingGammaPath_le α hd ha hψx),eb,?_,?_⟩
  · filter_upwards [eb] with t ht
    rw [← ht]
    exact ⟨_,cirMovingGammaTest_smooth hs (α (pt t)),cirMovingGammaClass_ae hψ (hd.le.trans (ha (pt t)))⟩
  · filter_upwards [eb,ex] with t ht ht'
    rw [← ht,← ht']
    have hz := hd.le.trans (ha (pt t))
    change ∀ᵐ y ∂γ, cirMovingGammaClass hψx hz y * _ = cirMovingGammaClass hψ hz y
    filter_upwards [cirMovingGammaClass_ae hψx hz,cirMovingGammaClass_ae hψ hz,hm] with y hy hy' eq
    rw [hy,hy',cirMovingGammaTest,cirMovingGammaTest,mul_assoc,eq]

end DufetelleMath.MathematicalFinance
