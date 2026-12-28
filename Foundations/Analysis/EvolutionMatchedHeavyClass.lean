/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.EvolutionDenseClassTransfer

/-! Unique heavy evolution for matched bounded forms and loads. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "D" X => (X →L[ℝ] ℝ)
local notation "S" X => (Lp (X →L[ℝ] D X) ⊤ τ : Type _)
local notation "F" X => (Lp (D X) 2 τ : Type _)

/-- When dense physical tests match, the heavy inverse recovers the
same restricted state as the unique light local solution. -/
theorem exists_matchedHeavyEvolutionOfClass
    (Q : Y →L[ℝ] X) (J : X →L[ℝ] D X) (K : Y →L[ℝ] D Y) (A : S X) (B : S Y)
    (g₀ : zeroTraceTimeGraph (μ := τ) J 0) (f₀ : F X) (f₁ : F Y)
    (E₁ : zeroTraceTimeGraph (μ := τ) K 0 ≃L[ℝ] F Y)
    (hE₁ : E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass K B)
    (hg₀ : zeroTraceEvolutionOfClass J A g₀ = f₀) (hInj : Function.Injective (zeroTraceEvolutionOfClass J A))
    (v : ℕ → X) (w : ℕ → Y) (hv : DenseRange v)
    (hMass : ∀ n y, J (Q y) (v n) = K y (w n))
    (hForm : ∀ n, ∀ᵐ t ∂τ, ∀ y, A t (Q y) (v n) = B t y (w n))
    (hLoad : ∀ n, ∀ᵐ t ∂τ, f₀ t (v n) = f₁ t (w n)) :
    ∃ g₁ : zeroTraceTimeGraph (μ := τ) K 0,
      zeroTraceEvolutionOfClass K B g₁ = f₁ ∧ Q.compLpL 2 τ g₁.val.1 = g₀.val.1 ∧
        ‖g₁‖ ≤ ‖E₁.symm.toContinuousLinearMap‖*‖f₁‖ := by
  let g₁ := E₁.symm f₁
  have hg₁ : zeroTraceEvolutionOfClass K B g₁ = f₁ :=
    (DFunLike.congr_fun hE₁.symm g₁).trans (E₁.apply_symm_apply _)
  obtain ⟨g,hg,hgState⟩ := exists_zeroTraceEvolutionOfClass_of_transferred_tests Q J K A B g₁ f₀ f₁ hg₁ v w hv hMass hForm hLoad
  have he : g = g₀ := hInj (hg.trans hg₀.symm)
  exact ⟨g₁,hg₁,hgState.symm.trans (congrArg (fun u : zeroTraceTimeGraph (μ := τ) J 0 => u.val.1) he),
    E₁.symm.toContinuousLinearMap.le_opNorm _⟩

/-- Loads that agree on a pair of tests retain the agreement when added. -/
theorem add_matchedEvolutionLoads (u : X) (v : Y) (f₀ r₀ : F X) (f₁ r₁ : F Y)
    (hf : ∀ᵐ t ∂τ, f₀ t u = f₁ t v) (hr : ∀ᵐ t ∂τ, r₀ t u = r₁ t v) :
    ∀ᵐ t ∂τ, (f₀+r₀ : F X) t u = (f₁+r₁ : F Y) t v := by
  filter_upwards [hf,hr,Lp.coeFn_add f₀ r₀,Lp.coeFn_add f₁ r₁] with t hf hr h₀ h₁
  calc
    _ = f₀ t u+r₀ t u := congrArg (fun l : D X => l u) h₀
    _ = f₁ t v+r₁ t v := congrArg₂ (·+·) hf hr
    _ = _ := congrArg (fun l : D Y => l v) h₁.symm

end DufetelleMath.Analysis
