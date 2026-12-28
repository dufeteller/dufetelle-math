/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointPositiveRoot
import DufetelleMath.MathematicalFinance.CIRFactorJointEmbedding

/-! Analytic increments of variance and covariance without division by the reference correlation. -/

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

private theorem analyticProductAt {X D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (M : D →L[ℝ] D →L[ℝ] D) {u v : X → D} (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (fun x => M (u x) (v x)) 0 :=
  (M.analyticAt_bilinear (u 0,v 0)).comp (f := fun x => (u x,v x)) (hu.prod hv)

private theorem pairZero {X D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (M : D →L[ℝ] D →L[ℝ] D) (a c v : X →L[ℝ] D) (f : D → D) (h₀ : f 0 = 0) :
    let d (p : X) := a p + f (v p) + M (a p) (f (v p))
    d 0 = 0 ∧ c 0 + M (c 0) (d 0) = 0 := by
  intro d
  simp [d,h₀]

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "G" => (cirFactorDirections T : Type)
local notation "X" => (G × D × D)
local notation "V" => cirJointVarianceValue
local notation "M" => cirJointDirectionProduct T s

private theorem covarianceProduct (p : X) (r : D) (t : Θ) (z : State)
    (hr : 1 + V r t z = Real.sqrt (1 + V p.2.1 t z)) :
    let a := cirFactorJointEmbedding T s p.1
    let d := a + r + M a r
    let b := p.2.2 + M p.2.2 d
    ∀ ρ : ℝ, ρ * V d t z + V b t z =
      (ρ + V p.2.2 t z) * (1 + cirFactorDirectionE p.1 t z.2) *
        Real.sqrt (1 + V p.2.1 t z) - ρ := by
  intro a d b ρ
  have h := cirJointVarianceValue_linear (s := s) t z
  have he (v w : D) : V (v+w) t z = V v t z + V w t z := h.map_add v w
  have hd : V d t z = cirFactorDirectionE p.1 t z.2 + V r t z +
      cirFactorDirectionE p.1 t z.2 * V r t z := by
    exact (he _ _).trans (congrArg₂ (· + ·)
      ((he a r).trans (congrArg (· + V r t z) (cirFactorJointEmbedding_value s p.1 t z)))
      ((cirJointDirectionProduct_value a r t z).trans
        (congrArg (· * V r t z) (cirFactorJointEmbedding_value s p.1 t z))))
  have hb : V b t z = V p.2.2 t z + V p.2.2 t z * V d t z :=
    (he _ _).trans (congrArg (V p.2.2 t z + ·) (cirJointDirectionProduct_value p.2.2 d t z))
  rw [hb,hd,← hr]
  ring

variable (T s)

/-- Increments in the source with the reference correlation and in the
source with unit covariance coefficient. The same formula holds at ρ = 0. -/
theorem exists_cirJointCovarianceProfile :
    ∃ d b : X → D, AnalyticAt ℝ d 0 ∧ AnalyticAt ℝ b 0 ∧ d 0 = 0 ∧ b 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : X), ∀ (t : Θ) (z : State) (ρ : ℝ),
        ρ * V (d p) t z + V (b p) t z =
          (ρ + V p.2.2 t z) * (1 + cirFactorDirectionE p.1 t z.2) *
            Real.sqrt (1 + V p.2.1 t z) - ρ := by
  let a := (cirFactorJointEmbedding T s).comp (ContinuousLinearMap.fst ℝ G (D × D))
  let v := (ContinuousLinearMap.fst ℝ D D).comp (ContinuousLinearMap.snd ℝ G (D × D))
  let c := (ContinuousLinearMap.snd ℝ D D).comp (ContinuousLinearMap.snd ℝ G (D × D))
  obtain ⟨f,hf,h₀,he⟩ := exists_cirJointPositiveRoot T s
  let r (p : X) := f (v p)
  have hr : AnalyticAt ℝ r 0 :=
    (show AnalyticAt ℝ f (v 0) by rw [map_zero]; exact hf).comp (v.analyticAt 0)
  let d (p : X) := a p + r p + M (a p) (r p)
  let b (p : X) := c p + M (c p) (d p)
  have hd : AnalyticAt ℝ d 0 :=
    ((a.analyticAt 0).add hr).add (analyticProductAt M (a.analyticAt 0) hr)
  have hb : AnalyticAt ℝ b 0 := (c.analyticAt 0).add (analyticProductAt M (c.analyticAt 0) hd)
  have ht : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using v.continuous.continuousAt (x := 0) |>.tendsto
  have hz := pairZero M a c v f h₀
  refine ⟨d,b,hd,hb,hz.1,hz.2,?_⟩
  exact (ht.eventually he).mono fun p h t z => covarianceProduct p (r p) t z (h t z)

end DufetelleMath.MathematicalFinance
