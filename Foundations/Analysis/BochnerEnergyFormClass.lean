/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerPair
import Foundations.Analysis.BoundedBochnerBilinear

/-! Lift the two normalized flux pairings and reaction to bounded time fields. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α R S X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The first flux is linear in its raw coefficients, the second is fixed,
and both test coordinates depend affinely on their scores. A separate
linear coefficient multiplies the reaction coordinate. -/
noncomputable def bochnerEnergyFormClass (pair : X →L[ℝ] X →L[ℝ] Y) (F : R →L[ℝ] X)
    (L M Q : S →L[ℝ] X) (x₀ y₀ g₀ s₀ : X)
    (b : Lp R ⊤ μ) (ℓ σ q : Lp S ⊤ μ) : Lp Y ⊤ μ :=
  let x := boundedBochnerConstant μ x₀+L.compLpL ⊤ μ ℓ
  let y := boundedBochnerConstant μ y₀+M.compLpL ⊤ μ σ
  lpTopBilinear pair (F.compLpL ⊤ μ b) x+lpTopBilinear pair (boundedBochnerConstant μ g₀) y+
    lpTopBilinear pair (Q.compLpL ⊤ μ q) (boundedBochnerConstant μ s₀)

/-- The lifted form agrees with the pointwise energy pairing. -/
theorem bochnerEnergyFormClass_ae (pair : X →L[ℝ] X →L[ℝ] Y) (F : R →L[ℝ] X)
    (L M Q : S →L[ℝ] X) (x₀ y₀ g₀ s₀ : X)
    (b : Lp R ⊤ μ) (ℓ σ q : Lp S ⊤ μ) :
    bochnerEnergyFormClass pair F L M Q x₀ y₀ g₀ s₀ b ℓ σ q =ᵐ[μ] fun t =>
      pair (F (b t)) (x₀+L (ℓ t))+pair g₀ (y₀+M (σ t))+pair (Q (q t)) s₀ := by
  let U := F.compLpL ⊤ μ b
  let V := Q.compLpL ⊤ μ q
  let L₀ := boundedBochnerConstant μ x₀
  let M₀ := boundedBochnerConstant μ y₀
  let G := boundedBochnerConstant μ g₀
  let S₀ := boundedBochnerConstant μ s₀
  let L₁ := L.compLpL ⊤ μ ℓ
  let M₁ := M.compLpL ⊤ μ σ
  let A := lpTopBilinear pair U (L₀+L₁)
  let C := lpTopBilinear pair G (M₀+M₁)
  let D := lpTopBilinear pair V S₀
  change ⇑(A+C+D : Lp Y ⊤ μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (A+C) D,Lp.coeFn_add A C,
    lpTopBilinear_ae pair U (L₀+L₁),lpTopBilinear_ae pair G (M₀+M₁),lpTopBilinear_ae pair V S₀,
    Lp.coeFn_add L₀ L₁,Lp.coeFn_add M₀ M₁,boundedBochnerConstant_ae μ x₀,boundedBochnerConstant_ae μ y₀,
    boundedBochnerConstant_ae μ g₀,boundedBochnerConstant_ae μ s₀,F.coeFn_compLpL b,Q.coeFn_compLpL q,
    L.coeFn_compLpL ℓ,M.coeFn_compLpL σ] with t hs hsc hA hC hD hL hM hL₀ hM₀ hG hS hU hV hL₁ hM₁
  change A t = _ at hA
  change C t = _ at hC
  change D t = _ at hD
  change L₀ t = _ at hL₀
  change M₀ t = _ at hM₀
  change S₀ t = _ at hS
  change G t = _ at hG
  change U t = _ at hU
  change V t = _ at hV
  change L₁ t = _ at hL₁
  change M₁ t = _ at hM₁
  rw [hs,Pi.add_apply,hsc,Pi.add_apply,hA,hC,hD,hU,hV,hL,Pi.add_apply,hL₀,hL₁,hG,hM,Pi.add_apply,hM₀,hM₁,hS]

/-- The bounded time form has the parameter regularity of its four
coefficient fields. -/
theorem contDiffAt_bochnerEnergyFormClass {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (pair : X →L[ℝ] X →L[ℝ] Y) (F : R →L[ℝ] X) (L M Q : S →L[ℝ] X) (x₀ y₀ g₀ s₀ : X)
    {b : P → Lp R ⊤ μ} {ℓ σ q : P → Lp S ⊤ μ} {d : P} {n : ℕ∞ω}
    (hb : ContDiffAt ℝ n b d) (hℓ : ContDiffAt ℝ n ℓ d) (hσ : ContDiffAt ℝ n σ d)
    (hq : ContDiffAt ℝ n q d) :
    ContDiffAt ℝ n (fun t => bochnerEnergyFormClass pair F L M Q x₀ y₀ g₀ s₀ (b t) (ℓ t) (σ t) (q t)) d := by
  let ℒ := L.compLpL ⊤ μ
  let ℳ := M.compLpL ⊤ μ
  let ℱ := F.compLpL ⊤ μ
  let Rlift := Q.compLpL ⊤ μ
  let x (t : P) := boundedBochnerConstant μ x₀+ℒ (ℓ t)
  let y (t : P) := boundedBochnerConstant μ y₀+ℳ (σ t)
  let g := boundedBochnerConstant μ g₀
  let s := boundedBochnerConstant μ s₀
  have hx : ContDiffAt ℝ n x d := contDiffAt_const.add (ℒ.contDiff.contDiffAt.comp d hℓ)
  have hy : ContDiffAt ℝ n y d := contDiffAt_const.add (ℳ.contDiff.contDiffAt.comp d hσ)
  have hF : ContDiffAt ℝ n (fun t => ℱ (b t)) d := ℱ.contDiff.contDiffAt.comp d hb
  have hQ : ContDiffAt ℝ n (fun t => Rlift (q t)) d := Rlift.contDiff.contDiffAt.comp d hq
  have hg : ContDiffAt ℝ n (fun _ : P => g) d := contDiffAt_const
  have hs : ContDiffAt ℝ n (fun _ : P => s) d := contDiffAt_const
  exact ((ContDiffAt.lpTopBilinear hF hx pair).add (ContDiffAt.lpTopBilinear hg hy pair)).add
    (ContDiffAt.lpTopBilinear hQ hs pair)

end DufetelleMath.Analysis
