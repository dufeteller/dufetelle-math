/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticVerticalFamily

/-! Reconstruction of bounded diagonal products from pairs of Bochner observations. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {Ω ι X Y : Type} [MeasurableSpace Ω] {τ : Measure ℝ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "A" => (ℝ → Ω → ℝ)
local notation "Structure[" E "]" => (Σ G : NormedAddCommGroup E, @NormedSpace ℝ E _ G.toSeminormedAddCommGroup)

section
variable {μ : Measure Ω}
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => (Lp (H × H) 2 τ : Type)

private theorem diagonalAdd_iff (u v w : W) :
    u = v + w ↔ ∀ᵐ t ∂τ, (∀ᵐ z ∂μ, (u t).1 z = (v t).1 z + (w t).1 z) ∧
      (∀ᵐ z ∂μ, (u t).2 z = (v t).2 z + (w t).2 z) := by
  have h : ∀ᵐ t ∂τ, (((v+w) t).1 =ᵐ[μ] (⇑(v t).1 + ⇑(w t).1)) ∧
      (((v+w) t).2 =ᵐ[μ] (⇑(v t).2 + ⇑(w t).2)) := by
    filter_upwards [Lp.coeFn_add v w] with t ht
    rw [ht,Pi.add_apply,Prod.fst_add,Prod.snd_add]
    exact ⟨Lp.coeFn_add _ _,Lp.coeFn_add _ _⟩
  constructor
  · rintro rfl
    exact h
  · intro hu
    apply Lp.ext
    filter_upwards [hu,h] with t ht h'
    exact Prod.ext (Lp.ext ((ht.1.and h'.1).mono fun _ hz => hz.1.trans hz.2.symm))
      (Lp.ext ((ht.2.and h'.2).mono fun _ hz => hz.1.trans hz.2.symm))

private theorem diagonalSmul_iff (u v : W) (c : ℝ) :
    u = c • v ↔ ∀ᵐ t ∂τ, (∀ᵐ z ∂μ, (u t).1 z = c * (v t).1 z) ∧
      (∀ᵐ z ∂μ, (u t).2 z = c * (v t).2 z) := by
  have h : ∀ᵐ t ∂τ, (((c • v) t).1 =ᵐ[μ] c • ⇑(v t).1) ∧
      (((c • v) t).2 =ᵐ[μ] c • ⇑(v t).2) := by
    filter_upwards [Lp.coeFn_smul c v] with t ht
    rw [ht,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd]
    exact ⟨Lp.coeFn_smul _ _,Lp.coeFn_smul _ _⟩
  constructor
  · rintro rfl
    exact h
  · intro hu
    apply Lp.ext
    filter_upwards [hu,h] with t ht h'
    exact Prod.ext (Lp.ext ((ht.1.and h'.1).mono fun _ hz => hz.1.trans hz.2.symm))
      (Lp.ext ((ht.2.and h'.2).mono fun _ hz => hz.1.trans hz.2.symm))

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem diagonalLinearity (p : Y → W) (hp : IsLinearMap ℝ p)
    (a b : X → A) (ha : ∀ t z, IsLinearMap ℝ fun x => a x t z)
    (hb : ∀ t z, IsLinearMap ℝ fun x => b x t z)
    (f : X → Y → W)
    (h : ∀ x u, ∀ᵐ t ∂τ, (∀ᵐ z ∂μ, (f x u t).1 z = a x t z * (p u t).1 z) ∧
      (∀ᵐ z ∂μ, (f x u t).2 z = b x t z * (p u t).2 z)) :
    (∀ u, IsLinearMap ℝ fun x => f x u) ∧ (∀ x, IsLinearMap ℝ (f x)) := by
  constructor
  · intro u
    constructor
    · intro x x'
      apply (diagonalAdd_iff _ _ _).mpr
      filter_upwards [h (x+x') u,h x u,h x' u] with t ht h₁ h₂
      constructor
      · filter_upwards [ht.1,h₁.1,h₂.1] with z hz hz₁ hz₂
        rw [hz,hz₁,hz₂,(ha t z).map_add,add_mul]
      · filter_upwards [ht.2,h₁.2,h₂.2] with z hz hz₁ hz₂
        rw [hz,hz₁,hz₂,(hb t z).map_add,add_mul]
    · intro c x
      apply (diagonalSmul_iff _ _ _).mpr
      filter_upwards [h (c • x) u,h x u] with t ht h₁
      constructor
      · filter_upwards [ht.1,h₁.1] with z hz hz₁
        rw [hz,hz₁,(ha t z).map_smul,smul_eq_mul,mul_assoc]
      · filter_upwards [ht.2,h₁.2] with z hz hz₁
        rw [hz,hz₁,(hb t z).map_smul,smul_eq_mul,mul_assoc]
  · intro x
    constructor
    · intro u v
      apply (diagonalAdd_iff _ _ _).mpr
      have he := (diagonalAdd_iff _ _ _).mp (hp.map_add u v)
      filter_upwards [h x (u+v),h x u,h x v,he] with t ht h₁ h₂ hs
      constructor
      · filter_upwards [ht.1,h₁.1,h₂.1,hs.1] with z hz hz₁ hz₂ heq
        rw [hz,hz₁,hz₂,heq,mul_add]
      · filter_upwards [ht.2,h₁.2,h₂.2,hs.2] with z hz hz₁ hz₂ heq
        rw [hz,hz₁,hz₂,heq,mul_add]
    · intro c u
      apply (diagonalSmul_iff _ _ _).mpr
      have he := (diagonalSmul_iff _ _ _).mp (hp.map_smul c u)
      filter_upwards [h x (c • u),h x u,he] with t ht h₁ hs
      constructor
      · filter_upwards [ht.1,h₁.1,hs.1] with z hz hz₁ heq
        rw [hz,hz₁,heq,mul_left_comm]
      · filter_upwards [ht.2,h₁.2,hs.2] with z hz hz₁ heq
        rw [hz,hz₁,heq,mul_left_comm]

end

variable {μ : ι → Measure Ω}
local notation "H[" i "]" => (Lp ℝ 2 (μ i) : Type)
local notation "W[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)

/-- The two prescribed scalar multipliers act separately on the two physical
components, at almost every date and spatial point of each observation. -/
def HasDiagonalPairRead (p : ∀ i, Y → W[i]) (a b : X → A) (x : X) (u v : Y) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, (∀ᵐ z ∂μ i, (p i v t).1 z = a x t z * (p i u t).1 z) ∧
    (∀ᵐ z ∂μ i, (p i v t).2 z = b x t z * (p i u t).2 z)

/-- A bounded bilinear map realizing the prescribed output property. -/
def HasDiagonalPairFamily (δ : Structure[Y]) (Q : X → Y → Y → Prop) (C : ℝ) : Prop :=
  letI := δ.1
  letI := δ.2
  ∃ F : X →L[ℝ] Y →L[ℝ] Y, ‖F‖ ≤ C ∧ ∀ x u, Q x u (F x u)

/-- Once the observations separate points, the diagonal laws determine a
single bilinear operator with the original bound and all output properties. -/
theorem hasDiagonalPairFamily_of_reads
    (δ : Structure[Y]) (p : ∀ i, Y → W[i]) (hp : ∀ i, IsVerticalReadLinear δ (p i))
    (he : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (a b : X → A) (ha : ∀ t z, IsLinearMap ℝ fun x => a x t z)
    (hb : ∀ t z, IsLinearMap ℝ fun x => b x t z)
    {C : ℝ} (hC : 0 ≤ C) (Q : X → Y → Y → Prop)
    (h : letI := δ.1; ∀ x u, ∃ v, ‖v‖ ≤ C*‖x‖*‖u‖ ∧
      Q x u v ∧ HasDiagonalPairRead p a b x u v) :
    HasDiagonalPairFamily δ Q C := by
  let _ := δ.1
  let _ := δ.2
  have hl (i : ι) : IsLinearMap ℝ (p i) := hp i
  choose f hf hq hval using h
  have hlin (i : ι) := diagonalLinearity (p i) (hl i) a b ha hb
    (fun x u => p i (f x u)) (fun x u => hval x u i)
  obtain ⟨F,hF,hobs⟩ := exists_continuousBilinearMap_of_observations p hl he
    (fun i x u => p i (f x u)) (fun i => (hlin i).1) (fun i => (hlin i).2) hC
    (fun x u => ⟨f x u,hf x u,fun _ => rfl⟩)
  refine ⟨F,hF,fun x u => ?_⟩
  rw [he (F x u) (f x u) (hobs x u)]
  exact hq x u

end DufetelleMath.Analysis
