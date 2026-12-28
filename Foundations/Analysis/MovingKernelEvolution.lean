/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.CompactDamping

/-! A moving observation remains zero under evolution with a compensating
time potential and a nonnegative penalty on the observed quantity. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {T : ℝ}
  (hT : 0 ≤ T) (S : V →L[ℝ] H) (i : W →L[ℝ] V) (P : V →L[ℝ] W)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
local notation "π₀" => projIcc 0 T hT

theorem zeroTrace_movingKernel (D : Θ → V →L[ℝ] V) (b : Θ → ℝ)
    (A : Θ → V →L[ℝ] V →L[ℝ] ℝ) (C : V →L[ℝ] V →L[ℝ] ℝ)
    (hinj : Function.Injective (S.comp i))
    (hd : Continuous D) (hb : Continuous b) (hpos : ∀ t, 0 ≤ b t)
    {K : ℝ} (hk : ∀ s t : Θ, ‖D s-D t‖ ≤ K*‖(s:ℝ)-(t:ℝ)‖)
    (hpair : ∀ t u v, ⟪S u,S (D t (i v))⟫_ℝ = ⟪S (i (P (D t u))),S (i v)⟫_ℝ)
    (hder : ∀ u v : V, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪S u,S (D (π₀ s) v)⟫_ℝ) (C u (D (π₀ t) v)) t)
    (hform : ∀ t u v, A t u (D t (i v)) =
      C u (D t (i v)) + b t * ⟪P (D t u),v⟫_ℝ)
    (g : G) (hg : ∀ᵐ t ∂τ, ∀ v, (g.val.2 t + A (π₀ t) (g.val.1 t)) (D (π₀ t) (i v)) = 0) :
    ∀ᵐ t ∂τ, P (D (π₀ t) (g.val.1 t)) = 0 := by
  rcases hT.eq_or_lt with h | ht
  · have hm : τ = 0 := by rw [← h,Ioc_self,Measure.restrict_empty]
    have he : ∀ᵐ _ ∂τ, False := by simp [hm]
    exact he.mono fun _ h => h.elim
  let p (v : W) (t : ℝ) := D (π₀ t) (i v)
  let y (t : ℝ) := P (D (π₀ t) (g.val.1 t))
  refine zeroTrace_damped_observation S (S.comp i) ht hinj g p y (fun t => b (π₀ t))
    (ae_of_all _ fun t => hpos _) (integrable_compactDamping hT P D b hd hb g.val.1)
    (ae_of_all _ fun t v => hpair _ _ _) ?_ ?_ ?_
  · intro v
    exact ((hd.comp continuous_projIcc).clm_apply continuous_const).continuousOn
  · exact fun v => compactTest_lipschitz hT S D hk (i v)
  intro v
  have he : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [he,hg] with t hi hu
  have e : ⟪(-b (π₀ t)) • y t,v⟫_ℝ - g.val.2 t (p v t) =
      C (g.val.1 t) (p v t) := by
    have hh := hu v
    rw [add_apply,hform] at hh
    change g.val.2 t (p v t) + (C (g.val.1 t) (p v t) + b (π₀ t) * ⟪y t,v⟫_ℝ) = 0 at hh
    rw [real_inner_smul_left,neg_mul]
    linarith only [hh]
  rw [e]
  exact hder _ _ t hi

end DufetelleMath.Analysis
