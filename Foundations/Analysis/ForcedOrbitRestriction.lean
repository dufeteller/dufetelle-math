/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedOrbitEquation
import Foundations.Analysis.EvolutionDenseTestTransfer

/-! Transfer of a forced evolution by dense tests. Only the light
operator families need continuous evaluations on fixed vectors. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V U X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T : ℝ} (hT : 0 ≤ T)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Z" => (U →L[ℝ] ℝ)

theorem exists_forcedOrbitRestriction
    (Q : U →L[ℝ] V) (J : V →L[ℝ] Y) (K : U →L[ℝ] Z)
    (A : Θ → V →L[ℝ] Y) (B : Θ → U →L[ℝ] Z)
    (F : Θ → X →L[ℝ] Y) (D : Θ → X →L[ℝ] Z)
    (ha : ∀ u, Continuous (fun t => A t u)) (hf : ∀ x, Continuous (fun t => F t x))
    {C R : ℝ} (hc : ∀ t, ‖A t‖ ≤ C) (hr : ∀ t, ‖F t‖ ≤ R)
    (f : Lp Y 2 τ) (g : Lp Z 2 τ) (x : Lp X 2 τ)
    (G : zeroTraceTimeGraph (μ := τ) K 0)
    (hg : IsForcedOrbitSolution hT K B D g x G)
    (v : ℕ → V) (z : ℕ → U) (hv : DenseRange v)
    (hMass : ∀ n u, J (Q u) (v n) = K u (z n))
    (hForm : ∀ n t u, A t (Q u) (v n) = B t u (z n))
    (hRank : ∀ n t u, F t u (v n) = D t u (z n))
    (hSrc : ∀ n, ∀ᵐ t ∂τ, f t (v n) = g t (z n)) :
    ∃ H : zeroTraceTimeGraph (μ := τ) J 0,
      IsForcedOrbitSolution hT J A F f x H ∧ H.val.1 = Q.compLpL 2 τ G.val.1 := by
  let u := Q.compLpL 2 τ G.val.1
  let a := fun t => A (π₀ t)
  let b := fun t => F (π₀ t)
  have hA : ∀ v, AEStronglyMeasurable (fun t => a t v) τ :=
    fun v => ((ha v).comp continuous_projIcc).aestronglyMeasurable
  have hB : ∀ v, AEStronglyMeasurable (fun t => b t v) τ :=
    fun v => ((hf v).comp continuous_projIcc).aestronglyMeasurable
  have hC : ∀ᵐ t ∂τ, ‖a t‖ ≤ C := ae_of_all _ fun _ => hc _
  have hR : ∀ᵐ t ∂τ, ‖b t‖ ≤ R := ae_of_all _ fun _ => hr _
  let M := lpOrbitFamily a hA C hC u
  let N := lpOrbitFamily b hB R hR x
  let w := f + N - M
  have he : ∀ᵐ t ∂τ, w t = f t + F (π₀ t) (x t) - A (π₀ t) (u t) := by
    filter_upwards [Lp.coeFn_sub (f+N) M,Lp.coeFn_add f N,
      lpOrbitFamily_ae a hA C hC u,lpOrbitFamily_ae b hB R hR x] with t hw hn hm hb
    change w t = _ at hw
    change M t = _ at hm
    change N t = _ at hb
    rw [hw,Pi.sub_apply,hn,Pi.add_apply,hm,hb]
  have hu : u =ᵐ[τ] fun t => Q (G.val.1 t) := Q.coeFn_compLpL G.val.1
  have hM (n : ℕ) : ∀ᵐ t ∂τ, J (u t) (v n) = K (G.val.1 t) (z n) := by
    filter_upwards [hu] with t ht
    rw [ht]
    exact hMass n _
  have hW (n : ℕ) : ∀ᵐ t ∂τ, w t (v n) = G.val.2 t (z n) := by
    filter_upwards [he,hu,hg,hSrc n] with t hw hv' hg' hs
    have hh := congrArg (fun l : Z => l (z n)) hg'
    simp only [add_apply] at hh
    rw [hw,sub_apply,add_apply,hv',hs,hForm,hRank,hh,add_sub_cancel_right]
  have hG := mem_zeroTraceTimeGraph_of_transferred_tests J K 0 u w G v z hv hM hW
  refine ⟨⟨(u,w),hG⟩,?_,rfl⟩
  filter_upwards [he] with t ht
  change _ = w t + A (π₀ t) (u t)
  rw [ht,sub_add_cancel]

end DufetelleMath.Analysis
