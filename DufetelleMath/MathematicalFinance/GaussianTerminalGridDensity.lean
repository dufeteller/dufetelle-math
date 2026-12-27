/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianTransportTransitionDensity
import Mathlib.MeasureTheory.Constructions.Pi

/-! Densities of finite fixing paths under monotone Gaussian transitions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

private def fixingSplit (n : ℕ) : (Fin (n+1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).trans MeasurableEquiv.prodComm

private theorem fixingSplit_apply {n : ℕ} (x : Fin (n+1) → ℝ) :
    fixingSplit n x = (fun i => x i.castSucc,x (Fin.last n)) := by
  simp [fixingSplit,MeasurableEquiv.prodComm]
  rfl

private theorem fixingSplit_snoc {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    fixingSplit n (Fin.snoc x y) = (x,y) := by simp [fixingSplit_apply]

private theorem fixingSplit_preserves {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (fixingSplit n) (Measure.pi (fun _ => μ))
      ((Measure.pi (fun _ => μ)).prod μ) :=
  Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last n))

private theorem map_equiv_withDensity {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) {g : A → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).map e = (μ.map e).withDensity (g ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator hs,lintegral_map ((hg.comp e.symm.measurable).indicator hs) e.measurable,
    ← lintegral_indicator (e.measurable hs)]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s
  · rw [indicator_of_mem (show x ∈ e ⁻¹' s from hx),
      indicator_of_mem hx,Function.comp_apply,e.symm_apply_apply]
  · rw [indicator_of_notMem (show x ∉ e ⁻¹' s from hx),indicator_of_notMem hx]

/-- Forward path of the height-dependent monotone cell transports, appending
one terminal fixing at each step. -/
noncomputable def gaussianTerminalFixings
    (F : (n : ℕ) → (Fin n → ℝ) → ℝ ≃o ℝ) : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ)
  | 0,x => x
  | n+1,x =>
    let seen := gaussianTerminalFixings F n (fun i => x i.castSucc)
    Fin.snoc seen (F n seen (x (Fin.last n)))

/-- Product of transition densities evaluated along the fixing history. -/
noncomputable def gaussianTerminalFixingsDensity
    (p : (n : ℕ) → ((Fin n → ℝ) × ℝ) → ℝ≥0∞) : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞
  | 0,_ => 1
  | n+1,x =>
    let seen := fun i : Fin n => x i.castSucc
    gaussianTerminalFixingsDensity p n seen * p n (seen,x (Fin.last n))

/-- Each factor in the full density uses only the already observed prefix
and the coordinate of its own fixing. -/
theorem gaussianTerminalFixingsDensity_eq_prod
    (p : (k : ℕ) → ((Fin k → ℝ) × ℝ) → ℝ≥0∞) (n : ℕ) (x : Fin n → ℝ) :
    gaussianTerminalFixingsDensity p n x =
      ∏ i : Fin n,p i.val (fun j => x ⟨j.val,j.isLt.trans i.isLt⟩,x i) := by
  induction n with
  | zero => simp [gaussianTerminalFixingsDensity]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc,gaussianTerminalFixingsDensity,ih]
    rfl

/-- Monotone Gaussian terminal transitions on a finite grid produce the
product of their successive conditional densities. -/
theorem map_gaussian_terminal_fixings
    (F : (n : ℕ) → (Fin n → ℝ) → ℝ ≃o ℝ)
    (J : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (hF : ∀ n x z, HasDerivAt (F n x) (J n x z) z) (hJ : ∀ n x z, 0 < J n x z)
    (hm : ∀ n, Measurable (fun z : (Fin n → ℝ) × ℝ => F n z.1 z.2))
    (p : (n : ℕ) → ((Fin n → ℝ) × ℝ) → ℝ≥0∞)
    (hp : ∀ n x y, p n (x,y) = ENNReal.ofReal
      (gaussianTransportDensity ((F n x).symm y) (J n x ((F n x).symm y))))
    (hpm : ∀ n, Measurable (p n)) (n : ℕ) :
    let γ : Measure ℝ := gaussianReal 0 1
    (Measure.pi (fun _ => γ)).map (gaussianTerminalFixings F n) =
      (volume : Measure (Fin n → ℝ)).withDensity (gaussianTerminalFixingsDensity p n) := by
  intro γ
  have hD (k : ℕ) : Measurable (gaussianTerminalFixingsDensity p k) := by
    induction k with
    | zero => exact measurable_const
    | succ k hk =>
      have hπ := (fixingSplit k).measurable
      have hM := ((hk.comp measurable_fst).mul (hpm k)).comp hπ
      convert hM using 1
      funext x
      simp only [Function.comp_apply,Pi.mul_apply,fixingSplit_apply,gaussianTerminalFixingsDensity]
  have hG (k : ℕ) : Measurable (gaussianTerminalFixings F k) := by
    induction k with
    | zero => exact measurable_id
    | succ k hk =>
      have hMap := hk.prodMap (measurable_id : Measurable (id : ℝ → ℝ))
      have hPair := measurable_fst.prodMk (hm k)
      have h := (fixingSplit k).symm.measurable.comp
        (hPair.comp (hMap.comp (fixingSplit k).measurable))
      convert h using 1
      funext x
      apply (fixingSplit k).injective
      simp only [Function.comp_apply]
      rw [MeasurableEquiv.apply_symm_apply,gaussianTerminalFixings,fixingSplit_snoc]
      simp only [Prod.map_apply,fixingSplit_apply,id_eq]
  induction n with
  | zero =>
    rw [show gaussianTerminalFixings F 0 = id from rfl,Measure.map_id]
    rw [show gaussianTerminalFixingsDensity p 0 = 1 from rfl,withDensity_one]
    rw [Measure.pi_of_empty,Measure.volume_pi_eq_dirac]
  | succ n ih =>
    let split := fixingSplit n
    let step := fun z : (Fin n → ℝ) × ℝ => (z.1,F n z.1 z.2)
    let prev := Prod.map (gaussianTerminalFixings F n) (id : ℝ → ℝ)
    have hmStep : Measurable step := measurable_fst.prodMk (hm n)
    have hmPrev : Measurable prev := (hG n).prodMap measurable_id
    have hSplitγ := (fixingSplit_preserves (n := n) γ).map_eq
    have hSplitν :
        Measure.map split.symm ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) =
          (volume : Measure (Fin (n+1) → ℝ)) :=
      (fixingSplit_preserves (n := n) (volume : Measure ℝ)).symm.map_eq
    have heq : gaussianTerminalFixings F (n+1) = ((split.symm ∘ step) ∘ prev) ∘ split := by
      funext x
      apply split.injective
      change fixingSplit n _ = fixingSplit n (split.symm _)
      rw [MeasurableEquiv.apply_symm_apply,gaussianTerminalFixings,fixingSplit_snoc]
      simp only [step,prev,Prod.map_apply,fixingSplit_apply,split,id_eq]
    rw [heq,← Measure.map_map ((split.symm.measurable.comp hmStep).comp hmPrev) split.measurable]
    rw [hSplitγ,← Measure.map_map (split.symm.measurable.comp hmStep) hmPrev,
      ← Measure.map_map split.symm.measurable hmStep]
    rw [← Measure.map_prod_map _ _ (hG n) measurable_id,Measure.map_id,ih]
    rw [map_gaussian_terminal_transport_step_withDensity _ _ (hD n) (F n) (J n)
      (hF n) (hJ n) (hm n) (p n) (hp n) (hpm n)]
    have hMix : Measurable (fun z : (Fin n → ℝ) × ℝ =>
        gaussianTerminalFixingsDensity p n z.1 * p n z) := ((hD n).comp measurable_fst).mul (hpm n)
    rw [map_equiv_withDensity split.symm _ hMix,hSplitν]
    congr 1
    funext x
    simp only [Function.comp_apply,MeasurableEquiv.symm_symm,split,fixingSplit_apply,
      gaussianTerminalFixingsDensity]

end DufetelleMath.MathematicalFinance
