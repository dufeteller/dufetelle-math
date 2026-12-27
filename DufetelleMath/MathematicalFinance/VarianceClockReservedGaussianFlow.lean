/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianBound
import Foundations.Analysis.DampedVolterraIntegratedSource
import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import DufetelleMath.MathematicalFinance.DissipativeLampertiFlowDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A monotone reserved Gaussian direction of the dissipative flow. -/

open Filter MeasureTheory
open Set
open scoped Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

/-- A reserved Gaussian direction of the dissipative Lamperti flow
gives a terminal change of coordinates with the polynomial Jacobian lower bound. -/
theorem exists_varianceClock_reservedGaussian_terminal_flow
    {T : ℝ} (hT : 0 ≤ T) (u q w input : C(Icc (0 : ℝ) T,ℝ))
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a')
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hSign : ∀ z, 0 ≤ a' z ∧ a' z ≤ S)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B)
    (hu : ∀ s, lo ≤ u s ∧ u s ≤ hi) (hq : ∀ s, 0 ≤ q s) (hw : ∀ s, 0 ≤ w s)
    (hDamp : ∀ s, w s*S ≤ C*q s)
    (hA : 0 < ∫ s in (0 : ℝ)..T,q (projIcc 0 T hT s)) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    let cl := projIcc 0 T hT
    let tT : Icc (0 : ℝ) T := ⟨T,hT,le_rfl⟩
    let A := ∫ s in (0 : ℝ)..T,q (cl s)
    let drive := fun t : Icc (0 : ℝ) T => (∫ s in (0 : ℝ)..t.val,u (cl s)*q (cl s))/Real.sqrt A
    ∃ (Z : ℝ → P) (F : ℝ ≃o ℝ) (J : ℝ → ℝ),
      (∀ g t, Z g t = input t+g*drive t-∫ s in (0 : ℝ)..t.val,w (cl s)*a (Z g (cl s))) ∧
      (∀ g, F g = Z g tT ∧ HasDerivAt F (J g) g ∧ lo*Real.sqrt A/(1+C*A) ≤ J g ∧ J g ≤ hi*Real.sqrt A) ∧
      ∀ r, HasDerivAt F.symm ((J (F.symm r))⁻¹) r := by
  intro P cl tT A drive
  let b := fun s : ℝ => (u (cl s)*q (cl s))/Real.sqrt A
  let Jb := fun r : ℝ => ∫ s in (0 : ℝ)..r,b s
  have hb : Continuous b := ((u.continuous.comp continuous_projIcc).mul
    (q.continuous.comp continuous_projIcc)).div_const _
  have hJb (r : ℝ) : HasDerivAt Jb (b r) r :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have hJbc : Continuous Jb := continuous_iff_continuousAt.mpr (fun r => (hJb r).continuousAt)
  let driveP : P := ⟨fun r => Jb r.val,hJbc.comp continuous_subtype_val⟩
  have hDrive (r : Icc (0 : ℝ) T) : driveP r = drive r := by
    change (∫ s in (0 : ℝ)..r.val,(u (cl s)*q (cl s))/Real.sqrt A) = _
    rw [intervalIntegral.integral_div]
  let p := fun g : ℝ => (input+g • driveP,w)
  have hp (g : ℝ) : p g ∈ {x : P × P | ∀ t, 0 ≤ x.2 t} := hw
  obtain ⟨flow,hFlow,_,hVar⟩ := exists_dissipativeLamperti_frechetVariation hT hDa hCa'
    (fun x => (hSign x).1) hL hK hB hLip hLip' hBound
  let Z := flow ∘ p
  have hZ (g : ℝ) (r : Icc (0 : ℝ) T) : Z g r = input r+g*drive r-
      ∫ s in (0 : ℝ)..r.val,w (cl s)*a (Z g (cl s)) := by
    change flow (p g) r = _
    rw [hFlow (p g) (hp g) r]
    change input r+g*driveP r-(∫ s in (0 : ℝ)..r.val,w (cl s)*a (Z g (cl s))) = _
    rw [hDrive]
  let Φ := fun g : ℝ => Z g tT
  have hResponse (g : ℝ) : ∃ j : ℝ, HasDerivAt Φ j g ∧
      lo*Real.sqrt A/(1+C*A) ≤ j ∧ j ≤ hi*Real.sqrt A := by
    obtain ⟨D,hD,hR,_,_⟩ := hVar (p g) (hp g)
    have hP' : HasDerivAt p (driveP,(0 : P)) g := by
      have h₁ := (hasDerivAt_const (x := g) input).add (((hasDerivAt_id g).smul_const driveP))
      have h₂ := h₁.prodMk (hasDerivAt_const (x := g) w)
      simpa only [p,id_eq,one_smul,zero_add,Pi.add_apply] using h₂
    have hPmem : ∀ᶠ s in 𝓝 g, p s ∈ {x : P × P | ∀ t, 0 ≤ x.2 t} :=
      Filter.Eventually.of_forall hp
    have hZD := hD.comp_hasDerivAt g hP' hPmem
    have hTerminal := (ContinuousMap.evalCLM ℝ tT).hasFDerivAt.comp_hasDerivAt g hZD
    let R := D (driveP,0)
    let d := fun s => w (cl s)*a' (Z g (cl s))
    let v := fun s : ℝ => ∫ r in s..T,d r
    have hd : Continuous d := (w.continuous.comp continuous_projIcc).mul
      (hCa'.comp (((Z g).continuous).comp continuous_projIcc))
    have hP₀ (s : ℝ) : HasDerivAt (fun t => ∫ r in (0 : ℝ)..t,d r) (d s) s :=
      intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
        hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
    have hAux : Continuous (fun s => ∫ r in (0 : ℝ)..s,d r) :=
      continuous_iff_continuousAt.mpr (fun s => (hP₀ s).continuousAt)
    have he (s : ℝ) : v s = (∫ r in (0 : ℝ)..T,d r)-(∫ r in (0 : ℝ)..s,d r) := by
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hd.intervalIntegrable 0 s) (hd.intervalIntegrable s T)
      linarith only [h]
    have hv : Continuous v := by
      rw [show v = _ from funext he]
      exact continuous_const.sub hAux
    have hReq (s : ℝ) (hs : s ∈ Icc 0 T) :
        R (cl s) = (∫ r in (0 : ℝ)..s,b r)-(∫ r in (0 : ℝ)..s,d r*R (cl r)) := by
      have hcl : (cl s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hT hs)
      have hh := hR (driveP,0) (cl s)
      change R (cl s) = Jb (cl s).val-∫ r in (0 : ℝ)..(cl s : ℝ),
        d r*R (cl r)+(0 : P) (cl r)*a (Z g (cl r)) at hh
      rw [hcl] at hh
      have hz (r : ℝ) : (0 : P) (cl r) = 0 := rfl
      simpa only [Jb,hz,zero_mul,add_zero] using hh
    have hTerm := Analysis.dampedVolterra_response_eq_integrated_source hd hb
      (R.continuous.comp continuous_projIcc) hT hReq
    have hclT : cl T = tT := projIcc_val hT tT
    change R (cl T) = _ at hTerm
    rw [hclT] at hTerm
    have hDamp' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : 0 ≤ v s ∧
        v s ≤ C*(∫ r in s..T,q (cl r)) := by
      refine ⟨intervalIntegral.integral_nonneg_of_forall hs.2 (fun r =>
        mul_nonneg (hw (cl r)) (hSign _).1),?_⟩
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hs.2 (hd.intervalIntegrable s T)
        ((continuous_const.mul (q.continuous.comp continuous_projIcc)).intervalIntegrable s T) (fun r _ =>
          (mul_le_mul_of_nonneg_left (hSign _).2 (hw (cl r))).trans (hDamp (cl r)))
    have hBds := varianceClock_reservedGaussian_physical_time_bounds (q.continuous.comp continuous_projIcc)
      (u.continuous.comp continuous_projIcc) hv hT hC hlo hhi (fun s _ => hq (cl s))
      (fun s _ => hu (cl s)) hDamp' hA
    have hRForm : R tT = (∫ s in (0 : ℝ)..T,Real.exp (-v s)*u (cl s)*q (cl s))/Real.sqrt A := by
      rw [← intervalIntegral.integral_div,hTerm]
      apply intervalIntegral.integral_congr
      intro s _
      change Real.exp (-v s)*(u (cl s)*q (cl s)/Real.sqrt A) = _
      ring
    exact ⟨R tT,hTerminal,hRForm ▸ hBds⟩
  choose J hJ hJL hJH using hResponse
  have hFloor : 0 < lo*Real.sqrt A/(1+C*A) :=
    div_pos (mul_pos hlo (Real.sqrt_pos.2 hA)) (by have : 0 ≤ C*A := mul_nonneg hC hA.le; linarith)
  obtain ⟨F,hF,hInv⟩ := exists_gaussianTerminal_orderIso hJ hFloor hJL
  refine ⟨Z,F,J,hZ,fun g => ⟨congrFun hF g,?_ ,hJL g,hJH g⟩,hInv⟩
  rw [hF]
  exact hJ g

end DufetelleMath.MathematicalFinance
