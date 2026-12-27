/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.L2EnergyDifferenceChain
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV
noncomputable section

/-- Two L² pairings in the polarized increment formula. This is the
energy chain for a divergence flux and a source tested together. -/
theorem continuous_energy_chain_of_two_L2_pairs
    (E : ℝ → ℝ) (hE : Continuous E)
    (v w V W : ℝ × ℝ → ℝ)
    (hvm : Measurable v) (hwm : Measurable w) (hVm : Measurable V) (hWm : Measurable W)
    (hv : MemLp v 2 (volume.prod volume)) (hw : MemLp w 2 (volume.prod volume))
    (hV : MemLp V 2 (volume.prod volume)) (hW : MemLp W 2 (volume.prod volume))
    (a b η : ℝ) (hab : a ≤ b) (hη : 0 < η) :
    let P := fun s t => (∫ x,v (s,x)*w (t,x)) + ∫ x,V (s,x)*W (t,x)
    (∀ h : ℝ, 0 < h → h < η → ∀ᵐ t ∂volume.restrict (Ioc a b),
      E (t+h)-E t = (∫ s in t..t+h,P s (t+h)) + ∫ s in t..t+h,P s t) →
    E b-E a = 2*∫ t in a..b,P t t := by
  intro P hinc
  let L := fun z : ℝ × ℝ => ∫ t in Ioc a b,∫ x,v (t+z.1,x)*w (t+z.2,x)
  let R := fun z : ℝ × ℝ => ∫ t in Ioc a b,∫ x,V (t+z.1,x)*W (t+z.2,x)
  let H := fun z => L z+R z
  have hL : Continuous L := spaceTime_L2_shifted_pairing_continuous v w hv hw (Ioc a b)
  have hR : Continuous R := spaceTime_L2_shifted_pairing_continuous V W hV hW (Ioc a b)
  have hH : Continuous H := hL.add hR
  have hwindow (h r : ℝ) (hh : 0 ≤ h) :
      IntegrableOn (fun t => ∫ s in t..t+h,P s (t+r)) (Ioc a b) ∧
        (∫ t in a..b,∫ s in t..t+h,P s (t+r)) = ∫ θ in 0..h,H (θ,r) := by
    have h₁ := spaceTime_L2_window_data v w hvm hwm hv hw a b h r hab hh
    have h₂ := spaceTime_L2_window_data V W hVm hWm hV hW a b h r hab hh
    have he : (fun t => ∫ s in t..t+h,P s (t+r)) =ᵐ[volume.restrict (Ioc a b)]
        fun t => (∫ s in t..t+h,∫ x,v (s,x)*w (t+r,x)) +
          ∫ s in t..t+h,∫ x,V (s,x)*W (t+r,x) := by
      have hww := hw.integrable_sq.prod_right_ae
      have hWW := hW.integrable_sq.prod_right_ae
      have hi (f : ℝ × ℝ → ℝ) (hfm : Measurable f) (t : ℝ)
          (ht : Integrable (fun x => f (t,x)^2)) :
          MemLp (fun x => f (t,x)) 2 volume :=
        (memLp_two_iff_integrable_sq
          (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ht
      have hwt := (measurePreserving_add_right volume r).quasiMeasurePreserving.ae hww
      have hWt := (measurePreserving_add_right volume r).quasiMeasurePreserving.ae hWW
      filter_upwards [ae_restrict_of_ae hwt,ae_restrict_of_ae hWt] with t ht ht'
      have hI (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.prod volume))
          (g : ℝ → ℝ) (hg : MemLp g 2 volume) :
          IntervalIntegrable (fun s => ∫ x, f (s,x)*g x) volume t (t+h) := by
        have hle : t ≤ t+h := by linarith
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        exact ((hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).integrable_mul
          (hg.comp_snd (volume.restrict (Ioc t (t+h))))).integral_prod_left
      exact intervalIntegral.integral_add (hI v hv _ (hi w hwm _ ht)) (hI V hV _ (hi W hWm _ ht'))
    refine ⟨(h₁.1.add h₂.1).congr he.symm,?_⟩
    calc
      _ = ∫ t in a..b,(∫ s in t..t+h,∫ x,v (s,x)*w (t+r,x)) +
          ∫ s in t..t+h,∫ x,V (s,x)*W (t+r,x) := by
        apply intervalIntegral.integral_congr_ae_restrict
        rwa [uIoc_of_le hab]
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr h₁.1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr h₂.1),
          h₁.2,h₂.2]
        have hLi : IntervalIntegrable (fun θ => L (θ,r)) volume 0 h :=
          (hL.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        have hRi : IntervalIntegrable (fun θ => R (θ,r)) volume 0 h :=
          (hR.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        simpa only [L,R,H,intervalIntegral.integral_of_le hab] using
          (intervalIntegral.integral_add hLi hRi).symm
  have hevent : (fun h : ℝ => (∫ t in a..b,E (t+h)-E t)/h)=ᶠ[𝓝[>] 0]
      (fun h : ℝ => (∫ θ in 0..h,H (θ,h)+H (θ,0))/h) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds]
      with h hpos hsmall
    have hh : 0 < h := hpos
    have h₁ := hwindow h h hh.le
    have h₀ := hwindow h 0 hh.le
    have he : (∫ t in a..b,E (t+h)-E t) =
        (∫ t in a..b,∫ s in t..t+h,P s (t+h)) + ∫ t in a..b,∫ s in t..t+h,P s t := by
      simp only [intervalIntegral.integral_of_le hab]
      have hi₀ : IntegrableOn (fun t => ∫ s in t..t+h,P s t) (Ioc a b) := by
        simpa only [add_zero] using h₀.1
      rw [← integral_add h₁.1 hi₀]
      exact integral_congr_ae (hinc h hh hsmall)
    have h₀' : (∫ t in a..b,∫ s in t..t+h,P s t) = ∫ θ in 0..h,H (θ,0) := by
      simpa only [add_zero] using h₀.2
    have hHi (r : ℝ) : IntervalIntegrable (fun θ => H (θ,r)) volume 0 h :=
      (hH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [he,h₁.2,h₀',← intervalIntegral.integral_add (hHi h) (hHi 0)]
  have hlim := (tendsto_congr' hevent).mpr (continuous_symmetric_average_tendsto H hH)
  have heq := tendsto_nhds_unique (continuous_integrated_time_quotient_tendsto E hE a b) hlim
  have h₁ := intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mpr
    ((hv.integrable_mul hw).integral_prod_left.integrableOn (s := Ioc a b))
  have h₂ := intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mpr
    ((hV.integrable_mul hW).integral_prod_left.integrableOn (s := Ioc a b))
  have h₁' : IntervalIntegrable (fun t => ∫ x, v (t,x)*w (t,x)) volume a b := h₁
  have h₂' : IntervalIntegrable (fun t => ∫ x, V (t,x)*W (t,x)) volume a b := h₂
  dsimp only [P]
  rw [intervalIntegral.integral_add h₁' h₂']
  simpa only [H,L,R,add_zero,intervalIntegral.integral_of_le hab] using heq

end
end LSV
