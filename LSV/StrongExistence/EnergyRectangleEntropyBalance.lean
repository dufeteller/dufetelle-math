/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyJointL2
import LSV.StrongExistence.EnergyEntropyCurrentLimit
import LSV.StrongExistence.Proposition157Bridge

/-! The logarithmic test on the full periodic energy equation, obtained
by strong L² convergence of the same Fourier projections. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

noncomputable section

namespace LSV.CommonMarginal

set_option maxHeartbeats 600000 in
/-- The regularized entropy identity on the closed interval. The
integrated currents have the factor one half used by the divergence
tests. The spatial density and every flux in the limit are the original
fields from those tests. -/
theorem rectangle_entropy_balance_divergence {T Lx Ly ε : ℝ} (hT : 0 < T)
    (hx : 0 < Lx) (hy : 0 < Ly) (hε : 0 < ε)
    (u U X Y J K : ℝ → RectangleState Lx Ly) (u₀ : RectangleState Lx Ly)
    (hU : ContinuousOn U (Icc 0 T)) (he : U=ᵐ[activeTimeMeasure T] u)
    (hu : MemLp u 2 (activeTimeMeasure T)) (hX : MemLp X 2 (activeTimeMeasure T))
    (hY : MemLp Y 2 (activeTimeMeasure T)) (hJ : MemLp J 2 (activeTimeMeasure T))
    (hK : MemLp K 2 (activeTimeMeasure T))
    (hgrad : ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (u t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (u t))
    (heq : HasTraceDivergence T u J K u₀)
    (p gx gy j k : ℝ × (ℝ × ℝ) → ℝ)
    (ip : MemLp p 2 (activeRectMeasure T Lx Ly)) (ix : MemLp gx 2 (activeRectMeasure T Lx Ly))
    (iy : MemLp gy 2 (activeRectMeasure T Lx Ly)) (ij : MemLp j 2 (activeRectMeasure T Lx Ly))
    (ik : MemLp k 2 (activeRectMeasure T Lx Ly))
    (rp : RepresentsRectangle (T := T) u p) (rx : RepresentsRectangle (T := T) X gx)
    (ry : RepresentsRectangle (T := T) Y gy) (rj : RepresentsRectangle (T := T) J j)
    (rk : RepresentsRectangle (T := T) K k)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let A := Complex.reCLM.compLpL 2 ν
    (∫ z, energyEntropyBeta ε (A (U t) z) ∂ν)-(∫ z, energyEntropyBeta ε (A (U 0) z) ∂ν) =
      -(∫ w, energyEntropyCurvature ε (p w)*(gx w*j w+gy w*k w)/2
        ∂(activeTimeMeasure t).prod ν) := by
  intro ν A
  classical
  let e : (Fin 2 → ℤ) → ℕ := Encodable.encode
  have he' : Function.Injective e := Encodable.encode_injective
  let s := fun n => (Finset.range n).preimage e he'.injOn
  have hs : Tendsto s atTop atTop :=
    (tendsto_finset_preimage_atTop_atTop he').comp tendsto_finset_range
  let b := rectangleFourierBasis hx hy
  let μ := (activeTimeMeasure t).prod ν
  let P := fun (W : ℝ → RectangleState Lx Ly) n (w : ℝ × (ℝ × ℝ)) =>
    realRectangleProjection hx hy (s n) (W w.1) w.2
  haveI (L : ℝ) : IsFiniteMeasure (cellMeasure L) := ⟨by simp [cellMeasure,Measure.smul_apply]; finiteness⟩
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hτ : activeTimeMeasure t ≤ activeTimeMeasure T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  let c := ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹
  have hν : ν = c • rectangleMeasure Lx Ly := normalized_rectangle_measure Lx Ly
  have hc : c ≠ (∞ : ℝ≥0∞) := by dsimp [c]; finiteness
  have hμ : μ = c • activeRectMeasure t Lx Ly := by
    rw [show μ = (activeTimeMeasure t).prod ν from rfl,hν,Measure.prod_smul_right]
    rfl
  have conv (W : ℝ → RectangleState Lx Ly) (f : ℝ × (ℝ × ℝ) → ℝ)
      (iW : MemLp W 2 (activeTimeMeasure T)) (ih : MemLp f 2 (activeRectMeasure T Lx Ly))
      (rW : RepresentsRectangle (T := T) W f) :
      ∃ iₙ : ∀ n, MemLp (P W n) 2 μ, ∃ iF : MemLp f 2 μ,
        Tendsto (fun n => (iₙ n).toLp (P W n)) atTop (𝓝 (iF.toLp f)) := by
    have hm : MemLp f 2 μ := by
      rw [hμ]
      exact (ih.mono_measure (Measure.prod_mono hτ le_rfl)).smul_measure hc
    have eW : ∀ᵐ r ∂activeTimeMeasure T, ∀ᵐ z ∂ν, W r z=(f (r,z):ℂ) := by
      filter_upwards [rW] with r hr
      rw [hν]
      exact Measure.ae_smul_measure hr _
    exact tendsto_realRectangleProjection_joint hx hy s hs W (iW.mono_measure hτ) f
      hm.aestronglyMeasurable (ae_mono hτ eW)
  have rU : RepresentsRectangle (T := T) U p := by
    filter_upwards [he,rp] with t ht hr
    rw [ht]
    exact hr
  obtain ⟨pN,pF,hp⟩ := conv U p (hu.ae_eq he.symm) ip rU
  obtain ⟨xN,xF,hx'⟩ := conv X gx hX ix rx
  obtain ⟨yN,yF,hy'⟩ := conv Y gy hY iy ry
  obtain ⟨jN,jF,hj⟩ := conv J j hJ ij rj
  obtain ⟨kN,kF,hk⟩ := conv K k hK ik rk
  let B := fun p x y j k : ℝ × (ℝ × ℝ) → ℝ =>
    fun w => energyEntropyCurvature ε (p w)*(x w*j w+y w*k w)/2
  have b₁ (p x y j k : ℝ × (ℝ × ℝ) → ℝ) (mp : AEStronglyMeasurable p μ)
      (ix : MemLp x 2 μ) (iy : MemLp y 2 μ) (ij : MemLp j 2 μ) (ik : MemLp k 2 μ) :
      Integrable (B p x y j k) μ ∧
      (∫ w, B p x y j k w ∂μ) =
        ((∫ w, energyEntropyCurvature ε (p w)*x w*j w ∂μ)+
          (∫ w, energyEntropyCurvature ε (p w)*y w*k w ∂μ))/2 := by
    have i₁ := integrable_energyEntropy_current_pairing hε p x j mp ix ij
    have i₂ := integrable_energyEntropy_current_pairing hε p y k mp iy ik
    have eB : B p x y j k = fun w =>
        (energyEntropyCurvature ε (p w)*x w*j w+energyEntropyCurvature ε (p w)*y w*k w)/2 :=
      funext (fun w => by dsimp [B]; ring)
    rw [eB]
    exact ⟨(i₁.add i₂).div_const 2,by rw [integral_div,integral_add i₁ i₂]⟩
  have BN (n : ℕ) := b₁ (P U n) (P X n) (P Y n) (P J n) (P K n)
    (pN n).aestronglyMeasurable (xN n) (yN n) (jN n) (kN n)
  have BF := b₁ p gx gy j k pF.aestronglyMeasurable xF yF jF kF
  have hB : Tendsto (fun n => ∫ w, B (P U n) (P X n) (P Y n) (P J n) (P K n) w ∂μ) atTop
      (𝓝 (∫ w, B p gx gy j k w ∂μ)) := by
    simp_rw [(BN _).2]
    rw [BF.2]
    exact ((tendsto_energyEntropy_current_pairing hε (P U) (P X) (P J) p gx j
      pN pF xN xF jN jF hp hx' hj).add
      (tendsto_energyEntropy_current_pairing hε (P U) (P Y) (P K) p gy k
        pN pF yN yF kN kF hp hy' hk)).div_const 2
  have hE (r : ℝ) : Tendsto (fun n => ∫ z, energyEntropyBeta ε (P U n (r,z)) ∂ν) atTop
      (𝓝 (∫ z, energyEntropyBeta ε (A (U r) z) ∂ν)) := by
    have h := (hasFDerivAt_integral_energyEntropyBeta hε (A (U r))).continuousAt.tendsto.comp
      ((A.continuous.tendsto (U r)).comp (tendsto_hilbertPartialSum b s hs (U r)))
    apply h.congr'
    exact Eventually.of_forall (fun n =>
      integral_congr_ae ((rectangle_real_projection_represents_polynomial hx hy (s n) (U r)).mono
        (fun _ hw => congrArg (energyEntropyBeta ε) hw)))
  apply tendsto_nhds_unique (hE t |>.sub (hE 0))
  apply hB.neg.congr'
  refine Eventually.of_forall (fun n => ?_)
  have H := rectangle_finite_entropy_balance hT hx hy hε u U X Y J K u₀ hU he hJ hK hgrad heq (s n) t ht
  change _-_ = -(∫ r in 0..t, ∫ z, B (P U n) (P X n) (P Y n) (P J n) (P K n) (r,z) ∂ν) at H
  rw [intervalIntegral.integral_of_le ht.1] at H
  change _-_ = -(∫ r, ∫ z, B (P U n) (P X n) (P Y n) (P J n) (P K n) (r,z) ∂ν
    ∂activeTimeMeasure t) at H
  rw [← integral_prod _ (BN n).1] at H
  exact H.symm

end LSV.CommonMarginal
