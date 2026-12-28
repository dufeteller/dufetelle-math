/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianHeat
import DufetelleMath.MathematicalFinance.CIRStationaryPriceConvolutionSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Temporal continuity and uniformly bounded relative price jets. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

/-- Continuity of each price jet in the variance parameter extends through variance zero. -/
theorem continuous_cirGaussianCompensatedPriceDensity_varianceJet {b : ℝ} (hb : 1 ≤ b) (k : ℕ) (x : ℝ) :
    Continuous (fun v : ℝ => iteratedDeriv k (cirGaussianCompensatedPriceDensity b v.toNNReal) x) := by
  obtain ⟨C,hC,hq⟩ := exists_cirStationaryPriceDensity_relativeDerivBound hb k
  obtain ⟨_,_,hQ⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb k
  let q := cirStationaryPriceDensity b
  let B := (∫ y, cirStationaryRawPriceDensity b y)⁻¹
  let F (v z : ℝ) := iteratedDeriv k q (x+(v.toNNReal : ℝ)/2+Real.sqrt v.toNNReal*z)
  have hqC := (contDiff_cirStationaryPriceDensity b).continuous_iteratedDeriv k (by simp)
  have hAbs (z : ℝ) : ‖iteratedDeriv k q z‖ ≤ C*B := by
    refine (hq k le_rfl z).trans (mul_le_mul_of_nonneg_left ?_ hC)
    change B*Real.exp (-b*Real.sqrt (1+z^2)) ≤ B
    have hB : 0 ≤ B := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
    have he : -b*Real.sqrt (1+z^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hb)) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr he) hB).trans_eq (mul_one B)
  have hF (v : ℝ) : Continuous (F v) := by
    apply hqC.comp
    fun_prop
  have hFv (z : ℝ) : Continuous (fun v => F v z) := by
    apply hqC.comp
    have hV : Continuous (fun v : ℝ => (v.toNNReal : ℝ)) := NNReal.continuous_coe.comp continuous_real_toNNReal
    exact (continuous_const.add (hV.div_const 2)).add ((Real.continuous_sqrt.comp hV).mul_const z)
  have hRep (v : ℝ) : iteratedDeriv k (cirGaussianCompensatedPriceDensity b v.toNNReal) x =
      ∫ z, F v z ∂gaussianReal 0 1 :=
    ((hQ (gaussianReal ((v.toNNReal : ℝ)/2) v.toNNReal)).2 k le_rfl x).1.trans
      (integral_cirCompensatedGaussian_eq hqC v.toNNReal x)
  simp_rw [hRep]
  refine continuous_iff_continuousAt.mpr fun v => ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*B)
  · exact Eventually.of_forall (fun w => (hF w).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w => ae_of_all _ (fun z => hAbs _))
  · exact integrable_const _
  · exact ae_of_all _ (fun z => (hFv z).continuousAt.tendsto)

/-- The order-`k` relative price jet of the Gaussian compensated marginal. -/
noncomputable def cirGaussianCompensatedPriceDensity_jetRatio (b : ℝ) (k : ℕ) (v x : ℝ) : ℝ :=
  iteratedDeriv k (cirGaussianCompensatedPriceDensity b v.toNNReal) x /
    cirGaussianCompensatedPriceDensity b v.toNNReal x

/-- The relative derivatives have a common variance Lipschitz bound, including at the initial trace. -/
theorem exists_cirGaussianCompensatedPriceDensity_jetRatio_lipschitz {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ k ≤ n, ∀ x,
      LipschitzOnWith C (fun v => cirGaussianCompensatedPriceDensity_jetRatio b k v x) (Ici 0) := by
  obtain ⟨C,hC,h⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb (n+2)
  let K : ℝ≥0 := ⟨C+C^2,by positivity⟩
  refine ⟨K,fun k hk x => ?_⟩
  let Q (v : ℝ) := cirGaussianCompensatedPriceDensity b v.toNNReal
  let J (i : ℕ) (v : ℝ) := iteratedDeriv i (Q v) x
  let R (i : ℕ) (v : ℝ) := cirGaussianCompensatedPriceDensity_jetRatio b i v x
  let dR (v : ℝ) := (R (k+1) v+R (k+2) v-R k v*(R 1 v+R 2 v))/2
  have hPos (v : ℝ) : 0 < Q v x := (h (gaussianReal ((v.toNNReal : ℝ)/2) v.toNNReal)).1 x
  have hR (i : ℕ) (hi : i ≤ n+2) (v : ℝ) : ‖R i v‖ ≤ C := by
    have hJ : ‖J i v‖ ≤ C*Q v x := ((h (gaussianReal ((v.toNNReal : ℝ)/2) v.toNNReal)).2 i hi x).2
    change ‖J i v/Q v x‖ ≤ C
    rw [norm_div,Real.norm_of_nonneg (hPos v).le,div_le_iff₀ (hPos v)]
    exact hJ
  have hDiff (v : ℝ) (hv : 0 < v) : HasDerivAt (R k) (dR v) v := by
    have hJ := hasDerivAt_cirGaussianCompensatedPriceDensity_varianceJet hb hv k x
    have hq := hasDerivAt_cirGaussianCompensatedPriceDensity_varianceJet hb hv 0 x
    have hD₀ : HasDerivAt (fun w => Q w x) ((J 1 v+J 2 v)/2) v := by
      simpa only [iteratedDeriv_zero,zero_add,J,Q] using hq
    have hquot := hJ.div hD₀ (hPos v).ne'
    have hD (i : ℕ) : R i v = J i v/Q v x := rfl
    have he : dR v = (((J (k+1) v+J (k+2) v)/2)*Q v x-J k v*((J 1 v+J 2 v)/2))/(Q v x)^2 := by
      dsimp only [dR]
      simp_rw [hD]
      field_simp [(hPos v).ne']
    rw [he]
    exact hquot
  have hBound (v : ℝ) : ‖dR v‖ ≤ C+C^2 := by
    change ‖(R (k+1) v+R (k+2) v-R k v*(R 1 v+R 2 v))/2‖ ≤ _
    rw [norm_div,Real.norm_two,div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ ‖R (k+1) v+R (k+2) v‖+‖R k v*(R 1 v+R 2 v)‖ := norm_sub_le _ _
      _ ≤ (C+C)+C*(C+C) := by
        rw [norm_mul]
        exact add_le_add ((norm_add_le ..).trans (add_le_add (hR _ (by omega) v) (hR _ (by omega) v)))
          (mul_le_mul (hR _ (by omega) v) ((norm_add_le ..).trans
            (add_le_add (hR _ (by omega) v) (hR _ (by omega) v))) (norm_nonneg _) hC)
      _ = _ := by ring
  have hL : LipschitzOnWith K (R k) (Ioi 0) :=
    (convex_Ioi (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun v hv => (hDiff v hv).hasDerivWithinAt)
      (fun v _ => (NNReal.coe_le_coe.mp (hBound v)))
  have hV (i : ℕ) : Continuous (J i) := continuous_cirGaussianCompensatedPriceDensity_varianceJet hb i x
  have h₀ : Continuous (fun v => Q v x) := by simpa only [J,iteratedDeriv_zero] using hV 0
  have hCont : Continuous (R k) := (hV k).div h₀ (fun v => (hPos v).ne')
  rw [← closure_Ioi]
  exact hL.closure hCont.continuousOn

end DufetelleMath.MathematicalFinance
