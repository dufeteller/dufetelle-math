/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MeasurableZoom

/-!
# Interior Lp estimate on the flux in the divergence equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}


theorem interior_flux {m : ℝ} (hm : 0 < m) (M L : ℝ) (hp : 1 ≤ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : ℝ} {U : Flow} {A : Field}, Controlled m M L B U A →
      0 < B → (∫ w in cylinder (1/4), |U.v w|^p) ≤ D*B^p := by
  obtain ⟨C,hC,h⟩ := interior_gradient hm M L hp
  refine ⟨2^(p-1) * (2*(1/4)^3+|M|^p*C),by positivity,?_⟩
  intro B U A hu hb
  have hp' := zero_le_one.trans hp
  have hi := on_compact (power_bdd U.bv hp') (cylinder_compact (1/4))
  have hg := on_compact (power_bdd U.bg hp') (cylinder_compact (1/4))
  have : IsFiniteMeasure (volume.restrict (cylinder (1/4))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (cylinder_compact _).measure_lt_top⟩
  have hj : IntegrableOn (fun w => B^p + |M|^p * |U.g w|^p) (cylinder (1/4)) :=
    (integrable_const _).fun_add (hg.const_mul _)
  have he := integral_mono_ae hi (hj.const_mul ((2:ℝ)^(p-1)))
    ((ae_restrict_mem (cylinder_compact _).measurableSet).mono fun w hw => by
      refine (rpow_le_rpow (abs_nonneg _) (flux_bound hu hw) hp').trans ?_
      dsimp only
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨B,hb.le⟩ : ℝ≥0)
        (⟨|M| * |U.g w|,by positivity⟩ : ℝ≥0) hp)
  rw [integral_const_mul,integral_add (integrable_const _) (hg.const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul,cylinder_mass (by norm_num : (0:ℝ)<1/4)] at he
  refine he.trans ?_
  rw [mul_assoc ((2:ℝ)^(p-1)) _ (B^p),add_mul,mul_assoc (|M|^p)]
  gcongr
  exact h hu hb

theorem scaled {g : Field} (hg : Bdd g) (hp : 1 ≤ p) (hr : 0 < r)
    {D e : ℝ} (he : 0 < e) (hB : 0 < B) (hC : 0 < C)
    (h : (∫ w in cylinder (1/4), |r*g (zoom z r w)|^p) ≤ D*(B*(C*e))^p) :
    (∫ w in rect z (r/4), |g w/e|^p) ≤ D*C^p*r^3*(B/r)^p := by
  have hg' : Bdd (fun z => g z/e) := by
    simpa only [div_eq_mul_inv] using hg.mul (Bdd.const e⁻¹)
  rw [show r/4 = r*(1/4) by ring,zoom_bdd z hr (by norm_num : (0:ℝ) < 1/4)
    (power_bdd hg' (zero_le_one.trans hp))]
  simp only [abs_mul,abs_of_pos hr,Real.mul_rpow hr.le (abs_nonneg _),integral_const_mul,
    Real.mul_rpow hB.le (mul_pos hC he).le,Real.mul_rpow hC.le he.le] at h
  simp only [abs_div,abs_of_pos he,Real.div_rpow (abs_nonneg _) he.le,integral_div,
    Real.div_rpow hB.le hr.le]
  have hr' := rpow_pos_of_pos hr p
  have he' := rpow_pos_of_pos he p
  field_simp
  linarith only [h]

end Morrey

end
end LSV.Calibration.CIR
