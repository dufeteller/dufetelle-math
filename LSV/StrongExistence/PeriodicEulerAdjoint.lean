/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicSuperpositionCell
import LSV.StrongExistence.PeriodicSuperpositionTaylor
import LSV.PlanarAdjointIntegratedMoments
import LSV.Classical.WholeSpaceGaussianMomentDifferentiation

/-! The exact local adjoint expansion of a periodic Gaussian Euler step
against a classical spatial density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff
set_option maxHeartbeats 2600000

noncomputable section

namespace LSV

/-- The order-two Euler adjoint expansion uses genuine spatial derivatives
and the actual six Gaussian moments. -/
theorem planar_normalized_adjoint_expansion_c2
    (p : ℝ × ℝ → ℝ) (b : Fin 2 → (ℝ × ℝ) → ℝ) (a L : Fin 3 → (ℝ × ℝ) → ℝ)
    (hp : ContDiff ℝ 2 p) (hb : ∀ i, ContDiff ℝ 2 (b i)) (ha : ∀ i, ContDiff ℝ 2 (a i))
    (hL : ∀ i, ContDiff ℝ 2 (L i))
    (hcov : ∀ x, L 0 x ≠ 0 ∧ L 2 x ≠ 0 ∧ (L 0 x)^2=a 0 x ∧
      L 0 x*L 1 x=a 1 x ∧ (L 1 x)^2+(L 2 x)^2=a 2 x)
    (h : ℝ) (hh : 0 < h) (B : (ℝ × ℝ) → ℝ)
    (hB : Integrable B volume) (hB₂ : Integrable (fun z => (1+‖z‖)^2*B z) volume) :
    let r := Real.sqrt h
    let F := planarAdjointGaussianSource p (fun y => r*b 0 y) (fun y => r*b 1 y) (L 0) (L 1) (L 2)
    (∀ n ≤ 2, ∀ x z, ‖iteratedFDeriv ℝ n (fun y => F y z) x‖ ≤ B z) →
    ∀ x : ℝ × ℝ,
      (∫ z, F (x-r • z) z) - (p x + h*spatialAdjointDensity b a p x +
        h^2*spatialAdjointDensity (fun _ _ => 0) (planarDriftSquareCovariance b) p x) =
        ∫ z, planarAdjointSourceRemainder F r x z := by
  intro r F henv x
  let m := planarNormalizedAdjointMoments h b a p
  have hb₀ (y : ℝ × ℝ) : 0 ≤ B y := (norm_nonneg _).trans (henv 0 (by decide) 0 y)
  have hc : ContDiff ℝ 2 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2) := by
    let V := (ℝ × ℝ) × (ℝ × ℝ)
    have H := planarTriangularGaussianDensity_contDiff_parameters
      (fun z : V => r*b 0 z.1) (fun z : V => r*b 1 z.1) (fun z : V => L 0 z.1)
      (fun z : V => L 1 z.1) (fun z : V => L 2 z.1) (fun z : V => z.2.1) (fun z : V => z.2.2)
      (contDiff_const.mul ((hb 0).comp contDiff_fst)) (contDiff_const.mul ((hb 1).comp contDiff_fst))
      ((hL 0).comp contDiff_fst) ((hL 1).comp contDiff_fst) ((hL 2).comp contDiff_fst)
      contDiff_snd.fst contDiff_snd.snd (fun z => (hcov z.1).1) (fun z => (hcov z.1).2.1)
    exact (hp.comp contDiff_fst).mul H
  have hc₂ (z : ℝ × ℝ) : ContDiff ℝ 2 (fun y => F y z) :=
    hc.comp (contDiff_id.prodMk contDiff_const)
  have hj (i j : Fin 6) (y : ℝ × ℝ) : Integrable (fun z => planarAdjointMomentMonomial i z*
      spatialTestJet (fun w => F w z) j y) volume ∧
      (∫ z, planarAdjointMomentMonomial i z*spatialTestJet (fun w => F w z) j y) =
        spatialTestJet (m i) j y := by
    let w := planarAdjointMomentMonomial i
    have hw : Measurable w := by
      fin_cases i <;> first | exact measurable_const | exact measurable_fst | exact measurable_snd |
        exact measurable_fst.pow_const 2 | exact measurable_fst.mul measurable_snd | exact measurable_snd.pow_const 2
    have hm (z : ℝ × ℝ) : Integrable (fun y => F z y*w y) volume ∧
        (∫ y, F z y*w y) = m i z :=
      planar_normalized_profile_moments h hh.le b a L p hcov i z
    have he : (fun y => ∫ z, w z*F y z) = m i := by
      funext y
      simpa only [mul_comm] using (hm y).2
    have hwei (n : ℕ) (hn : n ≤ 2) (y z : ℝ × ℝ) :
        |w z| *‖iteratedFDeriv ℝ n (fun a => F a z) y‖ ≤ (1+‖z‖)^2*B z :=
      mul_le_mul (planarAdjointMomentMonomial_bound i z) (henv n hn y z) (norm_nonneg _) (by positivity)
    have H (v u : ℝ × ℝ) := planar_weighted_profile_directional_derivatives_of_c2
      _ hc w _ hw hB₂ hwei v u y
    simp only [he] at H
    fin_cases j
    · change Integrable (fun z => w z*F y z) volume ∧ (∫ z, w z*F y z) = m i y
      exact ⟨by simpa only [mul_comm] using (hm y).1,congrFun he y⟩
    · exact ⟨(H (1,0) (1,0)).1,(H (1,0) (1,0)).2.2.1.symm⟩
    · exact ⟨(H (0,1) (0,1)).1,(H (0,1) (0,1)).2.2.1.symm⟩
    · exact ⟨(H (1,0) (1,0)).2.1,(H (1,0) (1,0)).2.2.2.symm⟩
    · exact ⟨(H (1,0) (0,1)).2.1,(H (1,0) (0,1)).2.2.2.symm⟩
    · exact ⟨(H (0,1) (0,1)).2.1,(H (0,1) (0,1)).2.2.2.symm⟩
  have hi : Integrable (fun z => F (x-r • z) z) volume :=
    hB.mono' (hc.continuous.comp (show Continuous (fun z : ℝ × ℝ => (x-r • z,z)) by fun_prop)).aestronglyMeasurable
      (ae_of_all _ (fun z => by simpa only [norm_iteratedFDeriv_zero] using henv 0 (by decide) (x-r • z) z))
  obtain ⟨h0,_,h1,_,h2,_⟩ := planar_profile_integrated_differentials F hc₂ m hj x
  have hpol := (planar_profile_integrated_taylor F hc₂ m hj h hh.le x).trans
    (planar_normalized_moment_adjoint_identity h hh.le b a p hb ha hp x)
  have hs : r^2 = h := Real.sq_sqrt hh.le
  rw [← hpol]
  change _ = ∫ z, F (x-r • z) z - F x z + r*(fderiv ℝ (fun y => F y z) x z) -
    r^2/2*planarSecondDifferential (fun y => F y z) x z z
  have H := integral_sub ((hi.sub h0).add (h1.const_mul r)) (h2.const_mul (r^2/2))
  simp only [Pi.add_apply,Pi.sub_apply] at H
  rw [H]
  have H' := integral_add (hi.sub h0) (h1.const_mul r)
  simp only [Pi.add_apply,Pi.sub_apply] at H'
  rw [H',integral_sub hi h0,integral_const_mul,integral_const_mul,hs]
  change _ - (_ - r * _ + _) = _
  ring


/-- The normalized source profile computes the same Euler transition
pairing. This follows by rescaling its actual Gaussian innovations. -/
theorem PlanarCoefficientField.euler_normalized_source_test
    (d : PlanarCoefficientField) (t h : ℝ) (hh : 0 < h) (p φ : ℝ × ℝ → ℝ)
    (hφ : Measurable φ) :
    let r := Real.sqrt h
    let b := d.eulerAveragedDrift t h
    let a := d.eulerAveragedCovariance t h
    let L := fun i x => planarCholesky (a 0 x) (a 1 x) (a 2 x) i
    let F := planarAdjointGaussianSource p (fun y => r*b 0 y) (fun y => r*b 1 y) (L 0) (L 1) (L 2)
    (∀ x, L 0 x ≠ 0 ∧ L 2 x ≠ 0) →
    ∀ x, p x*(∫ y, φ y ∂(d.eulerStep t h).kernel x) = ∫ z, F x z*φ (x+r • z) := by
  intro r b a L F hL x
  have ha (i : Fin 3) : Measurable (a i) := d.eulerAveragedCovariance_measurable t h i
  have hLm (i : Fin 3) : Measurable (L i) :=
    planarCholesky_measurable _ _ _ (ha 0) (ha 1) (ha 2) i
  let G : PlanarGaussianStep := {
    meanX := fun z => r*b 0 z
    meanY := fun z => r*b 1 z
    lowerXX := L 0
    lowerYX := L 1
    lowerYY := L 2
    meanX_measurable := measurable_const.mul (d.eulerAveragedDrift_measurable t h 0)
    meanY_measurable := measurable_const.mul (d.eulerAveragedDrift_measurable t h 1)
    lowerXX_measurable := hLm 0
    lowerYX_measurable := hLm 1
    lowerYY_measurable := hLm 2 }
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hs : r^2 = h := Real.sq_sqrt hh.le
  let S := d.eulerStep t h
  have he (i : Fin 3) : planarCholesky
      (planarCellIntegral (d.covariance 0) t h x) (planarCellIntegral (d.covariance 1) t h x)
      (planarCellIntegral (d.covariance 2) t h x) i = r*L i x := by
    have H := planarCholesky_normalized
      (planarCellIntegral (d.covariance 0) t h x) (planarCellIntegral (d.covariance 1) t h x)
      (planarCellIntegral (d.covariance 2) t h x) h hh i
    change _ / r = L i x at H
    exact (div_eq_iff hr.ne').mp H |>.trans (mul_comm _ _)
  have he' (i : Fin 2) : planarCellIntegral (d.drift i) t h x = r*(r*b i x) := by
    have H : r*r = h := by simpa only [pow_two] using hs
    rw [← mul_assoc,H]
    change _ = h*(planarCellIntegral (d.drift i) t h x / h)
    field_simp
  have heq (z : ℝ × ℝ) : S.update x z = x+r • G.update x z := by
    apply Prod.ext
    · change x.1 + planarCellIntegral (d.drift 0) t h x +
          planarCholesky (planarCellIntegral (d.covariance 0) t h x)
            (planarCellIntegral (d.covariance 1) t h x) (planarCellIntegral (d.covariance 2) t h x) 0*z.1 =
        x.1+r*(r*b 0 x+L 0 x*z.1)
      rw [he 0,he' 0]
      ring
    · change x.2 + planarCellIntegral (d.drift 1) t h x +
          planarCholesky (planarCellIntegral (d.covariance 0) t h x)
            (planarCellIntegral (d.covariance 1) t h x) (planarCellIntegral (d.covariance 2) t h x) 1*z.1 +
          planarCholesky (planarCellIntegral (d.covariance 0) t h x)
            (planarCellIntegral (d.covariance 1) t h x) (planarCellIntegral (d.covariance 2) t h x) 2*z.2 =
        x.2+r*(r*b 1 x+L 1 x*z.1+L 2 x*z.2)
      rw [he 1,he 2,he' 1]
      ring
  change p x*(∫ y, φ y ∂S.kernel x) = _
  rw [S.integral_kernel x φ hφ]
  simp_rw [heq]
  have hφ' : Measurable (fun z => φ (x+r • z)) := hφ.comp (by fun_prop)
  rw [← G.integral_kernel x (fun z => φ (x+r • z)) hφ',
    G.kernel_integral_density x (hL x).1 (hL x).2,← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ _)
  intro z
  change p x*(G.density x z*φ (x+r • z)) = (p x*G.density x z)*φ (x+r • z)
  ring


end LSV
