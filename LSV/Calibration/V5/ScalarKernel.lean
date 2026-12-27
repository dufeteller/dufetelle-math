/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarBound
import LSV.Calibration.V5.LocalExistence
import LSV.Interval.ScalarConstruction

/-!
# Positive Gaussian scalar kernel under (H)

Restart the Euler construction after any date. The new smoothing estimate
gives the density input to the parametrix proof at every restart. We use
the original coefficient throughout. The final identification follows
the composition argument of LSV.ScalarOriginalGaussianKernel.
-/

open MeasureTheory Set Real Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

variable {a : ℝ × ℝ → ℝ} {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
namespace Elliptic
variable (H : Elliptic a T)

include H in
theorem restart (s x : ℝ) (hs : 0 ≤ s) (hst : s < T) :
    ∃ q : ℝ → ProbabilityMeasure ℝ,
      HasScalarScoreDensityCurve q (scalarTimeShiftCoefficient a s) (T-s) ∧
        (q 0 : Measure ℝ) = Measure.dirac x := by
  let G : Elliptic (scalarTimeShiftCoefficient a s) (T-s) :=
    ⟨H.lo,H.hi,H.K,H.positive,scalarTimeShiftCoefficient_measurable a H.measurable s,
      scalarTimeShiftCoefficient_bounds a T s H.lo H.hi ⟨hs,hst.le⟩ H.bounds,
      scalarTimeShiftCoefficient_lipschitz a T s H.K ⟨hs,hst.le⟩ H.lip⟩
  let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac x,by infer_instance⟩
  obtain ⟨ν,h₀,hQ⟩ := scalar_path G.measurable (sub_pos.mpr hst) G.positive G.bounds G.lip μ
  exact ⟨_,G.score_density hQ,congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) h₀⟩

include H in
theorem kernel (hT : 0 ≤ T) : HasPositiveGaussianScalarKernel a T := by
  have hb := H.bounds 0 ⟨le_rfl,hT⟩ 0
  have hhi : 0 < H.hi := H.positive.trans_le (hb.1.trans hb.2)
  have hiden (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (x : ℝ) :
      Integrable (fun y=>scalarSignedParametrix a ((s,t),(x,y))) ∧
      (∀ᵐ y,0≤scalarSignedParametrix a ((s,t),(x,y))) ∧
      (∫y,scalarSignedParametrix a ((s,t),(x,y)))=1 := by
    obtain ⟨q,hq,hq0⟩ := H.restart s x hs (hst.trans_le ht)
    have hsT : s∈Icc 0 T := ⟨hs,hst.le.trans ht⟩
    have hd := hq.signedParametrix
      (scalarTimeShiftCoefficient_measurable a H.measurable s)
      H.lo H.hi H.positive
      (scalarTimeShiftCoefficient_bounds a T s H.lo H.hi hsT H.bounds)
      H.K (scalarTimeShiftCoefficient_lipschitz a T s H.K hsT H.lip) x hq0
      (t-s) ⟨sub_pos.mpr hst,by linarith⟩
    simp only [scalarSignedParametrix_timeShift,add_zero,add_sub_cancel] at hd
    exact ⟨hd.1,hd.2.1,hd.2.2.1⟩
  have hnonneg (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (x y : ℝ) :
      0≤scalarSignedParametrix a ((s,t),(x,y)) :=
    scalarSignedParametrix_nonnegative_of_ae a H.measurable H.lo H.hi T
      H.positive H.bounds H.K H.lip s t x hs hst ht (hiden s t hs hst ht x).2.1 y
  have hcompose (s u t : ℝ) (hs : 0≤s) (hsu : s<u) (hut : u<t) (ht : t≤T) (x y : ℝ) :
      scalarSignedParametrix a ((s,t),(x,y))=
        ∫z,scalarSignedParametrix a ((s,u),(x,z))*
          scalarSignedParametrix a ((u,t),(z,y)) := by
    obtain ⟨q,hq,hq0⟩ := H.restart s x hs ((hsu.trans hut).trans_le ht)
    exact scalarSignedParametrix_chapmanKolmogorov_of_shifted_curve a H.measurable
      H.lo H.hi T H.positive H.bounds H.K H.lip s u t x hs hsu hut ht q hq hq0 y
  obtain ⟨c,C,hc0,hC0,hlower⟩ := scalarSignedParametrix_global_gaussian_lower_of_transition
    a H.measurable H.lo H.hi T H.positive hhi H.bounds H.K H.lip hnonneg hcompose
  refine ⟨scalarSignedParametrix_measurable a H.measurable,
    scalarSignedParametrix_continuous_spatial a H.measurable H.lo H.hi T
      H.positive H.bounds H.K H.lip,?_,hcompose,c,C,_,4*H.hi,hc0,hC0,?_,by positivity,
    scalarSignedParametrix_global_gaussian_bound a H.measurable H.lo H.hi T
      H.positive hhi H.bounds H.K H.lip,hlower⟩
  · intro s t hs hst ht x
    refine ⟨(hiden s t hs hst ht x).1,(hiden s t hs hst ht x).2.2,?_⟩
    intro y
    exact (mul_pos (div_pos hc0 (Real.sqrt_pos.mpr (sub_pos.mpr hst)))
      (Real.exp_pos _)).trans_le (hlower s t x y hs hst ht)
  · exact mul_nonneg (scalarFrozenLeadingBudget_nonneg H.lo H.hi T)
      (gaussianTimeGlobalBudget_pos _ T).le

end Elliptic
variable {d : Data}

def Target.elliptic (H : Target d) : Elliptic d.a d.T :=
  ⟨H.amin,H.amax,H.K.toNNReal,H.amin_pos,d.ma,H.bounds,H.lipschitz⟩

theorem Target.gaussian (H : Target d) (hQ : PriceEquation d.a d.T Q) :
    HasPositiveGaussianMixtureCurve Q d.a d.T :=
  (H.elliptic.kernel d.T_pos.le).initialMixture d.ma Q
    ((H.elliptic.score_density hQ).signedParametrixMixture d.ma H.amin H.amax H.amin_pos
      H.bounds H.K.toNNReal H.lipschitz)

/-- A single scalar law with the Gaussian pointwise bounds, the price
expectation and a coupling to the full initial measure. -/
theorem Target.scalar_law (H : Target d) {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hμ : P.Initial μ) :
    ∃ Z : Coupling d μ (PriceSpace d), PriceEquation d.a d.T Z.Q ∧
      HasPositiveGaussianScalarKernel d.a d.T ∧
      HasPositiveGaussianMixtureCurve Z.Q d.a d.T ∧
      Nonempty (Interval.PriceDensity d.T Z.Q) ∧
      ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Z.Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Z.Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Z.Q 0 : Measure ℝ) := by
  obtain ⟨Z,hQ⟩ := H.coupling μ
  have hi : Integrable Real.exp (Z.Q 0 : Measure ℝ) := by
    rw [← Z.price]
    apply (integrable_map_measure continuous_exp.aestronglyMeasurable
      (Z.measurable _).aemeasurable).mpr
    have hh := hμ.2.1
    rw [← Z.joint] at hh
    have hj := hh.comp_measurable Z.mw
    exact hj.congr (Z.initial.mono fun _ ho => congrArg Real.exp ho.symm)
  have hk := H.elliptic.kernel d.T_pos.le
  have hg := H.gaussian hQ
  have hlo := H.bounds 0 ⟨le_rfl,d.T_pos.le⟩ 0
  have hhi := H.amin_pos.le.trans (hlo.1.trans hlo.2)
  refine ⟨Z,hQ,hk,hg,Interval.priceDensity_of_kernel hk hg,
    scalar_gaussian_price_expectation Z.Q d.a d.a d.T H.amax d.T_pos.le d.ma hhi ?_
      (H.elliptic.score_density hQ) hg hi⟩
  intro t ht x
  have h := H.bounds _ ht x
  rw [abs_of_nonneg (H.amin_pos.le.trans h.1)]
  exact h.2

end
end LSV.Calibration.V5
