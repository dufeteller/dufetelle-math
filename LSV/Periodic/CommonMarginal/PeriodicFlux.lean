/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.WeakTorusCalibratedQuotient
import LSV.StrongExistence.Proposition157Flux

/-! The normalized Borel-variance flux on the physical rectangular torus. -/

open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace LSV.CommonMarginal

/-- Physical-coordinate form of (15.23), with endpoint-matching periodic tests.
The numerator of the conditional moment is differentiated by Fubini. -/
theorem periodic_borel_flux_derivative {Lx Ly δ q₀ : ℝ} (hL : 0 < Lx) (hδ : δ < 1)
    (hq₀ : 0 < q₀) (v : ℝ → ℝ) (hv : Measurable v)
    (hb : ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v y ∈ Icc (1-δ) (1+δ))
    (p D : ℝ × ℝ → ℝ) (q Q : ℝ → ℝ)
    (hp : Integrable p (rectangleMeasure Lx Ly)) (hD : Integrable D (rectangleMeasure Lx Ly))
    (hn : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ p z)
    (hw : ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      HasPeriodicIntervalWeakDerivative Lx (fun x => p (x,y)) (fun x => D (x,y)))
    (hq : HasPeriodicIntervalWeakDerivative Lx q Q)
    (hm : (fun x => ∫ y in Icc 0 Ly, p (x,y)) =ᵐ[volume.restrict (Icc 0 Lx)] q)
    (hpos : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), q₀ ≤ q x) :
    let A := fun x => ∫ y in Icc 0 Ly, v y*p (x,y)
    let B := fun x => ∫ y in Icc 0 Ly, v y*D (x,y)
    let M := fun x => A x / q x
    let F := fun x y => v y*p (x,y)/M x
    HasPeriodicIntervalWeakDerivative Lx A B ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 Ly), HasPeriodicIntervalWeakDerivative Lx (F · y)
        (fun x => (v y*D (x,y) - B x * (v y*(p (x,y)/q x)/M x))/M x +
          Q x / q x * F x y) := by
  intro A B M F
  have hby : ∀ᵐ y ∂volume.restrict (Icc 0 Ly), ‖v y‖ ≤ 1+δ :=
    hb.mono (fun y hy => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [hy.1])]
      exact hy.2)
  have hb' : ∀ᵐ z ∂rectangleMeasure Lx Ly, ‖v z.2‖ ≤ 1+δ := Measure.quasiMeasurePreserving_snd.ae hby
  have hi : Integrable (fun z => v z.2*p z) (rectangleMeasure Lx Ly) := hp.bdd_mul (hv.comp measurable_snd).aestronglyMeasurable hb'
  have hi' : Integrable (fun z => v z.2*D z) (rectangleMeasure Lx Ly) := hD.bdd_mul (hv.comp measurable_snd).aestronglyMeasurable hb'
  have hN : ∀ᵐ y ∂volume.restrict (Icc 0 Ly), HasPeriodicIntervalWeakDerivative Lx
      (fun x => v y*p (x,y)) (fun x => v y*D (x,y)) := by
    filter_upwards [hw] with y hy
    refine ⟨hy.1.const_mul _,hy.2.1.const_mul _,?_⟩
    intro G hG hper
    simp_rw [mul_assoc, integral_const_mul, hy.2.2 G hG hper, mul_neg]
  have hA := periodic_interval_weak_marginal _ Lx _ _ hi hi' hN
  have hlow : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), (1-δ)*q₀ ≤ A x := by
    filter_upwards [hp.prod_right_ae,hi.prod_right_ae,Measure.ae_ae_of_ae_prod hn,hm,hpos]
      with x hx hx' hn' hm' hq'
    have h := integral_mono_ae (hx.const_mul (1-δ)) hx' (by
      filter_upwards [hn',hb] with y hy hb using mul_le_mul_of_nonneg_right hb.1 hy)
    rw [integral_const_mul,hm'] at h
    exact (mul_le_mul_of_nonneg_left hq' (by linarith)).trans h
  have hlow₀ : 0 < (1-δ)*q₀ := mul_pos (by linarith) hq₀
  refine ⟨hA, ?_⟩
  filter_upwards [hN] with y hy
  apply ((hq.mul hy hL).div hA hL _ hlow₀ hlow).congr
  · filter_upwards [hpos,hlow] with x hx ha
    change q x*(v y*p (x,y))/A x = v y*p (x,y)/(A x / q x)
    field_simp [(hq₀.trans_le hx).ne',(hlow₀.trans_le ha).ne']
  · filter_upwards [hpos,hlow] with x hx ha
    change ((Q x*(v y*p (x,y))+q x*(v y*D (x,y)))*A x-q x*(v y*p (x,y))*B x)/(A x)^2 = _
    dsimp only [F,M]
    field_simp [(hq₀.trans_le hx).ne',(hlow₀.trans_le ha).ne']
    ring


/-- The periodic formula on almost every time section of a distributional H¹ density.
The price sections and their periodic traces are derived from the space-time tests. -/
theorem periodic_borel_flux_of_spacetime {T Lx Ly δ q₀ : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hδ : δ < 1) (hq₀ : 0 < q₀) (v q Q : ℝ × ℝ → ℝ) (hv : Measurable v)
    (hb : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (1,0))
    (hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ p w)
    (hq : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx (fun x => q (t,x)) (fun x => Q (t,x)))
    (hm : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
      (∫ y in Icc 0 Ly, p (t,(x,y))) = q (t,x) ∧ q₀ ≤ q (t,x)) :
    ∀ᵐ t ∂activeTimeMeasure T,
      let A := fun x => ∫ y in Icc 0 Ly, v (t,y)*p (t,(x,y))
      let B := fun x => ∫ y in Icc 0 Ly, v (t,y)*D (t,(x,y))
      let M := fun x => A x / q (t,x)
      let F := fun x y => v (t,y)*p (t,(x,y))/M x
      HasPeriodicIntervalWeakDerivative Lx A B ∧
        ∀ᵐ y ∂volume.restrict (Icc 0 Ly), HasPeriodicIntervalWeakDerivative Lx (F · y)
          (fun x => (v (t,y)*D (t,(x,y)) - B x * (v (t,y)*(p (t,(x,y))/q (t,x))/M x))/M x +
            Q (t,x) / q (t,x) * F x y) := by
  have hsection := Measure.ae_ae_of_ae_prod (periodic_price_full_weak_fibres T Lx Ly hLx hLy p D hw)
  filter_upwards [hsection, hb, hw.1.prod_right_ae, hw.2.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod hn, hq, hm] with t hs hb hp hD hn hq hm
  exact periodic_borel_flux_derivative hLx hδ hq₀ _ (hv.comp (measurable_const.prodMk measurable_id))
    hb _ _ _ _ hp hD hn hs hq (hm.mono (fun _ hx => hx.1)) (hm.mono (fun _ hx => hx.2))


/-- Weak divergence conversion used in both coordinates of (15.25).
Take (c,b)=(a,-a) for price and (c,b)=(η²,2b) for the factor. -/
theorem periodic_divergence_pairing {L : ℝ} (p D c b f : ℝ → ℝ)
    (hw : HasPeriodicIntervalWeakDerivative L p D)
    (hc : ContDiff ℝ ∞ c) (hb : Continuous b) (hf : ContDiff ℝ ∞ f)
    (hper : c L = c 0) (hper' : deriv f L = deriv f 0) :
    (∫ x in Icc 0 L, p x*(c x*deriv (deriv f) x + b x*deriv f x)) =
      -(∫ x in Icc 0 L, (c x*D x + (deriv c x-b x)*p x)*deriv f x) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 L)
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hc' := hc.continuous_deriv (by simp)
  have hf'' := hdf.continuous_deriv (by simp)
  have hw' := hw.2.2 (fun x => c x*deriv f x) (hc.mul hdf) (by rw [hper,hper'])
  have dtest (x : ℝ) : deriv (fun s => c s*deriv f s) x =
      deriv c x*deriv f x + c x*deriv (deriv f) x :=
    (((hc.differentiable (by simp) x).hasDerivAt).mul
      ((hdf.differentiable (by simp) x).hasDerivAt)).deriv
  simp_rw [dtest] at hw'
  have integrable (w h : ℝ → ℝ) (hw : Integrable w μ) (hc : Continuous h) :
      Integrable (fun x => w x*h x) μ := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) hc.continuousOn
    exact hw.mul_bdd hc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hC)
  let Z := fun x => D x*(c x*deriv f x)
  let W := fun x => p x*(deriv c x*deriv f x+c x*deriv (deriv f) x)
  let V := fun x => p x*(c x*deriv (deriv f) x+b x*deriv f x)
  have hZ : Integrable Z μ := integrable _ _ hw.2.1 (hc.continuous.mul hdf.continuous)
  have hW : Integrable W μ := integrable _ _ hw.1 ((hc'.mul hdf.continuous).add (hc.continuous.mul hf''))
  have hV : Integrable V μ := integrable _ _ hw.1 ((hc.continuous.mul hf'').add (hb.mul hdf.continuous))
  change (∫ x, Z x ∂μ) = -(∫ x, W x ∂μ) at hw'
  have he (x : ℝ) : (c x*D x+(deriv c x-b x)*p x)*deriv f x = Z x+W x-V x := by
    dsimp [Z,W,V]; ring
  change (∫ x, V x ∂μ) = _
  simp_rw [he]
  change _ = -(∫ x, Z x+W x-V x ∂μ)
  have hZW : Integrable (fun x => Z x+W x) μ := hZ.add hW
  rw [integral_sub hZW hV,integral_add hZ hW,hw']
  ring


/-- Integrating the flux in (15.18) reproduces the price marginal, including
the zero sections before strict positivity of the scalar solution is known. -/
theorem integral_calibrated_flux {Ly m V : ℝ} (hm : 0 < m) (p v : ℝ → ℝ)
    (hp : Integrable p (fibreMeasure Ly)) (hn : ∀ᵐ y ∂fibreMeasure Ly, 0 ≤ p y)
    (hv : Measurable v) (hb : ∀ᵐ y ∂fibreMeasure Ly, v y ∈ Icc m V) :
    let q := ∫ y, p y ∂fibreMeasure Ly
    let A := ∫ y, v y*p y ∂fibreMeasure Ly
    (∫ y, v y*p y/(A/q) ∂fibreMeasure Ly) = q := by
  intro q A
  rw [integral_div]
  change A/(A/q) = q
  by_cases hq : q = 0
  · simp [hq]
  have hqp : 0 < q := lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm hq)
  have hi := hp.bdd_mul hv.aestronglyMeasurable (hb.mono (fun y hy => by
    change ‖v y‖ ≤ V
    rw [Real.norm_eq_abs,abs_of_pos (hm.trans_le hy.1)]
    exact hy.2))
  have hl := integral_mono_ae (hp.const_mul m) hi (by
    filter_upwards [hb, hn] with y hy hn using mul_le_mul_of_nonneg_right hy.1 hn)
  rw [integral_const_mul] at hl
  have ha : 0 < A := (mul_pos hm hqp).trans_le hl
  field_simp [ha.ne', hq]


/-- The spatial weak derivative on a character, resolved into cosine and sine
components. This gives the multiplier i k without differentiating p pointwise. -/
theorem periodic_character_gradient {L k : ℝ} (p D θ : ℝ → ℝ)
    (hw : HasPeriodicIntervalWeakDerivative L p D)
    (hθ : ContDiff ℝ ∞ θ) (hd : ∀ x, HasDerivAt θ k x)
    (hcos : Real.cos (θ L) = Real.cos (θ 0)) (hsin : Real.sin (θ L) = Real.sin (θ 0)) :
    (∫ x in Icc 0 L, D x * Real.cos (θ x)) = k * ∫ x in Icc 0 L, p x * Real.sin (θ x) ∧
    (∫ x in Icc 0 L, D x * Real.sin (θ x)) = -k * ∫ x in Icc 0 L, p x * Real.cos (θ x) := by
  have hc := hw.2.2 _ hθ.cos hcos
  have hs := hw.2.2 _ hθ.sin hsin
  have dc (x : ℝ) : deriv (fun s => Real.cos (θ s)) x = -Real.sin (θ x)*k := (hd x).cos.deriv
  have ds (x : ℝ) : deriv (fun s => Real.sin (θ s)) x = Real.cos (θ x)*k := (hd x).sin.deriv
  simp_rw [dc,← mul_assoc,mul_neg,integral_mul_const,integral_neg] at hc
  simp_rw [ds,← mul_assoc,integral_mul_const] at hs
  exact ⟨by linarith only [hc],by linarith only [hs]⟩

end LSV.CommonMarginal
