/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakCalibratedEntropyCurrents

/-! Identification of the calibrated weak currents with the weighted
fields in Definition 15.11, including the scalar marginal correction. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.PeriodicLSVCoefficients

variable (d : PeriodicLSVCoefficients)

def entropyMixedSource (z : ℝ × ℝ) : ℝ :=
  d.rho z*deriv d.eta z.2+d.eta z.2*partialY d.rho z+
    d.rho z*d.eta z.2/2*(partialY d.V z/d.V z)

theorem partialX_priceKernel (z : ℝ × ℝ) :
    partialX (fun u => d.a u.1*d.V u) z =
      d.a z.1*d.V z*(deriv d.a z.1/d.a z.1+partialX d.V z/d.V z) := by
  have ha := (d.sa.differentiable (by simp) z.1).hasDerivAt
  have hv := smooth_slice_derivative_x d.V d.sV z.1 z.2
  have hp := smooth_slice_derivative_x (fun u : ℝ × ℝ => d.a u.1*d.V u)
    ((d.sa.comp contDiff_fst).mul d.sV) z.1 z.2
  rw [hp.unique (ha.mul hv)]
  simp only [Prod.mk.eta]
  field_simp [(d.pa z.1).ne',(d.pV z).ne']

theorem partialY_factorKernel (z : ℝ × ℝ) :
    partialY (fun u => (d.eta u.2)^2) z = 2*d.eta z.2*deriv d.eta z.2 := by
  have he := (d.seta.differentiable (by simp) z.2).hasDerivAt
  have hp := smooth_slice_derivative_y (fun u : ℝ × ℝ => (d.eta u.2)^2)
    ((d.seta.comp contDiff_snd).pow 2) z.1 z.2
  simpa using hp.unique (he.pow 2)

theorem partialY_mixedKernel (z : ℝ × ℝ) :
    partialY d.classicalMixedKernel z = Real.sqrt (d.a z.1*d.V z)*d.entropyMixedSource z := by
  have he := (d.seta.differentiable (by simp) z.2).hasDerivAt
  have hv := smooth_slice_derivative_y d.V d.sV z.1 z.2
  have hr := smooth_slice_derivative_y d.rho d.srho z.1 z.2
  have haV := mul_pos (d.pa z.1) (d.pV z)
  have hc := (hv.const_mul (d.a z.1)).sqrt haV.ne'
  have hk := hasDerivAt_partialY_slice_of_contDiff_one _ (d.classicalMixedKernel_regular.1.of_le
    (by norm_num)) z.1 z.2
  have hid := hk.unique ((hr.mul he).mul hc)
  simp only [Prod.mk.eta,Pi.mul_apply] at hid
  rw [hid]
  have hs : Real.sqrt (d.a z.1*d.V z)^2 = d.a z.1*d.V z := Real.sq_sqrt haV.le
  unfold entropyMixedSource
  field_simp [(Real.sqrt_pos.mpr haV).ne',(d.pV z).ne']
  linear_combination -(d.rho z*d.eta z.2*partialY d.V z)*hs

end LSV.PeriodicLSVCoefficients

namespace LSV.PeriodicFisherDensity

variable {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)

def entropyVolatility (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt ((d w.1).a w.2.1*((d w.1).V w.2/M (w.1,w.2.1)))

def entropyScalar (d : ℝ → PeriodicLSVCoefficients) (S : ℝ × ℝ → ℝ)
    (tx : ℝ × ℝ) : ℝ :=
  S tx+deriv (d tx.1).a tx.2/(d tx.1).a tx.2+1

def entropyPriceField (d : ℝ → PeriodicLSVCoefficients) (M S mLog n : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let tx := (w.1,w.2.1)
  entropyVolatility d M w*(2*p.rootPriceDerivative w-(S tx+(mLog tx-n tx))*p.root w)

def entropyFactorField (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  2*(d w.1).eta w.2.2*p.rootFactorDerivative w

def entropyPriceSource (d : ℝ → PeriodicLSVCoefficients) (M S n : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let tx := (w.1,w.2.1)
  let σ := entropyVolatility d M w
  let L := partialX (d w.1).V w.2/(d w.1).V w.2
  let V := (d w.1).V w.2/M tx
  p.root w*(-(d w.1).entropyMixedSource w.2-σ*(L-n tx)/2+σ*entropyScalar d S tx*(V⁻¹-1)/2)

def entropyFactorSource (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  p.root w*((d w.1).b w.2.2/(d w.1).eta w.2.2-deriv (d w.1).eta w.2.2)

/-- The weighted fields represent both original divergence currents
also at zeros of the weak density. -/
theorem entropyFields_eq_currents (d : ℝ → PeriodicLSVCoefficients) (M S mLog n : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) (hM : 0 < M (w.1,w.2.1)) (hp : 0 ≤ p.density w) :
    let tx := (w.1,w.2.1)
    let σ := entropyVolatility d M w
    let A := p.entropyPriceField d M S mLog n w
    let B := p.entropyFactorField d w
    let F := p.entropyPriceSource d M S n w
    let Z := p.entropyFactorSource d w
    p.priceCurrent d M mLog w = p.root w*(σ*(A/2+(d w.1).rho w.2*B-F)+
      p.root w*(d w.1).a w.2.1*entropyScalar d S tx/2) ∧
    p.factorCurrent d w = p.root w*((d w.1).eta w.2.2*(B/2-Z)) := by
  intro tx σ A B F Z
  let D := d w.1
  let V := D.V w.2/M tx
  let ax := deriv D.a w.2.1/D.a w.2.1
  let L := partialX D.V w.2/D.V w.2
  have hV : 0 < V := div_pos (D.pV _) hM
  have hσ : σ^2=D.a w.2.1*V := Real.sq_sqrt (mul_pos (D.pa _) hV).le
  have hr : (p.root w)^2=p.density w := Real.sq_sqrt hp
  have hσ' : σ=Real.sqrt (D.a w.2.1*D.V w.2)/Real.sqrt (M tx) := by
    change Real.sqrt (D.a w.2.1*(D.V w.2/M tx)) = _
    rw [← mul_div_assoc,Real.sqrt_div (mul_pos (D.pa _) (D.pV _)).le]
  have h := conditional_entropy_currents_weighted (p.root w) (p.rootPriceDerivative w)
    (p.rootFactorDerivative w) σ (D.eta w.2.2) (D.rho w.2) (D.a w.2.1) V (S tx)
    ax L (n tx) (mLog tx) (D.entropyMixedSource w.2) (D.b w.2.2) (deriv D.eta w.2.2)
    hσ hV.ne' (D.peta _).ne'
  change p.root w*(σ*(A/2+D.rho w.2*B-F)+p.root w*D.a w.2.1*entropyScalar d S tx/2) = _ ∧
    p.root w*(D.eta w.2.2*(B/2-Z)) = _ at h
  rw [h.1,h.2,hr]
  constructor
  · unfold priceCurrent priceFluxDerivative priceFlux mixedFluxDerivative priceDerivative factorDerivative
    dsimp only
    rw [PeriodicLSVCoefficients.partialX_priceKernel,PeriodicLSVCoefficients.partialY_mixedKernel]
    change _ = σ^2*(2*p.root w*p.rootPriceDerivative w)/2+
      σ^2*(ax+L+1-mLog tx)*p.density w/2+
      D.rho w.2*D.eta w.2.2*σ*(2*p.root w*p.rootFactorDerivative w)+
      σ*D.entropyMixedSource w.2*p.density w
    rw [hσ,hσ']
    unfold V ax L PeriodicLSVCoefficients.classicalMixedKernel
    ring
  · unfold factorCurrent factorFluxDerivative driftFlux factorDerivative
    dsimp only
    rw [PeriodicLSVCoefficients.partialY_factorKernel]
    ring

/-- Subtracting the classical logarithmic test gives the two relative
current terms and the scalar correction. The relative scores in this
identity are square-root weighted. -/
theorem entropyFields_relative_pairing (d : ℝ → PeriodicLSVCoefficients) (M S mLog n : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) (hM : 0 < M (w.1,w.2.1)) (hp : 0 ≤ p.density w)
    (fx gy j₂ k₂ : ℝ) :
    let tx := (w.1,w.2.1)
    let σ := entropyVolatility d M w
    let r := p.root w
    let ρ := (d w.1).rho w.2
    let η := (d w.1).eta w.2.2
    let c := entropyScalar d S tx
    let m := mLog tx-n tx
    let A := p.entropyPriceField d M S mLog n w
    let B := p.entropyFactorField d w
    let F := p.entropyPriceSource d M S n w
    let Z := p.entropyFactorSource d w
    let H := 2*p.rootPriceDerivative w-r*fx
    let G := 2*p.rootFactorDerivative w-r*gy
    let J := σ*(A/2+ρ*B-F)+r*(d w.1).a w.2.1*c/2
    let K := η*(B/2-Z)
    (-(A^2+2*ρ*A*B+B^2)/2+A*F+B*Z+
      p.priceCurrent d M mLog w*(fx-S tx)+p.factorCurrent d w*gy+r*(H*j₂+G*k₂) =
      -(J-r*j₂)*H-(K-r*k₂)*G+
        m*p.priceCurrent d M mLog w+(d w.1).a w.2.1*c/2*(r*(A/σ))) := by
  intro tx σ r ρ η c m A B F Z H G J K
  have hσ : σ ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos ((d w.1).pa _) (div_pos ((d w.1).pV _) hM))).ne'
  have hη : η ≠ 0 := ((d w.1).peta _).ne'
  have hA : A/σ = 2*p.rootPriceDerivative w-(S tx+m)*r :=
    mul_div_cancel_left₀ _ hσ
  have hB : B/η = 2*p.rootFactorDerivative w := by
    change 2*η*p.rootFactorDerivative w/η = _
    field_simp [hη]
  have hH : A/σ+m*r-r*(fx-S tx)=H := by rw [hA]; unfold H; ring
  have hG : B/η-r*gy=G := by rw [hB]
  have h := relative_entropy_weighted_pairing r σ η ρ ((d w.1).a w.2.1) c m A B F Z
    (fx-S tx) gy j₂ k₂ hσ hη
  change -(A^2+2*ρ*A*B+B^2)/2+A*F+B*Z+r*(J*(fx-S tx)+K*gy)+
    r*((A/σ+m*r-r*(fx-S tx))*j₂+(B/η-r*gy)*k₂) =
      -(J-r*j₂)*(A/σ+m*r-r*(fx-S tx))-(K-r*k₂)*(B/η-r*gy)+
        m*r*J+(d w.1).a w.2.1*c*r*(A/σ)/2 at h
  rw [hH,hG] at h
  obtain ⟨hj,hk⟩ := p.entropyFields_eq_currents d M S mLog n w hM hp
  change p.priceCurrent d M mLog w=r*J at hj
  change p.factorCurrent d w=r*K at hk
  rw [hj,hk]
  linear_combination h

end LSV.PeriodicFisherDensity
