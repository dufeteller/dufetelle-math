/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Rectangle
import LSV.StrongExistence.Proposition157PeriodicFlux

/-! Energy from the periodic weak divergence equation with zero initial trace.
All spatial tests are in physical price and factor coordinates. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
namespace LSV.CommonMarginal

def priceTestDerivative (φ : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := deriv (fun x => φ (x,z.2)) z.1
def factorTestDerivative (φ : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := deriv (fun y => φ (z.1,y)) z.2

def IsPeriodicTest (Lx Ly : ℝ) (φ : ℝ × ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ y, Function.Periodic (fun x => φ (x,y)) Lx) ∧
    ∀ x, Function.Periodic (fun y => φ (x,y)) Ly

def testPair {Lx Ly : ℝ} (φ : ℝ × ℝ → ℂ) (u : RectangleState Lx Ly) : ℂ :=
  ∫ w, conj (φ w)*u w ∂(cellMeasure Lx).prod (cellMeasure Ly)

def character (Lx Ly : ℝ) (n : Fin 2 → ℤ) (w : ℝ × ℝ) :=
  UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly w)

theorem character_test {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (n : Fin 2 → ℤ) :
    IsPeriodicTest Lx Ly (character Lx Ly n) := by
  have hc := realFourier_cos_periodic Lx Ly hx hy (n 0) (n 1)
  have hs := realFourier_sin_periodic Lx Ly hx hy (n 0) (n 1)
  refine ⟨?_, ?_, ?_⟩
  · have h : character Lx Ly n = fun w => Complex.exp ((realFourierPhase Lx Ly (n 0) (n 1) w : ℂ)*Complex.I) :=
      funext (mFourier_normalizedTorusPoint Lx Ly n)
    rw [h]
    exact ((Complex.ofRealCLM.contDiff.comp (realFourierPhase_smooth ..)).mul contDiff_const).cexp
  · intro y x
    apply Complex.ext
    · simpa [character,mFourier_normalized_real,realFourierMode] using hc.1 y x
    · simpa [character,mFourier_normalized_imag,realFourierMode] using hs.1 y x
  · intro x y
    apply Complex.ext
    · simpa [character,mFourier_normalized_real,realFourierMode] using hc.2 x y
    · simpa [character,mFourier_normalized_imag,realFourierMode] using hs.2 x y

/-- The spatial derivatives of the normalized physical characters. -/
theorem character_derivatives {Lx Ly : ℝ} (k : Fin 2 → ℤ) (z : ℝ × ℝ) :
    let φ := character Lx Ly k
    let l := (2*Real.pi)*(k 0:ℝ)/Lx
    let m := (2*Real.pi)*(k 1:ℝ)/Ly
    priceTestDerivative φ z = (l:ℂ)*Complex.I*φ z ∧
      factorTestDerivative φ z = (m:ℂ)*Complex.I*φ z := by
  intro φ l m
  have hpx (z : ℝ × ℝ) : HasDerivAt (fun x => realFourierPhase Lx Ly (k 0) (k 1) (x,z.2)) l z.1 := by
    have hh := ((((hasDerivAt_id z.1).const_mul ((k 0):ℝ)).div_const Lx).add
      (hasDerivAt_const z.1 (((k 1):ℝ)*z.2/Ly))).const_mul (2*Real.pi)
    change HasDerivAt (fun x => realFourierPhase Lx Ly (k 0) (k 1) (x,z.2))
      ((2*Real.pi)*((k 0:ℝ)*1/Lx+0)) z.1 at hh
    convert hh using 1
    dsimp only [l]; ring
  have hd (θ : ℝ → ℝ) (w v : ℝ) (hh : HasDerivAt θ v w) :
      deriv (fun x => Complex.exp ((θ x:ℂ)*Complex.I)) w =
        ((v:ℂ)*Complex.I)*Complex.exp ((θ w:ℂ)*Complex.I) := by
    simpa only [mul_comm] using ((hh.ofReal_comp.mul_const Complex.I).cexp).deriv
  have hφ (z) : φ z = Complex.exp ((realFourierPhase Lx Ly (k 0) (k 1) z:ℂ)*Complex.I) :=
    mFourier_normalizedTorusPoint Lx Ly k z
  have hx (z) : priceTestDerivative φ z = (l:ℂ)*Complex.I*φ z := by
    simp only [priceTestDerivative,hφ]
    exact hd _ _ _ (hpx z)
  have hy (z) : factorTestDerivative φ z = (m:ℂ)*Complex.I*φ z := by
    simp only [factorTestDerivative,hφ]
    exact hd _ _ _ (realFourierPhase_y_derivative Lx Ly (k 0) (k 1) z.1 z.2)
  exact ⟨hx z,hy z⟩

theorem character_pair_derivatives {Lx Ly : ℝ} (k : Fin 2 → ℤ)
    (u : RectangleState Lx Ly) :
    let φ := character Lx Ly k
    let l := (2*Real.pi)*(k 0:ℝ)/Lx
    let m := (2*Real.pi)*(k 1:ℝ)/Ly
    testPair (priceTestDerivative φ) u = -(l:ℂ)*Complex.I*testPair φ u ∧
      testPair (factorTestDerivative φ) u = -(m:ℂ)*Complex.I*testPair φ u := by
  intro φ l m
  have pair_eq (ψ : ℝ × ℝ → ℂ) (c : ℝ) (he : ∀ z, ψ z = (c:ℂ)*Complex.I*φ z) :
      testPair ψ u = -(c:ℂ)*Complex.I*testPair φ u := by
    unfold testPair
    have eq (z : ℝ × ℝ) : conj (ψ z)*u z = (-(c:ℂ)*Complex.I)*(conj (φ z)*u z) := by
      rw [he,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring
    simp_rw [eq]
    rw [integral_const_mul]
  exact ⟨pair_eq _ _ (fun z => (character_derivatives k z).1),
    pair_eq _ _ (fun z => (character_derivatives k z).2)⟩

/-- Weak form of (15.25) against smooth periodic tests, with the zero initial
trace carried by the continuous representative of each scalar moment. -/
def HasZeroTraceDivergence {Lx Ly : ℝ} (T : ℝ) (u J K : ℝ → RectangleState Lx Ly) : Prop :=
  ∀ φ, IsPeriodicTest Lx Ly φ →
    ∃ z : ℝ → ℂ, ContinuousOn z (Icc 0 T) ∧ z 0 = 0 ∧
      (∀ᵐ t ∂activeTimeMeasure T, testPair φ (u t) = z t) ∧
      ∀ A : ℂ →L[ℝ] ℝ, ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
        -(∫ t, A (z t)*deriv (β : ℝ → ℝ) t) =
          ∫ t, A (-(testPair (priceTestDerivative φ) (J t)+testPair (factorTestDerivative φ) (K t))/2)*β t

/-- The energy pairing and zero trace follow from the first-order distributional
equation and the spatial weak gradients on the rectangle. -/
theorem rectangle_divergence_energy {T Lx Ly : ℝ} (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (u X Y J K : ℝ → RectangleState Lx Ly)
    (hX : MemLp X 2 (activeTimeMeasure T)) (hY : MemLp Y 2 (activeTimeMeasure T))
    (hJ : MemLp J 2 (activeTimeMeasure T)) (hK : MemLp K 2 (activeTimeMeasure T))
    (hgrad : ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (u t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (u t))
    (heq : HasZeroTraceDivergence T u J K) :
    let V := fun t => -((⟪X t,J t⟫_ℂ).re+(⟪Y t,K t⟫_ℂ).re)
    let E := fun t => ∫ s in 0..t, V s
    AbsolutelyContinuousOnInterval E 0 T ∧ E 0 = 0 ∧
      (∀ᵐ t ∂activeTimeMeasure T, ‖u t‖^2 = E t) ∧ ∀ᵐ t ∂activeTimeMeasure T, deriv E t = V t := by
  let b := rectangleFourierBasis hx hy
  let l := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 0:ℝ)/Lx
  let m := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 1:ℝ)/Ly
  have coeff (n : Fin 2 → ℤ) (f : RectangleState Lx Ly) :
      ⟪b n,f⟫_ℂ = testPair (character Lx Ly n) f := rectangle_fourier_coefficient hx hy n f
  apply energy_from_fourier_modes b hT.le u X Y J K l m hX hY hJ hK
  · intro n
    filter_upwards [hgrad _ (character_test hx hy n)] with t ht
    simp only [coeff]
    rw [ht.1,ht.2,(character_pair_derivatives n (u t)).1,(character_pair_derivatives n (u t)).2]
    simp only [neg_mul,neg_neg,l,m,and_self]
  · intro n
    let d := fun t => ((l n:ℂ)*Complex.I*⟪b n,J t⟫_ℂ + (m n:ℂ)*Complex.I*⟪b n,K t⟫_ℂ)/2
    have hd : IntervalIntegrable d volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact ((((hJ.const_inner (b n)).integrable (by norm_num)).const_mul _).add
        (((hK.const_inner (b n)).integrable (by norm_num)).const_mul _) ) |>.div_const _
    obtain ⟨z,hz,h₀,he,hw⟩ := heq _ (character_test hx hy n)
    have hmatch (t : ℝ) :
        -(testPair (priceTestDerivative (character Lx Ly n)) (J t)+
          testPair (factorTestDerivative (character Lx Ly n)) (K t))/2 = d t := by
      rw [(character_pair_derivatives n (J t)).1,(character_pair_derivatives n (K t)).2]
      simp only [d,coeff,l,m,neg_mul]
      ring
    simp_rw [hmatch] at hw
    have h := primitive_of_distributional_mode hT z d hz h₀ hd hw
    filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t he ht
    exact (coeff n _).trans (he.trans (h t ⟨ht.1.le,ht.2⟩))


/-- The periodic divergence test with a prescribed initial
Hilbert-space value. -/
def HasTraceDivergence {Lx Ly : ℝ} (T : ℝ) (u J K : ℝ → RectangleState Lx Ly)
    (u₀ : RectangleState Lx Ly) : Prop :=
  ∀ φ, IsPeriodicTest Lx Ly φ →
    ∃ z : ℝ → ℂ, ContinuousOn z (Icc 0 T) ∧ z 0=testPair φ u₀ ∧
      (∀ᵐ t ∂activeTimeMeasure T, testPair φ (u t)=z t) ∧
      ∀ A : ℂ →L[ℝ] ℝ, ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
        -(∫ t, A (z t)*deriv (β : ℝ → ℝ) t)=
          ∫ t, A (-(testPair (priceTestDerivative φ) (J t)+testPair (factorTestDerivative φ) (K t))/2)*β t

/-- The modal weak equation determines its primitive with its own
initial Fourier coefficient. -/
theorem rectangle_divergence_mode_primitive {T Lx Ly : ℝ} (hT : 0 < T)
    (hx : 0 < Lx) (hy : 0 < Ly) (u J K : ℝ → RectangleState Lx Ly)
    (u₀ : RectangleState Lx Ly)
    (hJ : MemLp J 2 (activeTimeMeasure T)) (hK : MemLp K 2 (activeTimeMeasure T))
    (heq : HasTraceDivergence T u J K u₀) (n : Fin 2 → ℤ) :
    let b := rectangleFourierBasis hx hy
    let l := (2*Real.pi)*(n 0:ℝ)/Lx
    let m := (2*Real.pi)*(n 1:ℝ)/Ly
    let d := fun t => ((l:ℂ)*Complex.I*⟪b n,J t⟫_ℂ + (m:ℂ)*Complex.I*⟪b n,K t⟫_ℂ)/2
    IntervalIntegrable d volume 0 T ∧
    ∀ᵐ t ∂activeTimeMeasure T, ⟪b n,u t⟫_ℂ = ⟪b n,u₀⟫_ℂ + ∫ s in 0..t, d s := by
  intro b l m d
  have coeff (f : RectangleState Lx Ly) :
      ⟪b n,f⟫_ℂ = testPair (character Lx Ly n) f := rectangle_fourier_coefficient hx hy n f
  have hd : IntervalIntegrable d volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact ((((hJ.const_inner (b n)).integrable (by norm_num)).const_mul _).add
      (((hK.const_inner (b n)).integrable (by norm_num)).const_mul _) ) |>.div_const _
  obtain ⟨z,hz,h₀,he,hw⟩ := heq _ (character_test hx hy n)
  have hmatch (t : ℝ) :
      -(testPair (priceTestDerivative (character Lx Ly n)) (J t)+
        testPair (factorTestDerivative (character Lx Ly n)) (K t))/2 = d t := by
    rw [(character_pair_derivatives n (J t)).1,(character_pair_derivatives n (K t)).2]
    simp only [d,coeff,l,m,neg_mul]
    ring
  simp_rw [hmatch] at hw
  have h := primitive_of_distributional_mode_from_initial hT z d hz hd hw
  refine ⟨hd,?_⟩
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t he ht
  rw [coeff (u t),he,h t ⟨ht.1.le,ht.2⟩,h₀,← coeff u₀]

/-- Continuity in (L^2) and its original trace follow from the
periodic energy data with a general initial (L^2) element. -/
theorem rectangle_continuous_representative {T Lx Ly : ℝ} (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (u X Y J K : ℝ → RectangleState Lx Ly) (u₀ : RectangleState Lx Ly)
    (hX : MemLp X 2 (activeTimeMeasure T)) (hY : MemLp Y 2 (activeTimeMeasure T))
    (hJ : MemLp J 2 (activeTimeMeasure T)) (hK : MemLp K 2 (activeTimeMeasure T))
    (hgrad : ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (u t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (u t))
    (heq : HasTraceDivergence T u J K u₀) :
    ∃ U : ℝ → RectangleState Lx Ly, ContinuousOn U (Icc 0 T) ∧ U 0=u₀ ∧ U=ᵐ[activeTimeMeasure T] u := by
  let b := rectangleFourierBasis hx hy
  let l := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 0:ℝ)/Lx
  let m := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 1:ℝ)/Ly
  have coeff (n : Fin 2 → ℤ) (f : RectangleState Lx Ly) :
      ⟪b n,f⟫_ℂ = testPair (character Lx Ly n) f := rectangle_fourier_coefficient hx hy n f
  apply continuous_representative_from_fourier_modes b hT.le u X Y J K u₀ l m hX hY hJ hK
  · intro n
    filter_upwards [hgrad _ (character_test hx hy n)] with t ht
    simp only [coeff]
    rw [ht.1,ht.2,(character_pair_derivatives n (u t)).1,(character_pair_derivatives n (u t)).2]
    simp only [neg_mul,neg_neg,l,m,and_self]
  · intro n
    exact (rectangle_divergence_mode_primitive hT hx hy u J K u₀ hJ hK heq n).2


/-- Identification of a spatial L² element by its real factor fibres. -/
def HasRealFibres {Lx Ly : ℝ} (z : RectangleState Lx Ly) (f : ℝ → Fibre Ly) : Prop :=
  ∀ᵐ x ∂volume.restrict (Icc 0 Lx), ∀ᵐ y ∂fibreMeasure Ly, z (x,y) = ((f x) y : ℂ)

/-- Fubini with the exact normalizing area; this is the bridge from the
two-dimensional energy to the fibre coercivity in Lemma 15.6. -/
theorem real_fibre_pairing {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (z w : RectangleState Lx Ly) (f g : ℝ → Fibre Ly) (hz : HasRealFibres z f) (hw : HasRealFibres w g) :
    IntegrableOn (fun x => ⟪f x,g x⟫_ℝ) (Icc 0 Lx) ∧
      (⟪z,w⟫_ℂ).re = (Lx⁻¹*Ly⁻¹) * ∫ x in Icc 0 Lx, ⟪f x,g x⟫_ℝ := by
  let c := ENNReal.ofReal Lx⁻¹ * ENNReal.ofReal Ly⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let A := fun x => ⟪z x,w x⟫_ℂ
  have hi : Integrable A ((cellMeasure Lx).prod (cellMeasure Ly)) := L2.integrable_inner (𝕜 := ℂ) z w
  rw [normalized_rectangle_measure] at hi
  have hi' := (integrable_smul_measure hc (by dsimp [c]; finiteness)).mp hi
  have he : (fun x => ∫ y in Icc 0 Ly, RCLike.re (A (x,y))) =ᵐ[volume.restrict (Icc 0 Lx)]
      fun x => ⟪f x,g x⟫_ℝ := by
    filter_upwards [hz,hw] with x hz hw
    rw [L2.inner_def]
    change (∫ y in Icc 0 Ly, _) = ∫ y in Ioc 0 Ly, _
    rw [integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hz,hw] with y hz hw
    dsimp only [A]
    simp only [hz,hw,RCLike.inner_apply',Complex.conj_ofReal,← Complex.ofReal_mul]
    rfl
  refine ⟨hi'.re.integral_prod_left.congr he, ?_⟩
  rw [L2.inner_def,← RCLike.re_eq_complex_re,← integral_re (L2.integrable_inner (𝕜 := ℂ) z w)]
  change (∫ x, RCLike.re (A x) ∂(cellMeasure Lx).prod (cellMeasure Ly)) = _
  rw [normalized_rectangle_measure,integral_smul_measure,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hx).le,ENNReal.toReal_ofReal (inv_pos.mpr hy).le,smul_eq_mul]
  congr 1
  rw [rectangleMeasure,integral_prod _ hi'.re]
  exact integral_congr_ae he



/-- Energy estimate (15.26) and vanishing of the density difference from (15.25).
The five identifications in hrep tie the fibre currents to the same fields that
occur in the tested equation. No energy inequality or time regularity of u is assumed. -/
theorem uniqueness_of_calibrated_divergence {T Lx Ly δ P q₀ a₀ A A₁ B s₀ D : ℝ}
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hq₀ : 0 < q₀) (ha₀ : 0 < a₀) (hs₀ : 0 < s₀)
    (hc : 0 < (1-δ)/(1+δ)-(1+δ)*δ*P*Real.sqrt Ly/(1-δ)^2)
    (u X Y J K : ℝ → RectangleState Lx Ly)
    (v s d : ℝ → Shape Ly) (q Q a a₁ : ℝ → ℝ → ℝ) (π₁ π₂ Xf Yf Z : ℝ → ℝ → Fibre Ly)
    (g : ℝ → ℝ) (hg : MemLp g 2 (activeTimeMeasure T))
    (hX : MemLp X 2 (activeTimeMeasure T)) (hY : MemLp Y 2 (activeTimeMeasure T))
    (hJ : MemLp J 2 (activeTimeMeasure T)) (hK : MemLp K 2 (activeTimeMeasure T))
    (hcoeff : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂fibreMeasure Ly,
      v t y ∈ Icc (1-δ) (1+δ) ∧ s₀ ≤ s t y ∧ |d t y| ≤ D)
    (hsection : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
      q₀ ≤ q t x ∧ |Q t x/q t x| ≤ B ∧ a₀ ≤ a t x ∧ |a t x| ≤ A ∧ |a₁ t x| ≤ A₁ ∧
      IsDensity (π₁ t x) ∧ IsDensity (π₂ t x) ∧ ‖π₁ t x‖ ≤ P ∧ ‖π₂ t x‖ ≤ P ∧
      (∫ y, (Xf t x) y ∂fibreMeasure Ly) = 0 ∧ ‖Z t x‖ ≤ g t)
    (hrep : ∀ᵐ t ∂activeTimeMeasure T,
      let U := fun x => q t x • π₁ t x - q t x • π₂ t x
      HasRealFibres (u t) U ∧ HasRealFibres (X t) (Xf t) ∧ HasRealFibres (Y t) (Yf t) ∧
      HasRealFibres (J t) (fun x => priceCurrent (v t) (q t x) (Q t x) (a t x) (a₁ t x)
        (π₁ t x) (π₂ t x) (Xf t x) (Z t x)) ∧
      HasRealFibres (K t) (fun x => varianceMul (s t) (Yf t x) + varianceMul (d t) (U x)))
    (hgrad : ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (u t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (u t))
    (heq : HasZeroTraceDivergence T u J K) :
    ∃ (E : ℝ → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧ AbsolutelyContinuousOnInterval E 0 T ∧
      (∀ᵐ t ∂activeTimeMeasure T, E t = ‖u t‖^2 ∧
        deriv E t + c*(‖X t‖^2+‖Y t‖^2) ≤ C*(1+(g t)^2)*E t) ∧
      (∀ t ∈ Icc 0 T, E t = 0) ∧ ∀ᵐ t ∂activeTimeMeasure T, u t = 0 := by
  let V := fun t => -((⟪X t,J t⟫_ℂ).re+(⟪Y t,K t⟫_ℂ).re)
  let E := fun t => ∫ s in 0..t, V s
  obtain ⟨hac,h₀,he,hd⟩ := rectangle_divergence_energy hT hx hy u X Y J K hX hY hJ hK hgrad heq
  change AbsolutelyContinuousOnInterval E 0 T at hac
  obtain ⟨c,C,hc₁,hC,hbound⟩ := calibrated_dissipation_bound (A := A) (A₁ := A₁) (B := B) (D := D)
    hy hδ hδ₁ hq₀ ha₀ hs₀ hc
  have hnorm (z : RectangleState Lx Ly) (f : ℝ → Fibre Ly) (hr : HasRealFibres z f) :
      IntegrableOn (fun x => ‖f x‖^2) (Icc 0 Lx) ∧
      ‖z‖^2 = (Lx⁻¹*Ly⁻¹)*(∫ x in Icc 0 Lx, ‖f x‖^2) := by
    simpa only [real_inner_self_eq_norm_sq,← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]
      using real_fibre_pairing hx hy z z f f hr hr
  have hest : ∀ᵐ t ∂activeTimeMeasure T,
      deriv E t + c*(‖X t‖^2+‖Y t‖^2) ≤ C*(1+(g t)^2)*E t := by
    filter_upwards [hd,he,hrep,hsection,hcoeff] with t hd he hr hsec hco
    obtain ⟨hu,hx',hy',hj,hk⟩ := hr
    obtain ⟨iu,eu⟩ := hnorm _ _ hu
    obtain ⟨ix,ex⟩ := hnorm _ _ hx'
    obtain ⟨iy,ey⟩ := hnorm _ _ hy'
    obtain ⟨ij,ej⟩ := real_fibre_pairing hx hy _ _ _ _ hx' hj
    obtain ⟨ik,ek⟩ := real_fibre_pairing hx hy _ _ _ _ hy' hk
    have hh := hbound (volume.restrict (Icc 0 Lx)) (v t) (s t) (d t)
      (hco.mono (fun _ h => h.1)) (hco.mono (fun _ h => h.2.1)) (hco.mono (fun _ h => h.2.2))
      (q t) (Q t) (a t) (a₁ t) (π₁ t) (π₂ t) (Xf t) (Yf t) (Z t) (g t) hsec
      iu ix iy (ij.add ik)
    rw [integral_add ij ik] at hh
    change deriv E t = V t at hd
    change ‖u t‖^2 = E t at he
    rw [hd,← he,eu,ex,ey]
    dsimp only [V]
    rw [ej,ek]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (inv_nonneg.mpr hx.le) (inv_nonneg.mpr hy.le))]
  have hn := continuous_interval_nonnegative_of_ae E T hT
    (by simpa only [uIcc_of_le hT.le] using hac.continuousOn) (by
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [he] with t ht
      change ‖u t‖^2 = E t at ht
      rw [← ht]; exact sq_nonneg _)
  have hz := zero_energy_of_1526 hT.le hc₁.le E (fun t => ‖X t‖^2 + ‖Y t‖^2) g hac hg h₀ hn
    (ae_of_all _ (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))) hest
  refine ⟨E,c,C,hc₁,hC,hac,(he.mono (fun _ h => h.symm)).and hest,hz,?_⟩
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t ht hm
  have hh : ‖u t‖^2 = 0 := ht.trans (hz t ⟨hm.1.le,hm.2⟩)
  simpa using hh

end LSV.CommonMarginal
