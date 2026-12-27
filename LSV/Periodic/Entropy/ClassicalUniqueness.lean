/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCylinderRegularity
import LSV.StrongExistence.ClassicalRelativeEntropyRate

/-! Classical periodic relative-entropy uniqueness for the calibrated
forward equation. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₁ p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The relative entropy on the full spatial cell at a given time. -/
def relativeEntropy (t : ℝ) : ℝ :=
  ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p₂.density (t,z)) ∂rectangleMeasure Lx Ly

/-- At each time the two densities with equal price marginal form the
spatial comparison pair of the classical entropy argument. -/
def relativePair {t : ℝ} (ht : t ∈ Icc 0 T) (hX : (d t).Lx=Lx) (hY : (d t).Ly=Ly)
    (hq : ∀ x, p₁.price (t,x)=p₂.price (t,x)) : ClassicalRelativePair (d t) where
  p₁ z := p₁.density (t,z)
  p₂ z := p₂.density (t,z)
  c₁ := p₁.spatial_regular t ht
  c₂ := p₂.spatial_regular t ht
  h₁ := p₁.positive t ht
  h₂ := p₂.positive t ht
  per₁ := by rw [hX,hY]; exact p₁.periodic t ht
  per₂ := by rw [hX,hY]; exact p₂.periodic t ht
  common := by rw [hY]; exact funext hq

theorem relativeEntropy_eq_pair {t : ℝ} (ht : t ∈ Icc 0 T)
    (hX : (d t).Lx=Lx) (hY : (d t).Ly=Ly)
    (hq : ∀ x, p₁.price (t,x)=p₂.price (t,x)) :
    p₁.relativeEntropy p₂ t=(p₁.relativePair p₂ ht hX hY hq).entropy := by
  let s := p₁.relativePair p₂ ht hX hY hq
  have hc : Continuous (fun z => s.p₁ z*Real.log (s.p₁ z/s.p₂ z)) :=
    s.c₁.continuous.mul ((s.c₁.continuous.div s.c₂.continuous (fun z => (s.h₂ z).ne')).log
      (fun z => (div_pos (s.h₁ z) (s.h₂ z)).ne'))
  unfold ClassicalRelativePair.entropy
  rw [rectIntegral_eq_product_integral _ _ (fun z => s.p₁ z*Real.log (s.p₁ z/s.p₂ z)) hc, hX,hY]
  rfl

theorem continuousOn_relativeEntropy (hT : 0 ≤ T) (hX : 0 ≤ Lx) (hY : 0 ≤ Ly) :
    ContinuousOn (p₁.relativeEntropy p₂) (Icc 0 T) := by
  let F := fun w => p₁.density w*Real.log (p₁.density w/p₂.density w)
  have hc : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    p₁.continuous_density.mul ((p₁.continuous_density.div p₂.continuous_density
      (fun z hz => (p₂.positive z.1 hz.1 z.2).ne')).log
        (fun z hz => (div_pos (p₁.positive z.1 hz.1 z.2) (p₂.positive z.1 hz.1 z.2)).ne'))
  have h := continuousOn_integral_price_interval T Lx hT hX
    (fun tx => marginal Ly (fun z => F (tx.1,z)) tx.2) (continuousOn_marginal_cylinder hT hX hY F hc)
  apply h.congr
  intro t ht
  have hcont : Continuous (fun z => F (t,z)) := by
    have cp₁ := (p₁.spatial_regular t ht).continuous
    have cp₂ := (p₂.spatial_regular t ht).continuous
    exact cp₁.mul ((cp₁.div cp₂ (fun z => (p₂.positive t ht z).ne')).log
      (fun z => (div_pos (p₁.positive t ht z) (p₂.positive t ht z)).ne'))
  exact (rectIntegral_eq_product_integral Lx Ly (fun z => F (t,z)) hcont).symm

theorem relativeEntropy_hasDerivAt {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hX : (d t).Lx=Lx) (hY : (d t).Ly=Ly)
    (hq : ∀ x, p₁.price (t,x)=p₂.price (t,x)) :
    HasDerivAt (p₁.relativeEntropy p₂)
      (p₁.relativePair p₂ (Ioo_subset_Icc_self ht) hX hY hq).entropyRate t := by
  let s := p₁.relativePair p₂ (Ioo_subset_Icc_self ht) hX hY hq
  obtain ⟨l,hl₀,hlt⟩ := exists_between ht.1
  obtain ⟨r,htr,hrT⟩ := exists_between ht.2
  have sub : Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) ⊆ Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) :=
    fun z hz => ⟨⟨hl₀.le.trans hz.1.1,hz.1.2.trans hrT.le⟩,hz.2⟩
  have htI : ∀ u ∈ Icc l r, u ∈ Ioo 0 T := fun _ hu => ⟨hl₀.trans_le hu.1,hu.2.trans_lt hrT⟩
  have h := relative_entropy_classical_time_derivative p₁.density p₂.density
    p₁.temporalDerivative p₂.temporalDerivative hlt htr
    (p₁.continuous_density.mono sub) (p₂.continuous_density.mono sub)
    (p₁.continuous_temporalDerivative.mono sub) (p₂.continuous_temporalDerivative.mono sub)
    (fun z hz => p₁.positive z.1 (sub hz).1 z.2) (fun z hz => p₂.positive z.1 (sub hz).1 z.2)
    (fun u hu z hz => p₁.time_derivative u (htI u hu) z hz)
    (fun u hu z hz => p₂.time_derivative u (htI u hu) z hz)
  apply h.congr_deriv
  calc
    _ = ∫ z, (d t).classicalForward s.p₁ z*(1+Real.log (s.p₁ z/s.p₂ z))-
      s.p₁ z/s.p₂ z*(d t).classicalForward s.p₂ z ∂rectangleMeasure Lx Ly := by
        apply integral_congr_ae
        filter_upwards [rectangleMeasure_ae_mem Lx Ly] with z hz
        rw [p₁.forward t ht z hz,p₂.forward t ht z hz]
        rfl
    _ = _ := by
      have hh := s.entropyRate_eq_forward
      rw [hX,hY] at hh
      exact hh

/-- Relative-entropy uniqueness on a compact periodic cylinder with
uniform bounds on the classical comparison fields. These bounds are
obtained by compactness from the smooth coefficients and classical density. -/
theorem eq_of_comparison_bounds (hT : 0 < T) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    {a₀ a₁ m V ρstar B : ℝ} (ha₀ : 0 < a₀) (hm : 0 < m) (hρstar : ρstar < 1)
    (hB : 1 ≤ B)
    (ha : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, (d t).a x ∈ Icc a₀ a₁)
    (hv : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, (d t).V z ∈ Icc m V)
    (hρ : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |(d t).rho z| ≤ ρstar)
    (hf : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      |partialX (fun w => p₂.density (t,w)) z/p₂.density (t,z)| ≤ B)
    (hl : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |partialX (d t).V z/(d t).V z| ≤ B)
    (hax : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, |deriv (d t).a x/(d t).a x| ≤ B)
    (hJ : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      |partialY (d t).classicalMixedKernel z+(d t).classicalMixedKernel z*
        (partialY (fun w => p₂.density (t,w)) z/p₂.density (t,z))| ≤ B)
    (h₀ : ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, p₁.density (0,z)=p₂.density (0,z)) :
    ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, p₁.density (t,z)=p₂.density (t,z) := by
  let D := 6+|a₁|+|2*V/m|+Real.sqrt (V/m)+|V/(2*m*Real.sqrt m)|+|(Real.sqrt m)⁻¹|
  let K := (D^2/2+D^3/2+D)*(1+D)+D*(1+2*D)
  let α := 1-ρstar
  let C := 2*(K+K^2/(α*a₀))*(2*B)^2
  have ha₁ : 0 < a₁ := by
    have hb := ha 0 ⟨le_rfl,hT.le⟩ 0 ⟨le_rfl,hLx.le⟩
    exact ha₀.trans_le (hb.1.trans hb.2)
  have hB₀ : 0 ≤ B := by linarith
  have hW (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) (hx : x ∈ Icc 0 Lx) :
      |deriv (d t).a x+(d t).a x| ≤ B*a₁+a₁ := by
    have htc := Ioo_subset_Icc_self ht
    have hpos := (d t).pa x
    have hh := hax t htc x hx
    rw [abs_div,abs_of_pos hpos] at hh
    exact (abs_add_le _ _).trans (add_le_add
      (((div_le_iff₀ hpos).mp hh).trans (mul_le_mul_of_nonneg_left (ha t htc x hx).2 hB₀))
      (by rw [abs_of_pos hpos]; exact (ha t htc x hx).2))
  have hq := p₁.same_price p₂ hT hLx hLy perX perY ha₀
    (add_nonneg (mul_nonneg hB₀ ha₁.le) ha₁.le)
    (fun t ht x hx => (ha t (Ioo_subset_Icc_self ht) x hx).1) hW h₀
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ p₁.relativeEntropy p₂ t := by
    rw [p₁.relativeEntropy_eq_pair p₂ ht (perX t ht) (perY t ht) (hq t ht)]
    exact ClassicalRelativePair.entropy_nonnegative _
  have hid (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ Dt : ℝ, HasDerivAt (p₁.relativeEntropy p₂) Dt t ∧ Dt ≤ C*p₁.relativeEntropy p₂ t := by
    have htc := Ioo_subset_Icc_self ht
    let s := p₁.relativePair p₂ htc (perX t htc) (perY t htc) (hq t htc)
    refine ⟨s.entropyRate,p₁.relativeEntropy_hasDerivAt p₂ ht (perX t htc) (perY t htc) (hq t htc),?_⟩
    rw [p₁.relativeEntropy_eq_pair p₂ htc (perX t htc) (perY t htc) (hq t htc)]
    have hx (x : ℝ) (hx : x ∈ Icc 0 (d t).Lx) : x ∈ Icc 0 Lx := perX t htc ▸ hx
    have hz (z : ℝ × ℝ) (hz : z ∈ Icc 0 (d t).Lx ×ˢ Icc 0 (d t).Ly) :
        z ∈ Icc 0 Lx ×ˢ Icc 0 Ly := by
      rwa [← perX t htc,← perY t htc]
    have n₀ := abs_nonneg a₁
    have n₁ := abs_nonneg (2*V/m)
    have n₂ := Real.sqrt_nonneg (V/m)
    have n₃ := abs_nonneg (V/(2*m*Real.sqrt m))
    have n₄ := abs_nonneg ((Real.sqrt m)⁻¹)
    have hD₀ : 6 ≤ D := by
      dsimp only [D]
      linarith only [n₀,n₁,n₂,n₃,n₄]
    have hD₁ : 2*V/m ≤ D := by
      have hb := le_abs_self (2*V/m)
      dsimp only [D]
      linarith only [n₀,n₂,n₃,n₄,hb]
    have hD₂ : Real.sqrt (V/m) ≤ D := by
      dsimp only [D]
      linarith only [n₀,n₁,n₃,n₄]
    have hD₃ : V/(2*m*Real.sqrt m) ≤ D := by
      have hb := le_abs_self (V/(2*m*Real.sqrt m))
      dsimp only [D]
      linarith only [n₀,n₁,n₂,n₄,hb]
    have hD₄ : (Real.sqrt m)⁻¹ ≤ D := by
      have hb := le_abs_self ((Real.sqrt m)⁻¹)
      dsimp only [D]
      linarith only [n₀,n₁,n₂,n₃,hb]
    have hDa : a₁ ≤ D := by
      have hb := le_abs_self a₁
      dsimp only [D]
      linarith only [n₁,n₂,n₃,n₄,hb]
    exact s.entropyRate_bound ρstar a₀ D (2*B) m V hρstar ha₀
      (fun x hx' => (ha t htc x (hx x hx')).1) hD₀ (by linarith)
      hm (fun x hx' => (ha t htc x (hx x hx')).2.trans hDa) hD₁ hD₂ hD₃ hD₄
      (fun z hz' => hρ t htc z (hz z hz')) (fun z hz' => hv t htc z (hz z hz'))
      (fun z hz' => (hf t htc z (hz z hz')).trans (by linarith))
      (fun z hz' => (hl t htc z (hz z hz')).trans (by linarith))
      (fun z hz' => by
        change |partialX (fun w => p₂.density (t,w)) z/p₂.density (t,z)+
          partialX (d t).V z/(d t).V z| ≤ 2*B
        exact (abs_add_le _ _).trans (by
          linarith only [hf t htc z (hz z hz'),hl t htc z (hz z hz')]))
      (fun x hx' => (hax t htc x (hx x hx')).trans (by linarith))
      (fun z hz' => (hJ t htc z (hz z hz')).trans (by linarith))
  have hinit : p₁.relativeEntropy p₂ 0=0 := by
    calc
      _ = ∫ _, (0:ℝ) ∂rectangleMeasure Lx Ly := by
        apply integral_congr_ae
        filter_upwards [rectangleMeasure_ae_mem Lx Ly] with z hz
        rw [h₀ z hz,div_self (p₂.positive 0 ⟨le_rfl,hT.le⟩ z).ne',Real.log_one,mul_zero]
      _ = 0 := integral_zero _ _
  have h := classical_energy_zero_of_deriv_le hT.le (p₁.relativeEntropy p₂)
    (p₁.continuousOn_relativeEntropy p₂ hT.le hLx.le hLy.le) hinit hn hid
  intro t ht z hz
  let s := p₁.relativePair p₂ ht (perX t ht) (perY t ht) (hq t ht)
  have he : s.entropy=0 :=
    (p₁.relativeEntropy_eq_pair p₂ ht (perX t ht) (perY t ht) (hq t ht)).symm.trans (h t ht)
  exact s.density_eq_of_entropy_zero he z (by rwa [perX t ht,perY t ht])


/-- The comparison bounds in the relative-entropy proof follow from
closed-cylinder regularity and strict positivity. -/
theorem exists_comparison_bounds (hT : 0 < T) (hd : SmoothPeriodicCoefficientFamily d T)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
        |partialX (fun w => p₂.density (t,w)) z/p₂.density (t,z)| ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |partialX (d t).V z/(d t).V z| ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, |deriv (d t).a x/(d t).a x| ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
        |partialY (d t).classicalMixedKernel z+(d t).classicalMixedKernel z*
          (partialY (fun w => p₂.density (t,w)) z/p₂.density (t,z))| ≤ B) := by
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let A := Icc (0:ℝ) T ×ˢ Icc 0 Lx
  have hs : S ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have ha : A ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have hPc : ∀ w ∈ S, p₂.density w ≠ 0 := fun w hw => (p₂.positive w.1 hw.1 w.2).ne'
  have cf := hj.partialX.div p₂.continuous_density hPc
  have cg := hj.partialY.div p₂.continuous_density hPc
  have cvx := (continuousOn_spatial_fderiv hT (hd.variance.of_le (by simp)) (1,0)).mono hs
  have cv := hd.variance.continuousOn.mono hs
  have cl := cvx.div cv (fun w _ => ((d w.1).pV w.2).ne')
  have cax := (continuousOn_spatial_fderiv hT (hd.price.of_le (by simp)) 1).mono ha
  have ca := hd.price.continuousOn.mono ha
  have cA := cax.div ca (fun w _ => ((d w.1).pa w.2).ne')
  have cKy := (continuousOn_spatial_fderiv hT (hd.mixedKernel.of_le (by simp)) (0,1)).mono hs
  have cK := hd.mixedKernel.continuousOn.mono hs
  have cJ := cKy.add (cK.mul cg)
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨F,hF⟩ := hc.exists_bound_of_continuousOn cf
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn cl
  obtain ⟨A₀,hA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cA
  obtain ⟨J,hJ⟩ := hc.exists_bound_of_continuousOn cJ
  let B := max 1 (max F (max L (max A₀ J)))
  have hb : max F (max L (max A₀ J)) ≤ B := le_max_right _ _
  refine ⟨B,le_max_left _ _,?_,?_,?_,?_⟩
  · intro t ht z hz
    exact (hF (t,z) ⟨ht,hz⟩).trans ((le_max_left _ _).trans hb)
  · intro t ht z hz
    exact (hL (t,z) ⟨ht,hz⟩).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
  · intro t ht x hx
    exact (hA (t,x) ⟨ht,hx⟩).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  · intro t ht z hz
    exact (hJ (t,z) ⟨ht,hz⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))

/-- Proposition 15.10 of the book. Two strictly positive classical periodic
probability solutions with the same initial density coincide throughout the
closed time interval. Each uses its own conditional moment in (15.27). -/
theorem _root_.DufetelleMath.MathematicalFinance.classical_relative_entropy_uniqueness (hT : 0 < T) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T)
    (_hjets₁ : ContinuousSpatialJet p₁.density T Lx Ly)
    (hjets₂ : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ η₀ η₁ m V ρstar : ℝ} (ha₀ : 0 < a₀) (_hη₀ : 0 < η₀)
    (hm : 0 < m) (hρstar : ρstar < 1)
    (ha : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, (d t).a x ∈ Icc a₀ a₁)
    (_hη : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 Ly, (d t).eta y ∈ Icc η₀ η₁)
    (hv : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, (d t).V z ∈ Icc m V)
    (hρ : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |(d t).rho z| ≤ ρstar)
    (h₀ : ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, p₁.density (0,z)=p₂.density (0,z)) :
    ∀ t ∈ Icc 0 T, ∀ z, p₁.density (t,z)=p₂.density (t,z) := by
  obtain ⟨B,hB,hf,hl,hax,hJ⟩ := p₂.exists_comparison_bounds hT hd hjets₂
  have he := p₁.eq_of_comparison_bounds p₂ hT hLx hLy perX perY ha₀ hm hρstar
    hB ha hv hρ hf hl hax hJ h₀
  intro t ht ⟨x,y⟩
  let X := scalarCellRepresentative Lx ((x/Lx : ℝ) : UnitAddCircle)
  let Y := scalarCellRepresentative Ly ((y/Ly : ℝ) : UnitAddCircle)
  have hrep (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) :
      p.density (t,(X,Y))=p.density (t,(x,y)) :=
    (scalar_periodic_representative Lx hLx (fun r => p.density (t,(r,Y))) ((p.periodic t ht).1 Y) x).trans
      (scalar_periodic_representative Ly hLy (fun r => p.density (t,(x,r))) ((p.periodic t ht).2 x) y)
  rw [← hrep p₁,← hrep p₂]
  exact he t ht (X,Y) ⟨scalarCellRepresentative_mem Lx hLx _,scalarCellRepresentative_mem Ly hLy _⟩

end LSV.ClassicalCalibratedPeriodicSolution
