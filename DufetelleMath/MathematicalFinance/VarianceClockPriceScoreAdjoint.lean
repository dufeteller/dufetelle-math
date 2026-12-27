/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockBackwardAdjoint
import Foundations.Analysis.OrderedIntegralRemainder

/-! Conversion of a linear price score into a variance-clock height adjoint. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A linear score price response with its calendar L² bound and a
quadratic local price remainder gives a Fréchet differential and a
unique L² height sensitivity. -/
theorem exists_varianceClock_height_price_adjoint_of_linear_scores {T : ℝ} :
    let I := Icc (0 : ℝ) T
    let ν := varianceClockTimeMeasure T
    let P := C(I,ℝ)
    ∀ (price : P → ℝ) (u : P) (scorePrice : P →ₗ[ℝ] ℝ)
      {C₀ C₁ : ℝ}, 0 ≤ C₀ → 0 ≤ C₁ →
      (∀ k, ‖scorePrice k‖ ≤ C₀*‖ContinuousMap.toLp 2 ν ℝ k‖) →
      (∀ᶠ k in 𝓝 (0 : P), |price (u+k)-price u-scorePrice k| ≤ C₁*‖k‖^2) →
      ∃ DP : P →L[ℝ] ℝ, (∀ k, DP k = scorePrice k) ∧ HasFDerivAt price DP u ∧
        ∃! p : Lp ℝ 2 ν, ‖p‖ ≤ C₀ ∧ ∀ k, scorePrice k = ∫ t,p t*k t ∂ν := by
  intro I ν P price u scorePrice C₀ C₁ hC₀ hC₁ hL₂ hRem
  let j : P →L[ℝ] Lp ℝ 2 ν := ContinuousMap.toLp 2 ν ℝ
  have hBound (k : P) : ‖scorePrice k‖ ≤ (C₀*‖j‖)*‖k‖ := by
    exact (hL₂ k).trans ((mul_le_mul_of_nonneg_left (j.le_opNorm k) hC₀).trans_eq (by ring))
  let DP := scorePrice.mkContinuous (C₀*‖j‖) hBound
  have hDP (k : P) : DP k = scorePrice k := rfl
  have hD : HasFDerivAt price DP u := DufetelleMath.Analysis.hasFDerivAt_of_quadratic_remainder
    price DP u hC₁ (by simpa only [hDP,Real.norm_eq_abs] using hRem)
  refine ⟨DP,hDP,hD,?_⟩
  have hDual := DufetelleMath.MeasureTheory.existsUnique_L2_adjoint_of_continuousMap_bound
    ν DP hC₀ (by simpa only [hDP] using hL₂)
  simpa only [hDP] using hDual

/-- When a finite set of directions uses the same law and the sampled
scores respect linear combinations almost everywhere, the expectation
against the fixed payoff is a linear first variation. -/
theorem exists_linear_price_score_of_ae_linear_scores
    {Ω H : Type*} [MeasurableSpace Ω] [AddCommGroup H] [Module ℝ H]
    (μ : Measure Ω) (payoff : Ω → ℝ) (score : H → Ω → ℝ)
    (hI : ∀ k, Integrable (fun w => payoff w*score k w) μ)
    (hLinear : ∀ c₁ c₂ k₁ k₂, ∀ᵐ w ∂μ, score (c₁ • k₁+c₂ • k₂) w = c₁*score k₁ w+c₂*score k₂ w) :
    ∃ D : H →ₗ[ℝ] ℝ, ∀ k, D k = ∫ w,payoff w*score k w ∂μ := by
  let F := fun k => ∫ w,payoff w*score k w ∂μ
  have hComb (a b : ℝ) (x y : H) : F (a • x+b • y) = a*F x+b*F y := by
    have h : (fun w => payoff w*score (a • x+b • y) w) =ᵐ[μ]
        fun w => a*(payoff w*score x w)+b*(payoff w*score y w) := by
      filter_upwards [hLinear a b x y] with w hw
      rw [hw]
      ring
    dsimp only [F]
    rw [integral_congr_ae h,integral_add ((hI x).const_mul a) ((hI y).const_mul b),
      integral_const_mul,integral_const_mul]
  refine ⟨{ toFun := F, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ },fun _ => rfl⟩
  · simpa only [one_smul,one_mul] using hComb 1 1 x y
  · simpa only [zero_smul,add_zero,zero_mul,smul_eq_mul,RingHom.id_apply] using hComb c 0 x x

/-- A price score defined on an admissible ball extends by rescaling
to a linear first variation on every direction. Its bound in the
weaker norm is preserved. -/
theorem exists_linear_extension_of_local_price_score
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (j : E →L[ℝ] G) (F : E → ℝ) {r C : ℝ} (hr : 0 < r)
    (hAdd : ∀ x y, ‖x‖ < r → ‖y‖ < r → ‖x+y‖ < r → F (x+y) = F x+F y)
    (hSmul : ∀ (c : ℝ) x, ‖x‖ < r → ‖c • x‖ < r → F (c • x) = c*F x)
    (hBound : ∀ x, ‖x‖ < r → ‖F x‖ ≤ C*‖j x‖) :
    ∃ D : E →ₗ[ℝ] ℝ, (∀ x, ‖x‖ < r → D x = F x) ∧ ∀ x, ‖D x‖ ≤ C*‖j x‖ := by
  let s := fun x : E => r/(2*(1+‖x‖))
  have hs x : 0 < s x := div_pos hr (by positivity)
  have hsSmall x : ‖s x • x‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg (hs x).le]
    change (r/(2*(1+‖x‖)))*‖x‖ < r
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(1+‖x‖))).2
    nlinarith only [hr,mul_nonneg hr.le (norm_nonneg x)]
  have hSmall {x : E} {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ s x) : ‖t • x‖ < r := by
    have h : ‖t • x‖ ≤ ‖s x • x‖ := by
      simp only [norm_smul,Real.norm_of_nonneg ht₀,Real.norm_of_nonneg (hs x).le]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg x)
    exact h.trans_lt (hsSmall x)
  let D := fun x => F (s x • x)/s x
  have hEval (x : E) {t : ℝ} (ht : 0 < t) (hSmall : ‖t • x‖ < r) :
      D x = F (t • x)/t := by
    have he : (t/s x) • (s x • x) = t • x := by rw [smul_smul,div_mul_cancel₀ _ (hs x).ne']
    have h := hSmul (t/s x) (s x • x) (hsSmall x) (he ▸ hSmall : ‖(t/s x) • (s x • x)‖ < r)
    change F (s x • x)/s x = F (t • x)/t
    rw [he] at h
    rw [h]
    field_simp [(hs x).ne',ht.ne']
  have hDAdd (x y : E) : D (x+y) = D x+D y := by
    let t := min (s (x+y)) (min (s x) (s y))
    have ht : 0 < t := lt_min (hs _) (lt_min (hs _) (hs _))
    have hx := hSmall ht.le ((min_le_right _ _).trans (min_le_left _ _) : t ≤ s x)
    have hy := hSmall ht.le ((min_le_right _ _).trans (min_le_right _ _) : t ≤ s y)
    have hxy := hSmall ht.le (min_le_left _ _ : t ≤ s (x+y))
    rw [hEval (x+y) ht hxy,hEval x ht hx,hEval y ht hy]
    have h := hAdd (t • x) (t • y) hx hy (smul_add t x y ▸ hxy)
    rw [smul_add,h,add_div]
  have hDSmul (c : ℝ) (x : E) : D (c • x) = c*D x := by
    let t := min (s (c • x)) (s x)
    have ht : 0 < t := lt_min (hs _) (hs _)
    have hx := hSmall ht.le (min_le_right _ _ : t ≤ s x)
    have hcx := hSmall ht.le (min_le_left _ _ : t ≤ s (c • x))
    rw [hEval (c • x) ht hcx,hEval x ht hx]
    have he : t • (c • x) = c • (t • x) := smul_comm t c x
    rw [he,hSmul c (t • x) hx (he ▸ hcx),mul_div_assoc]
  let DL : E →ₗ[ℝ] ℝ :=
    ⟨⟨D,hDAdd⟩,fun c x => by simpa only [RingHom.id_apply,smul_eq_mul] using hDSmul c x⟩
  refine ⟨DL,fun x hx => ?_,fun x => ?_⟩
  · change D x = F x
    simpa only [one_smul,div_one] using hEval x (t := 1) zero_lt_one (by simpa only [one_smul] using hx)
  · change ‖F (s x • x)/s x‖ ≤ C*‖j x‖
    rw [norm_div,Real.norm_of_nonneg (hs x).le,div_le_iff₀ (hs x)]
    have h := hBound (s x • x) (hsSmall x)
    rw [map_smul,norm_smul,Real.norm_of_nonneg (hs x).le] at h
    convert h using 1
    ring

/-- A Borel price score supplied only for admissible heights has a
continuous first variation and a unique calendar L² representative.
The integrated score still gives the quadratic remainder on the ball. -/
theorem exists_varianceClock_height_price_adjoint_of_admissible_scores
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T r B C₀ C₂ : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (payoff : Ω → ℝ) (hPay : Measurable payoff) (hPayB : ∀ w, |payoff w| ≤ B) :
    let I := Set.Icc (0 : ℝ) T
    let ν := varianceClockTimeMeasure T
    let P := C(I,ℝ)
    let j := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
    let E := {k : P // ‖k‖ < r}
    ∀ (price : P → ℝ) (u : P) (score : E → Ω → ℝ),
    (∀ e, Integrable (score e) μ ∧ (∫ w,|score e w| ∂μ) ≤ C₀*‖j e.val‖) →
    (∀ e₁ e₂ e : E, ∀ c₁ c₂ : ℝ, e.val = c₁ • e₁.val+c₂ • e₂.val →
      ∀ᵐ w ∂μ, score e w = c₁*score e₁ w+c₂*score e₂ w) →
    (∀ e, |price (u+e.val)-price u-(∫ w,payoff w*score e w ∂μ)| ≤ B*C₂*(‖j e.val‖)^2/2) →
    ∃ DP : P →L[ℝ] ℝ, HasFDerivAt price DP u ∧
      (∀ k, ‖DP k‖ ≤ (B*C₀)*‖j k‖) ∧
      (∀ e : E, DP e.val = ∫ w,payoff w*score e w ∂μ) ∧
      (∀ᶠ u' in 𝓝 u, |price u'-price u-DP (u'-u)| ≤ (B*C₂*‖j‖^2/2)*‖u'-u‖^2) ∧
      (∃! p : Lp ℝ 2 ν, ‖p‖ ≤ B*C₀ ∧ ∀ k : P, DP k = ∫ t,p t*k t ∂ν) := by
  intro I ν P j E price u score hScore hLinear hRem
  classical
  let F (x : P) := if h : ‖x‖ < r then ∫ w,payoff w*score ⟨x,h⟩ w ∂μ else 0
  have hI (e : E) : Integrable (fun w => payoff w*score e w) μ :=
    (hScore e).1.bdd_mul hPay.aestronglyMeasurable (ae_of_all _ (fun w => by
      rw [Real.norm_eq_abs]; exact hPayB w))
  have hF (x : P) (h : ‖x‖ < r) : F x = ∫ w,payoff w*score ⟨x,h⟩ w ∂μ := dite_eq_left h
  have hLin (x y z : P) (hx : ‖x‖ < r) (hy : ‖y‖ < r) (hz : ‖z‖ < r)
      (c d : ℝ) (h : z = c • x+d • y) : F z = c*F x+d*F y := by
    have hEq : (fun w => payoff w*score ⟨z,hz⟩ w) =ᵐ[μ]
        (fun w => c*(payoff w*score ⟨x,hx⟩ w)+d*(payoff w*score ⟨y,hy⟩ w)) := by
      filter_upwards [hLinear ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ c d h] with w hw
      rw [hw]
      ring
    rw [hF x hx,hF y hy,hF z hz,integral_congr_ae hEq,
      integral_add ((hI ⟨x,hx⟩).const_mul c) ((hI ⟨y,hy⟩).const_mul d),integral_const_mul,integral_const_mul]
  have hNorm (x : P) (hx : ‖x‖ < r) : ‖F x‖ ≤ (B*C₀)*‖j x‖ := by
    rw [hF x hx]
    calc
      _ ≤ ∫ w,‖payoff w*score ⟨x,hx⟩ w‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ w,B*|score ⟨x,hx⟩ w| ∂μ := by
        refine integral_mono (hI ⟨x,hx⟩).norm ((hScore ⟨x,hx⟩).1.abs.const_mul B) (fun w => ?_)
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hPayB w) (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hScore ⟨x,hx⟩).2 hB
  obtain ⟨D,hD,hDL⟩ := exists_linear_extension_of_local_price_score j F hr
    (fun x y hx hy hxy => by
      have h := hLin x y (x+y) hx hy hxy 1 1 (by simp)
      simpa only [one_smul,one_mul] using h)
    (fun c x hx hcx => by
      have h := hLin x x (c • x) hx hx hcx c 0 (by simp)
      simpa only [zero_smul,zero_mul,add_zero] using h) hNorm
  let C₁ := B*C₂*‖j‖^2/2
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hLocal (k : P) (hk : ‖k‖ < r) :
      |price (u+k)-price u-D k| ≤ C₁*‖k‖^2 := by
    rw [hD k hk,hF k hk]
    calc
      _ ≤ B*C₂*‖j k‖^2/2 := hRem ⟨k,hk⟩
      _ ≤ B*C₂*(‖j‖*‖k‖)^2/2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (j.le_opNorm k) 2) (mul_nonneg hB hC₂)) (by norm_num)
      _ = _ := by dsimp only [C₁]; ring
  have h₀ : ∀ᶠ k in 𝓝 (0 : P), |price (u+k)-price u-D k| ≤ C₁*‖k‖^2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : P) hr] with k hk
    exact hLocal k (by simpa only [Metric.mem_ball,dist_zero_right] using hk)
  obtain ⟨DP,hDP,hDiff,hUnique⟩ := exists_varianceClock_height_price_adjoint_of_linear_scores
    price u D (mul_nonneg hB hC₀) hC₁ hDL h₀
  refine ⟨DP,hDiff,fun k => by rw [hDP]; exact hDL k,fun e => ?_,?_,?_⟩
  · rw [hDP,hD _ e.2,hF _ e.2]
  · filter_upwards [Metric.ball_mem_nhds u hr] with x hx
    rw [hDP]
    have hx' : ‖x-u‖ < r := (dist_eq_norm x u) ▸ (show dist x u < r from hx)
    have hh := hLocal (x-u) hx'
    rwa [add_comm u,sub_add_cancel] at hh
  · simpa only [hDP] using hUnique

/-- Admissible Gaussian Borel price scores supply the source of the
backward L² equation for a differentiable variance-clock calibration. -/
theorem exists_varianceClock_calibrated_Borel_price_adjoint_of_admissible_scores
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T r B C₀ C₂ K Ccal : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hCcal : 0 ≤ Ccal)
    (payoff : Ω → ℝ) (hPay : Measurable payoff) (hPayB : ∀ w, |payoff w| ≤ B) :
    let I := Icc (0 : ℝ) T
    let ν := varianceClockTimeMeasure T
    let P := C(I,ℝ)
    let H := Lp ℝ 2 ν
    let j := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
    let E := {k : P // ‖k‖ < r}
    ∀ (price : P → ℝ) (G U : P → P) (g : P) (DG DU : P →L[ℝ] P)
      (score : E → Ω → ℝ),
    (∀ t, 0 < U g t) → (∀ t, 0 < G (U g) t) →
    HasFDerivAt G DG (U g) → HasFDerivAt U DU g →
    (∀ᶠ g' in 𝓝 g, (U g')^2*G (U g') = g') →
    (∀ k t, |DG k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) →
    (∀ᶠ g' in 𝓝 g, ‖U g'-U g-DU (g'-g)‖ ≤ Ccal*‖g'-g‖^2) →
    (∀ e, Integrable (score e) μ ∧ (∫ w,|score e w| ∂μ) ≤ C₀*‖j e.val‖) →
    (∀ e₁ e₂ e : E, ∀ c₁ c₂ : ℝ, e.val = c₁ • e₁.val+c₂ • e₂.val →
      ∀ᵐ w ∂μ, score e w = c₁*score e₁ w+c₂*score e₂ w) →
    (∀ e, |price (U g+e.val)-price (U g)-(∫ w,payoff w*score e w ∂μ)| ≤ B*C₂*(‖j e.val‖)^2/2) →
    ∃ (DP : P →L[ℝ] ℝ) (R : I × I → ℝ) (p v : H),
      HasFDerivAt price DP (U g) ∧
      (∀ e : E, DP e.val = ∫ w,payoff w*score e w ∂μ) ∧
      Measurable R ∧ (∀ t s, t < s → R (t,s) = 0) ∧
      (∀ k t, DG k t = ∫ s,R (t,s)*k s ∂ν) ∧
      (∀ k, DP k = ∫ t,p t*k t ∂ν) ∧
      (∀ᵐ s ∂ν, p s = 2*U g s*G (U g) s*v s + ∫ t in Ici s,R (t,s)*((U g t)^2*v t) ∂ν) ∧
      (∀ w : H, (∀ᵐ s ∂ν, p s = 2*U g s*G (U g) s*w s +
        ∫ t in Ici s,R (t,s)*((U g t)^2*w t) ∂ν) → w = v) ∧
      HasFDerivAt (price ∘ U) (DP.comp DU) g ∧
      (∀ k, (DP.comp DU) k = ∫ t,v t*k t ∂ν) ∧
      ∃ C ≥ 0, ∀ᶠ g' in 𝓝 g, |price (U g')-price (U g)-(∫ t,v t*(g'-g) t ∂ν)| ≤ C*‖g'-g‖^2 := by
  intro I ν P H j E price G U g DG DU score hU hG hDG hDU hCal hKernel hCalRem hScore hLinear hPriceRem
  obtain ⟨DP,hDP,hDPBound,hDPScore,hQR,_⟩ := exists_varianceClock_height_price_adjoint_of_admissible_scores
    μ hr hB hC₀ hC₂ payoff hPay hPayB price (U g) score hScore hLinear hPriceRem
  have hC₁ : 0 ≤ B*C₂*‖j‖^2/2 := by positivity
  obtain ⟨R,p,v,hR,hCause,hRepresentation,hHeight,hBackward,hUnique,hDerivative,hPairing,hRem⟩ :=
    exists_varianceClock_calibrated_price_L2_adjoint hT G U price g DG DU DP hK (mul_nonneg hB hC₀) hC₁ hCcal
      hU hG hDG hDU hDP hCal hKernel hDPBound hQR hCalRem
  exact ⟨DP,R,p,v,hDP,hDPScore,hR,hCause,hRepresentation,hHeight,hBackward,hUnique,hDerivative,hPairing,hRem⟩

end DufetelleMath.MathematicalFinance
