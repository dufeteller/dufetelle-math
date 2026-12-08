import Foundations.Analysis.LpTopAnalytic
import DufetelleMath.MathematicalFinance.FibreBoundedMean
import DufetelleMath.MathematicalFinance.RelativeFluxProduct

open MeasureTheory Filter DufetelleMath.Analysis
open scoped ENNReal Topology

namespace DufetelleMath.MathematicalFinance.RelativeFlux

variable {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z}

local notation "L∞" => Lp ℝ ∞ μ
local notation "L¹" => Lp ℝ 1 μ

private theorem analyticAt_mulTop [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → L∞} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => mulLpTop μ (f z) (g z)) x :=
  ((mulLpTop μ).analyticAt_bilinear (f x, g x)).comp₂ hf hg

private theorem mulTop_zero (f : L∞) : mulLpTop μ f 0 = 0 := map_zero _
private theorem zero_mulTop (f : L∞) : mulLpTop μ 0 f = 0 := by simp

private theorem norm_mulTop_le (f g : L∞) : ‖mulLpTop μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hB := ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := ∞) f g)
  apply hB.trans
  calc
    ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖f‖ * ‖g‖ ≤ 1 * ‖f‖ * ‖g‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖f‖ * ‖g‖ := by rw [one_mul]

/-- The linear and quadratic change in the reference weighted moment. -/
noncomputable def momentPerturbation (A : L∞ →L[ℝ] L∞) (r : L∞ × L∞) : L∞ :=
  A (r.1 + r.2 + mulLpTop μ r.1 r.2)

/-- The reduced quotient common to both flux charts. -/
noncomputable def reducedFluxQuotient (P A : L∞ →L[ℝ] L∞) (r : L∞ × L∞) : L∞ :=
  mulLpTop μ (mulLpTop μ (oneLpTop μ + P r.1) (oneLpTop μ + r.2))
    (invOneAddLpTop μ (momentPerturbation A r))

@[simp] theorem momentPerturbation_zero (A : L∞ →L[ℝ] L∞) : momentPerturbation A 0 = 0 := by
  simp [momentPerturbation]

@[simp] theorem reducedFluxQuotient_zero (P A : L∞ →L[ℝ] L∞) :
    reducedFluxQuotient P A 0 = oneLpTop μ := by
  have h : invOneAddLpTop μ (0 : L∞) = oneLpTop μ := by
    simp [invOneAddLpTop, Ring.inverse_one, one_apply_eq_self]
  simp [reducedFluxQuotient, h, one_mulLpTop]

/-- The denominator perturbation is uniformly small on the relative coordinate ball. -/
theorem norm_momentPerturbation_lt_one {A : L∞ →L[ℝ] L∞} (hA : ‖A‖ ≤ 1) (r : L∞ × L∞)
    (hr : ‖r‖ ≤ 1 / 16) : ‖momentPerturbation A r‖ < 1 := by
  have h₁ : ‖r.1‖ ≤ 1 / 16 := (norm_fst_le r).trans hr
  have h₂ : ‖r.2‖ ≤ 1 / 16 := (norm_snd_le r).trans hr
  have hmul := (norm_mulTop_le r.1 r.2).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num))
  have he := (norm_add_le (r.1 + r.2) (mulLpTop μ r.1 r.2)).trans
    (add_le_add (norm_add_le r.1 r.2) hmul)
  calc
    ‖momentPerturbation A r‖ ≤ ‖A‖ * ‖r.1 + r.2 + mulLpTop μ r.1 r.2‖ := A.le_opNorm _
    _ ≤ ‖r.1 + r.2 + mulLpTop μ r.1 r.2‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ < 1 := by linarith

private theorem analyticAt_reducedFluxQuotient (P A : L∞ →L[ℝ] L∞) :
    AnalyticAt ℝ (reducedFluxQuotient P A) 0 := by
  have h₁ : AnalyticAt ℝ (fun r : L∞ × L∞ => r.1) 0 := analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun r : L∞ × L∞ => r.2) 0 := analyticAt_snd
  have hP : AnalyticAt ℝ (fun r : L∞ × L∞ => P r.1) 0 := (P.analyticAt _).comp h₁
  have hterm := (h₁.add h₂).add (analyticAt_mulTop h₁ h₂)
  have hA : AnalyticAt ℝ (momentPerturbation A) 0 := (A.analyticAt _).comp hterm
  have hInv : AnalyticAt ℝ (invOneAddLpTop μ) (momentPerturbation A 0) := by
    rw [momentPerturbation_zero]
    exact analyticAt_invOneAddLpTop_zero μ
  exact analyticAt_mulTop (analyticAt_mulTop (analyticAt_const.add hP) (analyticAt_const.add h₂))
    (hInv.comp hA)

/-- The diagonal and mixed multipliers for the reference fluxes. -/
noncomputable def relativeFluxMultipliers (P A : L∞ →L[ℝ] L∞) (r : L∞ × L∞) : L∞ × L∞ :=
  let q := reducedFluxQuotient P A r
  (mulLpTop μ (oneLpTop μ + r.1) q,
   mulLpTop μ (oneLpTop μ + r.1) (sqrtLpTop μ q))

/-- Both relative flux multipliers are analytic on the space of bounded perturbations. -/
theorem analyticAt_relativeFluxMultipliers (P A : L∞ →L[ℝ] L∞) :
    AnalyticAt ℝ (relativeFluxMultipliers P A) 0 := by
  have h := analyticAt_reducedFluxQuotient P A
  have h₁ : AnalyticAt ℝ (fun r : L∞ × L∞ => oneLpTop μ + r.1) 0 := analyticAt_const.add analyticAt_fst
  have hs : AnalyticAt ℝ (sqrtLpTop μ) (reducedFluxQuotient P A 0) := by
    rw [reducedFluxQuotient_zero]
    exact analyticAt_sqrtLpTop_one μ
  exact (analyticAt_mulTop h₁ h).prod (analyticAt_mulTop h₁ (hs.comp h))

/-- Multiply an integrable reference flux by an essentially bounded coordinate. -/
noncomputable def weighLpTop (f : L¹) : L∞ →L[ℝ] L¹ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 1 1).flip f

theorem weighLpTop_ae (f : L¹) (g : L∞) : (weighLpTop f g : Z → ℝ) =ᵐ[μ] fun x => g x * f x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder g f

/-- Multiplying by the reference fluxes places the chart in the mass norm. -/
noncomputable def analyticFluxChart (P A : L∞ →L[ℝ] L∞) (F G : L¹) (r : L∞ × L∞) : L¹ × L¹ :=
  let R := relativeFluxMultipliers P A r
  (weighLpTop F R.1, weighLpTop G R.2)

theorem analyticAt_analyticFluxChart (P A : L∞ →L[ℝ] L∞) (F G : L¹) :
    AnalyticAt ℝ (analyticFluxChart P A F G) 0 := by
  have h := analyticAt_relativeFluxMultipliers P A
  exact ((weighLpTop F).analyticAt _ |>.comp (analyticAt_fst.comp h)).prod
    ((weighLpTop G).analyticAt _ |>.comp (analyticAt_snd.comp h))

/-- At small inputs the bounded multipliers are given by the pointwise quotient. -/
theorem relativeFluxMultipliers_ae (P A : L∞ →L[ℝ] L∞) (hA : ‖A‖ ≤ 1) (r : L∞ × L∞)
    (hr : ‖r‖ ≤ 1 / 16) :
    ∀ᵐ z ∂μ,
      let q := (1 + P r.1 z) * (1 + r.2 z) / (1 + momentPerturbation A r z)
      (relativeFluxMultipliers P A r).1 z = (1 + r.1 z) * q ∧
        (relativeFluxMultipliers P A r).2 z = (1 + r.1 z) * √q := by
  let o := oneLpTop μ
  let ps := o + P r.1
  let us := o + r.1
  let js := o + r.2
  let t := momentPerturbation A r
  let q := reducedFluxQuotient P A r
  have hq : (q : Z → ℝ) =ᵐ[μ] fun z => (1 + P r.1 z) * (1 + r.2 z) / (1 + t z) := by
    filter_upwards [mulLpTop_ae μ (mulLpTop μ ps js) (invOneAddLpTop μ t),
      mulLpTop_ae μ ps js, invOneAddLpTop_ae μ t (norm_momentPerturbation_lt_one hA r hr),
      Lp.coeFn_add o (P r.1), Lp.coeFn_add o r.2, oneLpTop_ae μ] with z hq hb ht hp hj ho
    rw [show q z = mulLpTop μ ps js z * invOneAddLpTop μ t z from hq, hb, ht]
    change ((o + P r.1 : L∞) z * (o + r.2 : L∞) z) * (1 + t z)⁻¹ = _
    rw [hp, hj, Pi.add_apply, Pi.add_apply, show o z = 1 from ho, div_eq_mul_inv]
  filter_upwards [mulLpTop_ae μ us q, mulLpTop_ae μ us (sqrtLpTop μ q), Lp.coeFn_add o r.1,
    oneLpTop_ae μ, sqrtLpTop_ae μ q, hq] with z hF hG hu ho hs hqz
  change mulLpTop μ us q z = _ ∧ mulLpTop μ us (sqrtLpTop μ q) z = _
  rw [hF, hG, show us z = _ from hu, Pi.add_apply, show o z = 1 from ho, hs, hqz]
  exact ⟨rfl, rfl⟩

section Product

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {α : Measure X} {ν : Measure Y} [SFinite ν]

private theorem liftedMean_congr {w f g : X × Y → ℝ} (h : f =ᵐ[α.prod ν] g) :
    liftedMean (ν := ν) w f =ᵐ[α.prod ν] liftedMean (ν := ν) w g := by
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun x =>
    mean ν (fun y => w (x, y)) (fun y => f (x, y)) =
      mean ν (fun y => w (x, y)) (fun y => g (x, y))) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  unfold mean
  congr 1
  exact integral_congr_ae (hx.mono fun y hy => congrArg (fun t => w (x, y) * t) hy)

variable [SFinite α]

local notation "B" => Lp ℝ ∞ (α.prod ν)
local notation "M" => Lp ℝ 1 (α.prod ν)

/-- The diagonal and mixed fluxes are jointly analytic in the relative
`L∞` coordinates as `L¹` classes near the reference density and variance.
The analytic chart represents the physical fluxes throughout the indicated
ball. It needs no uniform positive lower bound on the moment of a fibre. -/
theorem exists_analytic_productFluxChart {p w : X × Y → ℝ} (hp : Integrable p (α.prod ν))
    (hw : AEStronglyMeasurable w (α.prod ν))
    (hwInt : ∀ᵐ x ∂α, Integrable (fun y => w (x, y)) ν)
    (hpn : ∀ᵐ z ∂α.prod ν, 0 ≤ p z) (hwn : ∀ᵐ z ∂α.prod ν, 0 ≤ w z)
    (hactive : ∀ᵐ x ∂α, (0 < ∫ y, p (x, y) ∂ν) → 0 < ∫ y, w (x, y) ∂ν) :
    ∃ K : B × B → M × M, AnalyticAt ℝ K 0 ∧
      ∀ r, ‖r‖ ≤ 1 / 16 → ∀ᵐ z ∂α.prod ν,
        let p' := fun t => p t * (1 + r.1 t)
        let w' := fun t => w t * ((1 + r.1 t) * (1 + r.2 t))
        (K r).1 z = productFlux ν p' w' z ∧ (K r).2 z = productCrossFlux ν p' w' z := by
  let P := boundedFibreMean hp.aestronglyMeasurable hp.prod_right_ae hpn
  let A := boundedFibreMean hw hwInt hwn
  obtain ⟨hF, hG⟩ := integrable_productFluxes hp hw hwInt hpn hwn hactive
  let F : M := hF.toL1 (productFlux ν p w)
  let G : M := hG.toL1 (productCrossFlux ν p w)
  refine ⟨analyticFluxChart P A F G, analyticAt_analyticFluxChart P A F G, ?_⟩
  intro r hr
  let u := r.1
  let j := r.2
  let R := relativeFluxMultipliers P A r
  let m := α.prod ν
  have hu : ∀ᵐ z ∂m, |u z| ≤ (1 : ℝ) / 16 := by
    simpa only [Real.norm_eq_abs] using
      (ae_norm_le_norm_LpTop m u).mono fun _ hz => hz.trans ((norm_fst_le r).trans hr)
  have hj : ∀ᵐ z ∂m, |j z| ≤ (1 : ℝ) / 16 := by
    simpa only [Real.norm_eq_abs] using
      (ae_norm_le_norm_LpTop m j).mono fun _ hz => hz.trans ((norm_snd_le r).trans hr)
  have hA := norm_boundedFibreMean_le hw hwInt hwn
  have hpz := boundedFibreMean_ae hp.aestronglyMeasurable hp.prod_right_ae hpn u
  have hb := (boundedFibreMean_ae hw hwInt hwn (u + j)).trans
    (liftedMean_congr (Lp.coeFn_add u j))
  have hc := (boundedFibreMean_ae hw hwInt hwn (mulLpTop m u j)).trans
    (liftedMean_congr (mulLpTop_ae m u j))
  have ht : (momentPerturbation A r : X × Y → ℝ) =ᵐ[m]
      (⇑(A (u + j)) + ⇑(A (mulLpTop m u j))) := by
    have he : momentPerturbation A r = A (u + j) + A (mulLpTop m u j) := by
      rw [momentPerturbation, map_add]
    rw [he]
    exact Lp.coeFn_add _ _
  have hphys := productFlux_relative_eq (show (0 : ℝ) ≤ 1 / 16 by norm_num) le_rfl hp hwInt
    hpn hwn hactive (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable j) hu hj
  filter_upwards [weighLpTop_ae F R.1, weighLpTop_ae G R.2, hF.coeFn_toL1, hG.coeFn_toL1,
    relativeFluxMultipliers_ae P A hA r hr, hpz, hb, hc, ht, hphys]
    with z hf hg hFz hGz hR hP hB hC hT hphysz
  have hden : 1 + momentPerturbation A r z =
      1 + liftedMean (ν := ν) w (⇑u + ⇑j) z + liftedMean (ν := ν) w (⇑u * ⇑j) z := by
    rw [hT, Pi.add_apply, hB, hC, add_assoc]
    rfl
  have hratio : (1 + P u z) * (1 + j z) / (1 + momentPerturbation A r z) =
      (1 + liftedMean (ν := ν) p u z) * (1 + j z) /
        (1 + liftedMean (ν := ν) w (⇑u + ⇑j) z + liftedMean (ν := ν) w (⇑u * ⇑j) z) := by
    rw [hden, hP]
  change weighLpTop F R.1 z = _ ∧ weighLpTop G R.2 z = _
  rw [hf, hg, show F z = _ from hFz, show G z = _ from hGz]
  obtain ⟨hR₁, hR₂⟩ := hR
  rw [show R.1 z = _ from hR₁, show R.2 z = _ from hR₂, hratio]
  exact ⟨(mul_comm _ _).trans hphysz.1.symm, (mul_comm _ _).trans hphysz.2.symm⟩

end Product

end DufetelleMath.MathematicalFinance.RelativeFlux
