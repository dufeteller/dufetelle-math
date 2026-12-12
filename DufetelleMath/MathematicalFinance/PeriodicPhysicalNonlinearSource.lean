import DufetelleMath.MathematicalFinance.PeriodicNormalizedNonlinearSource

/-! The physical quotient and radius estimates for the periodic nonlinear source. -/

open MeasureTheory Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s

/-- The factor average followed by the price-coordinate lift in the
renormalized real time algebra. -/
noncomputable def periodicPriceFibreAverage (w : Z (hT := hT) (s := s)) : Z (hT := hT) (s := s) :=
  ⟨periodicSobolevTimeZFibreProjection hT s w.toGraph⟩

omit [Fact (4 ≤ s)] in
theorem norm_periodicPriceFibreAverage_le (w : Z (hT := hT) (s := s)) :
    ‖periodicPriceFibreAverage w‖ ≤ ‖w‖ :=
  PeriodicSobolevTimeAlgebra.norm_fibreProjection_le hT s w

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem periodicPriceFibreAverage_sub (u v : Z (hT := hT) (s := s)) :
    periodicPriceFibreAverage (u-v) = periodicPriceFibreAverage u - periodicPriceFibreAverage v := by
  cases u with
  | mk u =>
    cases v with
    | mk v =>
      let P := periodicSobolevTimeZFibreProjection hT s
      change PeriodicSobolevTimeAlgebra.mk (P (u-v)) = PeriodicSobolevTimeAlgebra.mk (P u - P v)
      have e : P (u - v) = P u - P v := map_sub P u v
      exact congrArg (fun w : periodicSobolevTimeZ hT s => (⟨w⟩ : Z (hT := hT) (s := s))) e

/-- The four relative increments for the normalized price coefficients.
The inverse fields are from the unperturbed reference. -/
noncomputable def periodicRelativePriceIncrements
    (p v inva invv invq invA dp da dv : Z (hT := hT) (s := s)) :
    Fin 4 → Z (hT := hT) (s := s) :=
  ![da * inva, dv * invv, periodicPriceFibreAverage dp * invq,
    (periodicPriceFibreAverage ((v+dv)*(p+dp)) - periodicPriceFibreAverage (v*p)) * invA]

set_option maxHeartbeats 2300000 in
/-- The finite-radius conditions of Section 5 put the four relative
price increments in the half ball of the renormalized real algebra. -/
theorem norm_periodicRelativePriceIncrements_le_half
    (p v inva invv invq invA dp da dv : Z (hT := hT) (s := s))
    {R : ℝ} (hR : R ≤ 1) (hp : ‖dp‖ ≤ R) (ha : ‖da‖ ≤ R) (hv : ‖dv‖ ≤ R)
    (hra : R * ‖inva‖ ≤ 1/2) (hrv : R * ‖invv‖ ≤ 1/2) (hrq : R * ‖invq‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖invA‖ ≤ 1/2)
    (i : Fin 4) :
    ‖periodicRelativePriceIncrements p v inva invv invq invA dp da dv i‖ ≤ 1/2 := by
  have mul_bound (u w : Z (hT := hT) (s := s)) (hu : ‖u‖ ≤ R) (hw : R*‖w‖ ≤ 1/2) :
      ‖u*w‖ ≤ 1/2 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans hw)
  fin_cases i
  · exact mul_bound da inva ha hra
  · exact mul_bound dv invv hv hrv
  · exact mul_bound _ invq ((norm_periodicPriceFibreAverage_le dp).trans hp) hrq
  · change ‖(periodicPriceFibreAverage ((v+dv)*(p+dp)) - periodicPriceFibreAverage (v*p)) * invA‖ ≤ _
    rw [← periodicPriceFibreAverage_sub]
    have hdecomp : (v+dv)*(p+dp) - v*p = v*dp + dv*p + dv*dp := by ring
    have H₁ : ‖v*dp‖ ≤ R * ‖v‖ := (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hp (norm_nonneg v)).trans_eq (mul_comm _ _))
    have H₂ : ‖dv*p‖ ≤ R * ‖p‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
    have H₃ : ‖dv*dp‖ ≤ R * 1 := (norm_mul_le _ _).trans
      (mul_le_mul hv (hp.trans hR) (norm_nonneg dp) ((norm_nonneg dv).trans hv))
    have hbound : ‖(v+dv)*(p+dp) - v*p‖ ≤ R*(‖v‖+‖p‖+1) := by
      rw [hdecomp]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H₁ H₂)) H₃)).trans_eq (by ring)
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
      ((norm_periodicPriceFibreAverage_le _).trans hbound) (norm_nonneg _)).trans hrA)

/-- The conservative source bound holds on the data radius when
using the four relative increments of the normalized coefficients. -/
theorem norm_periodicNormalizedNonlinearSource_le_data_radius
    (p v ρ η b c sqrtc inva invv invq invA dp da dv dρ dη db : Z (hT := hT) (s := s))
    {R : ℝ} (hR : R ≤ 1) (hp : ‖dp‖ ≤ R) (ha : ‖da‖ ≤ R) (hv : ‖dv‖ ≤ R)
    (hρ : ‖dρ‖ ≤ R) (hη : ‖dη‖ ≤ R) (hb : ‖db‖ ≤ R)
    (hra : R * ‖inva‖ ≤ 1/2) (hrv : R * ‖invv‖ ≤ 1/2) (hrq : R * ‖invq‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖invA‖ ≤ 1/2) :
    ‖periodicNormalizedNonlinearSource (p+dp) (ρ+dρ) (η+dη) (b+db) c sqrtc
      (periodicRelativePriceIncrements p v inva invv invq invA dp da dv)‖ ≤
      periodicNonlinearSourceReferenceBound p ρ η b c sqrtc := by
  refine norm_periodicNormalizedNonlinearSource_le_reference p ρ η b c sqrtc _ _ _ _ _
    (norm_periodicRelativePriceIncrements_le_half p v inva invv invq invA dp da dv hR hp ha hv hra hrv hrq hrA)
    ?_ ?_ ?_ ?_
  · simpa only [add_sub_cancel_left] using hp.trans hR
  · simpa only [add_sub_cancel_left] using hρ.trans hR
  · simpa only [add_sub_cancel_left] using hη.trans hR
  · simpa only [add_sub_cancel_left] using hb.trans hR

/-- The diagonal physical coefficient of equation (1), with the
lifted marginal and factor moment computed from the state. -/
noncomputable def periodicPhysicalPriceCoefficient
    (a v p : Z (hT := hT) (s := s)) : Z (hT := hT) (s := s) :=
  a * v * periodicPriceFibreAverage p * (periodicPriceFibreAverage (v * p))⁻¹ʳ

/-- The relative increments obtained from the inverse reference fields
of the physical quotient. -/
noncomputable def periodicPhysicalRelativePriceIncrements
    (a v p da dv dp : Z (hT := hT) (s := s)) : Fin 4 → Z (hT := hT) (s := s) :=
  periodicRelativePriceIncrements p v a⁻¹ʳ v⁻¹ʳ (periodicPriceFibreAverage p)⁻¹ʳ
    (periodicPriceFibreAverage (v * p))⁻¹ʳ dp da dv

set_option maxHeartbeats 2600000 in
/-- The normalized diagonal coefficient is exactly the perturbed physical
quotient. The half-ball estimate also makes the perturbed moment a unit. -/
theorem periodicNormalizedPriceCoefficients_fst_eq_physical
    (a v p da dv dp sqrtc : Z (hT := hT) (s := s))
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hx : ‖periodicPhysicalRelativePriceIncrements a v p da dv dp 3‖ ≤ 1/2) :
    let x := periodicPhysicalRelativePriceIncrements a v p da dv dp
    IsUnit (periodicPriceFibreAverage ((v+dv)*(p+dp))) ∧
      (periodicNormalizedPriceCoefficients (periodicPhysicalPriceCoefficient a v p) sqrtc x).1 =
        periodicPhysicalPriceCoefficient (a+da) (v+dv) (p+dp) := by
  intro x
  let q := periodicPriceFibreAverage p
  let q' := periodicPriceFibreAverage (p+dp)
  let A := periodicPriceFibreAverage (v*p)
  let A' := periodicPriceFibreAverage ((v+dv)*(p+dp))
  have relative (u z : Z (hT := hT) (s := s)) (hu : IsUnit u) :
      (1+z*u⁻¹ʳ)*u = u+z := by
    rw [add_mul, one_mul, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have qa : q' - q = periodicPriceFibreAverage dp := by
    change periodicPriceFibreAverage (p+dp) - periodicPriceFibreAverage p = _
    rw [← periodicPriceFibreAverage_sub, add_sub_cancel_left]
  have f₀ : (1+x 0)*a = a+da := relative a da ha
  have f₁ : (1+x 1)*v = v+dv := relative v dv hv
  have f₂ : (1+x 2)*q = q' := by
    change (1+periodicPriceFibreAverage dp*q⁻¹ʳ)*q = _
    rw [← qa, relative q (q'-q) hq, add_comm, sub_add_cancel]
  have f₃ : (1+x 3)*A = A' := by
    change (1+(A'-A)*A⁻¹ʳ)*A = _
    rw [relative A (A'-A) hA, add_comm, sub_add_cancel]
  have hf : IsUnit (1+x 3) :=
    (PeriodicSobolevTimeAlgebra.isUnit_one_add_and_norm_inverse_le (x 3) hx).1
  have hu : IsUnit A' := f₃ ▸ hf.mul hA
  refine ⟨hu, ?_⟩
  have hI : (1+x 3)⁻¹ʳ = A * A'⁻¹ʳ := by
    rw [← f₃, Ring.mul_inverse_rev, ← mul_assoc, Ring.mul_inverse_cancel _ hA, one_mul]
  change ((a*v*q)*A⁻¹ʳ)*((1+x 0)*(1+x 1)*(1+x 2)*(1+x 3)⁻¹ʳ) =
    (a+da)*(v+dv)*q'*A'⁻¹ʳ
  calc
    _ = ((1+x 0)*a)*((1+x 1)*v)*((1+x 2)*q)*(A⁻¹ʳ*(1+x 3)⁻¹ʳ) := by ring
    _ = _ := by
      rw [f₀, f₁, f₂, hI, ← mul_assoc A⁻¹ʳ A A'⁻¹ʳ, Ring.inverse_mul_cancel _ hA, one_mul]

set_option maxHeartbeats 1800000 in
/-- Squaring the normalized square root recovers the normalized
diagonal coefficient on the half ball. -/
theorem periodicNormalizedPriceCoefficients_snd_sq
    (c sqrtc : Z (hT := hT) (s := s)) (x : Fin 4 → Z (hT := hT) (s := s))
    (hc : sqrtc^2 = c) (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    (periodicNormalizedPriceCoefficients c sqrtc x).2^2 =
      (periodicNormalizedPriceCoefficients c sqrtc x).1 := by
  have hf (i : Fin 4) :=
    PeriodicSobolevTimeAlgebra.fractionalPowers_mul (x i) ((hx i).trans_lt (by norm_num))
  have hU := (PeriodicSobolevTimeAlgebra.isUnit_one_add_and_norm_inverse_le (x 3) (hx 3)).1
  let r := PeriodicSobolevTimeAlgebra.sqrtOneAdd (x 3)
  let v := PeriodicSobolevTimeAlgebra.invSqrtOneAdd (x 3)
  have he : v^2 = (1+x 3)⁻¹ʳ := by
    apply hU.mul_right_inj.mp
    rw [Ring.mul_inverse_cancel _ hU, ← (hf 3).1]
    change r^2*v^2 = 1
    rw [← mul_pow, mul_comm r v, show v*r = 1 from (hf 3).2, one_pow]
  unfold periodicNormalizedPriceCoefficients
  simp only [mul_pow, hc, (hf 0).1, (hf 1).1, (hf 2).1, show
    PeriodicSobolevTimeAlgebra.invSqrtOneAdd (x 3)^2 = (1+x 3)⁻¹ʳ from he]

/-- At every time and spatial point the normalized square-root coefficient
is the positive square root of the normalized diagonal coefficient. -/
theorem eval_periodicNormalizedPriceCoefficients_snd_eq_sqrt
    (c sqrtc : Z (hT := hT) (s := s)) (x : Fin 4 → Z (hT := hT) (s := s))
    (hc : sqrtc^2 = c) (hx : ∀ i, ‖x i‖ ≤ 1/2)
    (tx : ↥(Icc 0 T) × PeriodicUnitCell)
    (hpos : 0 ≤ PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc) :
    let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) tx
    ev (periodicNormalizedPriceCoefficients c sqrtc x).2 =
      Real.sqrt (ev (periodicNormalizedPriceCoefficients c sqrtc x).1) := by
  intro ev
  have hs (i : Fin 4) :
      0 ≤ ev (PeriodicSobolevTimeAlgebra.sqrtOneAdd (x i)) := by
    have e : ev (PeriodicSobolevTimeAlgebra.sqrtOneAdd (x i)) = Real.sqrt (1 + ev (x i)) :=
      (PeriodicSobolevTimeAlgebra.eval_fractionalPowers tx (x i) ((hx i).trans_lt (by norm_num))).1
    rw [e]
    exact Real.sqrt_nonneg _
  have hi : 0 ≤ ev (PeriodicSobolevTimeAlgebra.invSqrtOneAdd (x 3)) := by
    have e : ev (PeriodicSobolevTimeAlgebra.invSqrtOneAdd (x 3)) = (Real.sqrt (1 + ev (x 3)))⁻¹ :=
      (PeriodicSobolevTimeAlgebra.eval_fractionalPowers tx (x 3) ((hx 3).trans_lt (by norm_num))).2
    rw [e]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hz : 0 ≤ ev (periodicNormalizedPriceCoefficients c sqrtc x).2 := by
    unfold periodicNormalizedPriceCoefficients
    simp only [map_mul]
    exact mul_nonneg hpos (mul_nonneg (mul_nonneg (mul_nonneg (hs 0) (hs 1)) (hs 2)) hi)
  have he := congrArg ev (periodicNormalizedPriceCoefficients_snd_sq c sqrtc x hc hx)
  rw [map_pow] at he
  rw [← he, Real.sqrt_sq hz]

/-- Fix the price coordinate and clamp the factor coordinate to the unit cell. -/
def periodicPriceFibreSlice (z : PeriodicUnitCell) (y : ℝ) : PeriodicUnitCell :=
  ⟨(z.val.1, max 0 (min y 1)), z.prop.1, le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem periodicPriceFibreSlice_continuous (z : PeriodicUnitCell) :
    Continuous (periodicPriceFibreSlice z) :=
  (continuous_const.prodMk (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _

private noncomputable def priceFibreIntegral (z : PeriodicUnitCell) : C(PeriodicUnitCell, ℝ) →L[ℝ] ℝ := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hf (f : C(PeriodicUnitCell, ℝ)) : Integrable (fun y => f (periodicPriceFibreSlice z y)) μ :=
    (f.continuous.comp (periodicPriceFibreSlice_continuous z)).integrableOn_Icc
  let I : C(PeriodicUnitCell, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f (periodicPriceFibreSlice z y) ∂μ
      map_add' := fun f g => integral_add (hf f) (hf g)
      map_smul' := fun c f => integral_smul c (fun y => f (periodicPriceFibreSlice z y)) }
  refine I.mkContinuous 1 fun f => ?_
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all μ fun y => ContinuousMap.norm_coe_le_norm f (periodicPriceFibreSlice z y))
  have hm : μ.real univ = 1 := by simp [μ, Measure.real_def, Real.volume_Icc]
  simpa only [I, LinearMap.coe_mk, AddHom.coe_mk, hm, mul_one, one_mul] using h

set_option maxHeartbeats 2300000 in
/-- At each time the lifted projection is the actual fibre integral of
the continuous representative. -/
theorem eval_periodicPriceFibreAverage
    (p : Z (hT := hT) (s := s)) (tx : ↥(Icc 0 T) × PeriodicUnitCell) :
    PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicPriceFibreAverage p) =
      ∫ y in Icc (0 : ℝ) 1,
        PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) p := by
  let E := periodicUnitSobolevToContinuous (show 2 ≤ s+1 by have hs : 4 ≤ s := Fact.out; omega)
  let Q := periodicHigherFibreProjection (s+1)
  let L := (ContinuousMap.evalCLM ℝ tx.2).comp (E.comp Q)
  let R := (priceFibreIntegral tx.2).comp E
  change L (p.toGraph.val.1 tx.1) = R (p.toGraph.val.1 tx.1)
  have he : (fun v => L v) = fun v => R v := by
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+1)).equalizer
      L.continuous R.continuous ?_
    funext w
    let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s+1)
    have er (f : smoothPeriodicFunctions 1 1) (z : PeriodicUnitCell) : E (j f) z = f.val z.val := by
      change periodicUnitSobolevH2ToContinuous (periodicSobolevHnRestrict 1 1 _ (j f)) z = _
      rw [show periodicSobolevHnRestrict 1 1 _ (j f) = _ from periodicSobolevHnRestrict_on_smooth 1 1 (show 2 ≤ s+1 by have hs : 4 ≤ s := Fact.out; omega) f,
        periodicUnitSobolevH2ToContinuous_on_smooth]
    change E (Q (j w)) tx.2 = _
    rw [show Q (j w) = j (periodicSmoothFibreAverage w) from periodicHigherFibreProjection_on_smooth _ _,
      er]
    change LSV.marginal 1 w.val tx.2.val.1 =
      ∫ y in Icc (0 : ℝ) 1, E (j w) (periodicPriceFibreSlice tx.2 y)
    unfold LSV.marginal
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [er]
    change w.val (tx.2.val.1,y) = w.val (tx.2.val.1, max 0 (min y 1))
    rw [min_eq_left hy.2, max_eq_right hy.1]
  exact congrFun he _

set_option maxHeartbeats 2300000 in
/-- The diagonal and square-root coefficients are the physical quotient
and its positive square root at every point of the perturbed state. -/
theorem eval_periodicNormalizedPriceCoefficients_physical
    (a v p da dv dp sqrtc : Z (hT := hT) (s := s))
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hc : sqrtc^2 = periodicPhysicalPriceCoefficient a v p)
    (hx : ∀ i, ‖periodicPhysicalRelativePriceIncrements a v p da dv dp i‖ ≤ 1/2)
    (tx : ↥(Icc 0 T) × PeriodicUnitCell)
    (hpos : 0 ≤ PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc) :
    let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) tx
    let x := periodicPhysicalRelativePriceIncrements a v p da dv dp
    let C := periodicNormalizedPriceCoefficients (periodicPhysicalPriceCoefficient a v p) sqrtc x
    let q := ∫ y in Icc (0 : ℝ) 1,
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) (p+dp)
    let A := ∫ y in Icc (0 : ℝ) 1,
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) ((v+dv)*(p+dp))
    let c := ev (a+da) * ev (v+dv) * q / A
    ev C.1 = c ∧ ev C.2 = Real.sqrt c := by
  intro ev x C q A c
  obtain ⟨hu, hf⟩ := periodicNormalizedPriceCoefficients_fst_eq_physical
    a v p da dv dp sqrtc ha hv hq hA (hx 3)
  let A' := periodicPriceFibreAverage ((v+dv)*(p+dp))
  have hAn : ev A' ≠ 0 := (hu.map ev.toMonoidHom).ne_zero
  have hi : ev A'⁻¹ʳ = (ev A')⁻¹ := by
    have e := congrArg (fun z : Z (hT := hT) (s := s) => ev z) (Ring.mul_inverse_cancel A' hu)
    rw [map_mul, map_one] at e
    exact (mul_left_cancel₀ hAn) (e.trans (mul_inv_cancel₀ hAn).symm)
  have he : ev C.1 = c := by
    change ev C.1 = ev (a+da) * ev (v+dv) * q / A
    rw [show C.1 = _ from hf, periodicPhysicalPriceCoefficient, div_eq_mul_inv]
    simp only [map_mul]
    change ev (a+da) * ev (v+dv) * ev (periodicPriceFibreAverage (p+dp)) * ev A'⁻¹ʳ =
      ev (a+da) * ev (v+dv) * q * A⁻¹
    have hq' : ev (periodicPriceFibreAverage (p+dp)) = q :=
      eval_periodicPriceFibreAverage (p+dp) tx
    have hA' : ev A' = A := eval_periodicPriceFibreAverage ((v+dv)*(p+dp)) tx
    rw [hq', hi, hA']
  refine ⟨he, ?_⟩
  rw [← he]
  exact eval_periodicNormalizedPriceCoefficients_snd_eq_sqrt _ _ x hc hx tx hpos

/-- The four-term periodic source in physical data coordinates about
the chosen reference state. -/
noncomputable def periodicPhysicalNonlinearSource
    (a v p ρ η b sqrtc da dv dp dρ dη db : Z (hT := hT) (s := s)) :=
  periodicNormalizedNonlinearSource (p+dp) (ρ+dρ) (η+dη) (b+db)
    (periodicPhysicalPriceCoefficient a v p) sqrtc (periodicPhysicalRelativePriceIncrements a v p da dv dp)

/-- The reference bound applies to the physical-data source on the
radius of Section 5 with the actual inverse reference fields. -/
theorem norm_periodicPhysicalNonlinearSource_le_reference
    (a v p ρ η b sqrtc da dv dp dρ dη db : Z (hT := hT) (s := s))
    {R : ℝ} (hR : R ≤ 1) (hp : ‖dp‖ ≤ R) (ha : ‖da‖ ≤ R) (hv : ‖dv‖ ≤ R)
    (hρ : ‖dρ‖ ≤ R) (hη : ‖dη‖ ≤ R) (hb : ‖db‖ ≤ R)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2) :
    ‖periodicPhysicalNonlinearSource a v p ρ η b sqrtc da dv dp dρ dη db‖ ≤
      periodicNonlinearSourceReferenceBound p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc :=
  norm_periodicNormalizedNonlinearSource_le_data_radius p v ρ η b _ sqrtc
    a⁻¹ʳ v⁻¹ʳ (periodicPriceFibreAverage p)⁻¹ʳ (periodicPriceFibreAverage (v*p))⁻¹ʳ
    dp da dv dρ dη db hR hp ha hv hρ hη hb hra hrv hrq hrA

end DufetelleMath.MathematicalFinance
