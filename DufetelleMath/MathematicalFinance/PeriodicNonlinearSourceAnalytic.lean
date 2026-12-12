import DufetelleMath.MathematicalFinance.PeriodicPhysicalNonlinearSource

/-! Real analyticity of the nonlinear source on the physical-data radius. -/

open MeasureTheory Set
open scoped ENNReal Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) :=
  Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def priceFibreAverageCLM : Z (hT := hT) (s := s) →L[ℝ] Z (hT := hT) (s := s) := by
  let P := periodicSobolevTimeZFibreProjection hT s
  let F : Z (hT := hT) (s := s) →ₗ[ℝ] Z (hT := hT) (s := s) :=
    { toFun := periodicPriceFibreAverage
      map_add' := fun u v => congrArg (fun w : periodicSobolevTimeZ hT s => (⟨w⟩ : Z (hT := hT) (s := s)))
        (map_add P u.toGraph v.toGraph)
      map_smul' := fun c u => congrArg (fun w : periodicSobolevTimeZ hT s => (⟨w⟩ : Z (hT := hT) (s := s)))
        (map_smul P c u.toGraph) }
  exact F.mkContinuous 1 fun x => (norm_periodicPriceFibreAverage_le x).trans_eq (one_mul _).symm

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def periodicTimeAlgebraSourceOperator (i : Fin 4) :
    Z (hT := hT) (s := s) →L[ℝ] Y T s := by
  let D := periodicSobolevTimeZSpatialMap hT s (periodicSobolevTimeSourceOperators s i)
  let F : Z (hT := hT) (s := s) →ₗ[ℝ] Y T s :=
    { toFun := fun q => D q.toGraph
      map_add' := fun u v => map_add D u.toGraph v.toGraph
      map_smul' := fun c u => map_smul D c u.toGraph }
  exact F.mkContinuous 1 fun w =>
    (norm_periodicSobolevTimeSourceOperator_apply_le hT s i w).trans_eq (one_mul _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The factorized source is real analytic in any analytic family of
inputs whose four relative perturbations lie in the open unit ball. -/
theorem analyticAt_periodicNormalizedNonlinearSource {e : E}
    (p ρ η b : E → Z (hT := hT) (s := s)) (c sqrtc : Z (hT := hT) (s := s))
    (x : E → Fin 4 → Z (hT := hT) (s := s))
    (hp : AnalyticAt ℝ p e) (hρ : AnalyticAt ℝ ρ e) (hη : AnalyticAt ℝ η e) (hb : AnalyticAt ℝ b e)
    (hx : ∀ i, AnalyticAt ℝ (fun z => x z i) e)
    (hu : ∀ i, ‖x e i‖ < 1) :
    AnalyticAt ℝ (fun z => periodicNormalizedNonlinearSource (p z) (ρ z) (η z) (b z) c sqrtc (x z)) e := by
  let A := Z (hT := hT) (s := s)
  have he (i : Fin 4) : x e i ∈ Metric.eball (0 : A) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    exact mem_ball_zero_iff.mpr (hu i)
  have hInv : AnalyticAt ℝ (fun z => (1 + x z 3)⁻¹ʳ) e :=
    (PeriodicSobolevTimeAlgebra.hasFPowerSeriesOnBall_inverse_one_add.analyticAt_of_mem (he 3)).comp (f := fun z : E => x z 3) (hx 3)
  have hroot (i : Fin 4) :
      AnalyticAt ℝ (fun z => PeriodicSobolevTimeAlgebra.sqrtOneAdd (x z i)) e :=
    (PeriodicSobolevTimeAlgebra.fractionalPowers_hasFPowerSeriesOnBall.1.analyticAt_of_mem (he i)).comp (f := fun z : E => x z i) (hx i)
  have hInvRoot : AnalyticAt ℝ (fun z => PeriodicSobolevTimeAlgebra.invSqrtOneAdd (x z 3)) e :=
    (PeriodicSobolevTimeAlgebra.fractionalPowers_hasFPowerSeriesOnBall.2.analyticAt_of_mem (he 3)).comp (f := fun z : E => x z 3) (hx 3)
  have ha (i : Fin 4) : AnalyticAt ℝ (fun z => 1 + x z i) e := analyticAt_const.add (hx i)
  have hC : AnalyticAt ℝ (fun z => (periodicNormalizedPriceCoefficients c sqrtc (x z)).1) e :=
    analyticAt_const.mul ((((ha 0).mul (ha 1)).mul (ha 2)).mul hInv)
  have hS : AnalyticAt ℝ (fun z => (periodicNormalizedPriceCoefficients c sqrtc (x z)).2) e :=
    analyticAt_const.mul ((((hroot 0).mul (hroot 1)).mul (hroot 2)).mul hInvRoot)
  let D (i : Fin 4) : A →L[ℝ] Y T s := periodicTimeAlgebraSourceOperator i
  have act (i : Fin 4) (q : E → A) (hq : AnalyticAt ℝ q e) :
      AnalyticAt ℝ (fun z => D i (q z)) e :=
    ((D i).analyticAt (q e)).comp hq
  exact (((act 0 _ (hC.mul hp)).add (act 1 _ (((hρ.mul hη).mul hS).mul hp))).add
      (act 2 _ ((hη.pow 2).mul hp))).sub (act 3 _ (hb.mul hp))

/-- The physical-data source on the increments of density, local variance,
factor variance, correlation, factor volatility and drift, in that order. -/
noncomputable def periodicPhysicalNonlinearSourceOnIncrements
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) (d : Fin 6 → Z (hT := hT) (s := s)) : Y T s :=
  periodicPhysicalNonlinearSource a v p ρ η b sqrtc (d 1) (d 2) (d 0) (d 3) (d 4) (d 5)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The physical-data source is real analytic throughout the increment
ball under the finite-radius inequalities of Section 5. -/
theorem analyticOnNhd_periodicPhysicalNonlinearSourceOnIncrements
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    {R : ℝ} (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2) :
    AnalyticOnNhd ℝ (periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc)
      (Metric.ball 0 R) := by
  intro d hd
  let A := Z (hT := hT) (s := s)
  let x (e : Fin 6 → A) := periodicPhysicalRelativePriceIncrements a v p (e 1) (e 2) (e 0)
  have bd (i : Fin 6) : ‖d i‖ ≤ R :=
    (norm_le_pi_norm d i).trans (mem_ball_zero_iff.mp hd).le
  have hunit (i : Fin 4) : ‖x d i‖ < 1 :=
    (norm_periodicRelativePriceIncrements_le_half p v a⁻¹ʳ v⁻¹ʳ (periodicPriceFibreAverage p)⁻¹ʳ
      (periodicPriceFibreAverage (v*p))⁻¹ʳ (d 0) (d 1) (d 2) hR (bd 0) (bd 1) (bd 2)
      hra hrv hrq hrA i).trans_lt (by norm_num)
  have ha (i : Fin 6) : AnalyticAt ℝ (fun (e : Fin 6 → A) => e i) d :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => A) i).analyticAt d
  have hb (u : A) (i : Fin 6) : AnalyticAt ℝ (fun (e : Fin 6 → A) => u + e i) d :=
    analyticAt_const.add (ha i)
  have proj (f : (Fin 6 → A) → A) (hf : AnalyticAt ℝ f d) :
      AnalyticAt ℝ (fun e => periodicPriceFibreAverage (f e)) d :=
    (priceFibreAverageCLM.analyticAt (f d)).comp hf
  have hx (i : Fin 4) : AnalyticAt ℝ (fun e => x e i) d := by
    fin_cases i
    · exact (ha 1).mul analyticAt_const
    · exact (ha 2).mul analyticAt_const
    · exact (proj _ (ha 0)).mul analyticAt_const
    · exact ((proj _ ((hb v 2).mul (hb p 0))).sub analyticAt_const).mul analyticAt_const
  exact analyticAt_periodicNormalizedNonlinearSource _ _ _ _ _ _ x
    (hb p 0) (hb ρ 3) (hb η 4) (hb b 5) hx hunit

end DufetelleMath.MathematicalFinance
