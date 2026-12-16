import DufetelleMath.MathematicalFinance.CIRSpatialPriceCommutator

/-! Uniform first-order commutator bounds for Lipschitz price coefficients. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirPhysicalIncrementGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalIncrementGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirPhysicalIncrementFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- A differentiable price representative with bounded derivative gives
a first-order translation estimate in the essential supremum norm. -/
theorem norm_cirPriceShiftCoefficient_sub_le_of_deriv {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
    (b : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) (f : ℝ × ℝ → ℝ)
    (hf : b =ᵐ[cirEnergyMeasure ν rate j heavy] f) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hd : ∀ y, Differentiable ℝ (fun x => f (x,y)))
    (hb : ∀ x y, ‖deriv (fun s => f (s,y)) x‖ ≤ Λ) :
    ‖cirPriceShiftCoefficient hν hr j h heavy b-b‖ ≤ Λ*|h| := by
  apply norm_cirPriceShiftCoefficient_sub_le hν hr j h heavy b f hf hΛ
  intro x y k
  have ht := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := fun s => f (s,y)) (fun t _ => hd y t) (fun t _ => hb t y)
    (mem_univ x) (mem_univ (x+k))
  simpa only [add_sub_cancel_left,Real.norm_eq_abs] using ht

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j h : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "T" => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j h heavy
local notation "Q" => cirClosedEnergyGraph_priceShiftDual hν hr j h heavy
local notation "shift" => cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j h heavy
local notation "score" => cirPriceShiftTestScore hν hr j h heavy

omit [IsLocallyFiniteMeasure μ] in
private theorem cirPriceShiftTestScore_defects
    (a D c L σ q : B) {M Λ : ℝ} (hh : |h| ≤ 1)
    (hL : ‖L‖ ≤ M)
    (hInc : ∀ b ∈ ({a,D,c,L,σ,q} : Set B), ‖shift b-b‖ ≤ Λ*|h|) :
    ‖score false L‖ ≤ M+1 ∧ ‖(shift a,shift D,shift c)-(a,D,c)‖ ≤ (Λ+1)*|h| ∧
      ‖score false L-L‖ ≤ (Λ+1)*|h| ∧ ‖score true σ-σ‖ ≤ (Λ+1)*|h| ∧
      ‖shift q-q‖ ≤ (Λ+1)*|h| := by
  let E := cirPriceShiftScoreCorrection ν rate j h heavy
  have hE : ‖E‖ ≤ |h| := norm_cirPriceShiftScoreCorrection_le j h heavy
  have h₀ : ‖shift L‖ ≤ M :=
    (norm_cirPriceShiftCoefficient_le (lt_trans zero_lt_one hν) hr j h heavy L).trans hL
  have h₁ : Λ*|h| ≤ (Λ+1)*|h| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith
  refine ⟨(norm_add_le _ _).trans (add_le_add h₀ (hE.trans hh)),?_,?_,?_,?_⟩
  · change max ‖shift a-a‖ (max ‖shift D-D‖ ‖shift c-c‖) ≤ _
    exact max_le ((hInc a (by simp)).trans h₁)
      (max_le ((hInc D (by simp)).trans h₁) ((hInc c (by simp)).trans h₁))
  · change ‖shift L+E-L‖ ≤ _
    rw [add_sub_right_comm,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (hInc L (by simp)) hE)
  · change ‖shift σ+0-σ‖ ≤ _
    rw [add_zero]
    exact (hInc σ (by simp)).trans h₁
  · exact (hInc q (by simp)).trans h₁

/-- The local physical form has a first-order price commutator bound for
small shifts when its six coefficient fields have bounded price increments. -/
theorem norm_cirLocalSpatialForm_priceCommutator_le_of_increment
    (a D c L σ q : B) {M Λ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hh : |h| ≤ 1)
    (hb : ‖(a,D,c)‖ ≤ M) (hL : ‖L‖ ≤ M)
    (hInc : ∀ b ∈ ({a,D,c,L,σ,q} : Set B), ‖shift b-b‖ ≤ Λ*|h|) :
    let A := cirLocalSpatialForm hν hr ξ j heavy a D c L σ q
    ‖A.comp T-(Q).comp A‖ ≤
      (cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
        (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) (M+1)*(Λ+1)*Real.exp (1/2))*|h| := by
  intro A
  obtain ⟨hL₁,hb₁,hLδ,hσδ,hqδ⟩ :=
    cirPriceShiftTestScore_defects hν hr j h heavy a D c L σ q hh hL hInc
  have hK := cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j heavy
    (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) (show 0 ≤ M+1 by positivity)
  have hExp : Real.exp (|h|/2) ≤ Real.exp (1/2) := Real.exp_le_exp.2 (by linarith)
  have hPrec := norm_cirLocalSpatialForm_priceCommutator_le hν hr ξ j h heavy a D c L σ q
    (show 0 ≤ M+1 by positivity) (show 0 ≤ (Λ+1)*|h| by positivity)
    (hb.trans (by linarith)) hL₁ hb₁ hLδ hσδ hqδ
  refine hPrec.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq ?_)
  ring

/-- The same first-order price commutator bound holds for the full
physical form including the original gamma rank-one current. -/
theorem norm_cirLinearizedSpatialForm_priceCommutator_le_of_increment
    (a D c L σ q : B) {M Λ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hh : |h| ≤ 1)
    (hb : ‖(a,D,c)‖ ≤ M) (hL : ‖L‖ ≤ M)
    (hInc : ∀ b ∈ ({a,D,c,L,σ,q} : Set B), ‖shift b-b‖ ≤ Λ*|h|) :
    let A := cirLinearizedSpatialForm hν hr ξ j heavy a D c L σ q
    ‖A.comp T-(Q).comp A‖ ≤
      (cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
        (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy) (M+1)*(Λ+1)*Real.exp (1/2))*|h| := by
  intro A
  obtain ⟨hL₁,hb₁,hLδ,hσδ,hqδ⟩ :=
    cirPriceShiftTestScore_defects hν hr j h heavy a D c L σ q hh hL hInc
  have hK := cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j heavy
    (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy) (show 0 ≤ M+1 by positivity)
  have hExp : Real.exp (|h|/2) ≤ Real.exp (1/2) := Real.exp_le_exp.2 (by linarith)
  have hPrec := norm_cirLinearizedSpatialForm_priceCommutator_le hν hr ξ j h heavy a D c L σ q
    (show 0 ≤ M+1 by positivity) (show 0 ≤ (Λ+1)*|h| by positivity)
    (hb.trans (by linarith)) hL₁ hb₁ hLδ hσδ hqδ
  refine hPrec.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq ?_)
  ring

end

end DufetelleMath.MathematicalFinance
