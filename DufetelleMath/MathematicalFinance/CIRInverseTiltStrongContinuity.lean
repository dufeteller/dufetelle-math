import DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel
import Foundations.Analysis.BochnerSquareDominatedConvergence

/-! Strong continuity of the inverse gamma tilt, including zero tilt. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2700000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Z" => EuclideanSpace ℝ (Fin 3)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "D" => cirClosedEnergyGraph_hardyMul hν hr j heavy false

private noncomputable def axis : ℝ →L[ℝ] Z :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 (2 : Fin 3) (1 : ℝ))

private noncomputable abbrev damp (α y : ℝ) := Real.exp ((-α/2)*y)

private theorem continuous_damp_jet (y z : ℝ) (u : Z) : Continuous
    (fun r : ℝ => damp r y • u+axis ((-r/2)*damp r y*z)) := by
  have hscale : Continuous (fun r : ℝ => -r/2) := continuous_id.neg.div_const 2
  have hExp : Continuous (fun r : ℝ => damp r y) := Real.continuous_exp.comp (hscale.mul_const y)
  exact (hExp.smul (continuous_const (y := u))).add
    (axis.continuous.comp ((hscale.mul hExp).mul_const z))

/-- The exponentially conjugated state's physical inverse tilt is strongly
continuous for each fixed energy state on all nonnegative tilts. -/
theorem continuous_cirEnergyGraph_inverseTilt_apply (u : V) :
    Continuous (fun α : Ici (0 : ℝ) => cirEnergyGraph_inverseTilt hν hr j heavy α.val α.property u) := by
  let E (α : Ici (0 : ℝ)) := cirEnergyGraph_inverseTilt hν hr j heavy α.val α.property u
  let f (α : Ici (0 : ℝ)) (z : ℝ × ℝ) := damp α.val z.2 • u.val z+
    axis ((-α.val/2)*damp α.val z.2*(D u z))
  have hf (α : Ici (0 : ℝ)) : f α =ᵐ[μe] (E α).val := by
    change f α =ᵐ[μe] (cirEnergyGraph_inverseTilt hν hr j heavy α.val α.property u).val
    unfold cirEnergyGraph_inverseTilt
    refine EventuallyEq.trans ?_ (cirClosedEnergyGraph_mulFactor_ae hν hr j heavy _ _ _ _ u).symm
    have hdiff (y : ℝ) : HasDerivAt (damp α.val) ((-α.val/2)*damp α.val y) y := by
      have hd : HasDerivAt (fun x : ℝ => (-α.val/2)*x) (-α.val/2) y := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul (-α.val/2)
      exact hd.exp.congr_deriv (mul_comm _ _)
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z hz
    change (D u) z = Real.sqrt z.2*S u z at hz
    change f α z = damp α.val z.2 • u.val z+axis
      (deriv (damp α.val) z.2*Real.sqrt z.2*S u z)
    rw [(hdiff z.2).deriv]
    dsimp only [f]
    rw [hz,← mul_assoc]
  rw [continuous_iff_continuousAt]
  intro α
  apply tendsto_subtype_rng.mpr
  let C := (α.val+1)/2*‖axis‖
  let W (z : ℝ × ℝ) := ‖u.val z‖+C*‖D u z‖+‖(E α).val z‖
  have hC : 0 ≤ C := by
    have hp : (0 : ℝ) ≤ α.val := α.property
    dsimp only [C]
    positivity
  have hw : MemLp W 2 μe := ((Lp.memLp u.val).norm.add
    ((Lp.memLp (D u)).norm.const_mul C)).add (Lp.memLp (E α).val).norm
  have hi : Integrable (fun z => W z^2) μe := hw.integrable_sq
  apply tendsto_Lp_two_of_dominated_convergence (fun a => (E a).val) (E α).val f (fun z => W z^2) hf hi
  · have hs : ∀ᶠ a : Ici (0 : ℝ) in 𝓝 α, a.val ≤ α.val+1 :=
      (continuous_subtype_val.continuousAt.eventually (gt_mem_nhds (lt_add_one α.val))).mono fun _ ht => ht.le
    filter_upwards [hs] with a ha
    filter_upwards [cirEnergyMeasure_ae_factor_pos hν j heavy] with z hz
    have hnon : 0 ≤ a.val := a.property
    have hExp : ‖damp a.val z.2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le
    have hB : ‖(-a.val/2)*damp a.val z.2‖ ≤ (α.val+1)/2 := by
      rw [norm_mul,Real.norm_of_nonpos (by linarith : -a.val/2 ≤ 0),neg_div,neg_neg]
      exact (mul_le_of_le_one_right (by positivity) hExp).trans (div_le_div_of_nonneg_right ha (by norm_num))
    have hF : ‖f a z‖ ≤ ‖u.val z‖+C*‖D u z‖ := by
      apply (norm_add_le _ _).trans
      refine add_le_add ?_ ?_
      · rw [norm_smul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (norm_nonneg (u.val z))
      · have hb := axis.le_opNorm (((-a.val/2)*damp a.val z.2)*(D u z))
        rw [norm_mul] at hb
        exact hb.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
          (norm_nonneg axis)).trans_eq (by dsimp only [C]; ring))
    let y : Z := (E α).val z
    let x : Z := f a z
    have hb' : ‖x-y‖ ≤ W z := calc
      _ ≤ ‖x‖+‖y‖ := norm_sub_le x y
      _ ≤ _ := add_le_add_left hF ‖y‖
    change ‖x-y‖^2 ≤ W z^2
    exact pow_le_pow_left₀ (norm_nonneg (x-y)) hb' 2
  · filter_upwards [hf α] with z hz
    rw [← hz]
    let val (r : Ici (0 : ℝ)) : ℝ := r.val
    have hv : Continuous val := continuous_subtype_val
    have hs : Continuous (f · z) := (continuous_damp_jet z.2 (D u z) (u.val z)).comp hv
    exact hs.continuousAt

end DufetelleMath.MathematicalFinance
