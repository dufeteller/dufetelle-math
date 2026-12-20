import DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel
import DufetelleMath.MathematicalFinance.CIRInverseTiltUniformTime
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import Foundations.Analysis.BochnerUniformTaylor

/-! Uniform time-increment estimates for inverse conjugation on the closed energy graph. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirInverseTiltOperatorGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirInverseTiltOperatorSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "D" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "K" => Real.sqrt (2*(ν+1)/rate+4/rate^2)

private noncomputable def axis : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 (2 : Fin 3) (1 : ℝ))

private noncomputable abbrev damp (a y : ℝ) := Real.exp ((-a/2)*y)
private noncomputable abbrev slope (a y : ℝ) := (-a/2)*damp a y

private theorem inverseTilt_graph_ae (α : ℝ) (hα : 0 ≤ α) (u : V) :
    (cirEnergyGraph_inverseTilt hν hr j heavy α hα u).val =ᵐ[μ] fun z =>
      damp α z.2 • u.val z+axis (slope α z.2*(D u z)) := by
  unfold cirEnergyGraph_inverseTilt
  refine EventuallyEq.trans (cirClosedEnergyGraph_mulFactor_ae hν hr j heavy _ _ _ _ u) ?_
  have hD (y : ℝ) : HasDerivAt (damp α) (slope α y) y := by
    have hLinear : HasDerivAt (fun x : ℝ => (-α/2)*x) (-α/2) y := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul (-α/2)
    exact hLinear.exp.congr_deriv (mul_comm _ _)
  filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z hz
  change D u z = Real.sqrt z.2*S u z at hz
  change damp α z.2 • u.val z+axis (deriv (damp α) z.2*Real.sqrt z.2*S u z) =
    damp α z.2 • u.val z+axis (slope α z.2*(D u z))
  rw [(hD z.2).deriv,hz,mul_assoc]

/-- At positive tilts, both physical weights have the same energy
operator norm increment bound, independent of price localization. -/
theorem norm_cirEnergyGraph_inverseTilt_sub_le {d A α β : ℝ} (hd : 0 < d)
    (ha : α ∈ Icc d A) (hb : β ∈ Icc d A) :
    ‖cirEnergyGraph_inverseTilt hν hr j heavy α (hd.le.trans ha.1)-
      cirEnergyGraph_inverseTilt hν hr j heavy β (hd.le.trans hb.1)‖ ≤
      (1/d+(1/2+A/(2*d))*K)*|α-β| := by
  have hA : 0 ≤ A := hd.le.trans (ha.1.trans ha.2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let M := (1/d+(1/2+A/(2*d))*K)*|α-β|
  refine ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ M by dsimp only [M]; positivity) fun u => ?_
  let U := cirEnergyGraph_inverseTilt hν hr j heavy α (hd.le.trans ha.1) u
  let W := cirEnergyGraph_inverseTilt hν hr j heavy β (hd.le.trans hb.1) u
  let f (z : ℝ × ℝ) := damp α z.2-damp β z.2
  let g (z : ℝ × ℝ) := slope α z.2-slope β z.2
  let B := |α-β| / d
  let C := (1/2+A/(2*d))*|α-β|
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hDamp (a y : ℝ) : damp a y = Real.exp (-a*y/2) :=
    congrArg Real.exp (by change (-a/2)*y = -a*y/2; ring)
  have hf : ∀ᵐ z ∂μ, ‖f z‖ ≤ B := (cirEnergyMeasure_ae_factor_pos hν j heavy).mono fun z hz => by
    change ‖damp α z.2-damp β z.2‖ ≤ B
    rw [hDamp,hDamp,Real.norm_eq_abs]
    exact cirInverseTilt_multiplier_increment_le hd hz.le ha.1 hb.1
  have hg : ∀ᵐ z ∂μ, ‖g z‖ ≤ C := (cirEnergyMeasure_ae_factor_pos hν j heavy).mono fun z hz => by
    change ‖(-α/2)*damp α z.2-(-β/2)*damp β z.2‖ ≤ C
    rw [hDamp,hDamp,Real.norm_eq_abs]
    exact cirInverseTilt_factorDerivative_increment_le hd hz.le ha hb
  have hfLp : MemLp f ⊤ μ := memLp_top_of_bound (by dsimp only [f,damp]; fun_prop) B hf
  have hgLp : MemLp g ⊤ μ := memLp_top_of_bound (by dsimp only [g,slope,damp]; fun_prop) C hg
  let F := hfLp.toLp f
  let G := hgLp.toLp g
  let P := (axis).compLpL 2 μ
  have hP₀ : ‖axis‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖x • (PiLp.single 2 (2 : Fin 3) (1 : ℝ) : E)‖ ≤ 1*‖x‖
    rw [norm_smul,PiLp.norm_single,norm_one,mul_one,one_mul]
  have hP : ‖P‖ ≤ 1 := (ContinuousLinearMap.norm_compLpL_le (axis)).trans hP₀
  let X := bochnerScalarMul F u.val
  let Y := bochnerScalarMul G (D u)
  have he : U.val-W.val = X+P Y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub U.val W.val,Lp.coeFn_add X (P Y),
      inverseTilt_graph_ae hν hr j heavy α (hd.le.trans ha.1) u,
      inverseTilt_graph_ae hν hr j heavy β (hd.le.trans hb.1) u,
      bochnerScalarMul_ae F u.val,bochnerScalarMul_ae G (D u),
      (axis).coeFn_compLpL Y,hfLp.coeFn_toLp,hgLp.coeFn_toLp]
      with z hSub hAdd hU hW hX hY hPRep hF hG
    change P Y z = axis (Y z) at hPRep
    change X z = F z • u.val z at hX
    change Y z = G z • D u z at hY
    rw [hSub,hAdd,Pi.sub_apply,Pi.add_apply,hU,hW,hX,hPRep,hY,hF,hG,smul_eq_mul]
    dsimp only [f,g]
    rw [sub_smul,sub_mul,map_sub]
    abel
  have hFn : ‖F‖ ≤ B := by
    apply norm_boundedBochnerClass_le F hB
    filter_upwards [hfLp.coeFn_toLp,hf] with z hz ha'
    exact (congrArg norm hz).le.trans ha'
  have hGn : ‖G‖ ≤ C := by
    apply norm_boundedBochnerClass_le G hC
    filter_upwards [hgLp.coeFn_toLp,hg] with z hz hb'
    exact (congrArg norm hz).le.trans hb'
  have hDn : ‖D u‖ ≤ K*‖u‖ :=
    ((D).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false) (norm_nonneg u))
  have hXn : ‖X‖ ≤ B*‖u‖ := (norm_bochnerScalarMul_le F u.val).trans
    (mul_le_mul_of_nonneg_right hFn (norm_nonneg _))
  have hYn : ‖Y‖ ≤ C*(K*‖u‖) := (norm_bochnerScalarMul_le G (D u)).trans
    (mul_le_mul hGn hDn (norm_nonneg _) hC)
  change ‖U.val-W.val‖ ≤ M*‖u‖
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hXn
    (((P.le_of_opNorm_le hP Y).trans_eq (one_mul _)).trans hYn)).trans_eq ?_)
  dsimp only [M,B,C]
  ring

end DufetelleMath.MathematicalFinance
