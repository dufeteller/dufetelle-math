import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-! Likelihood ratios and mean changes under an exponential tilt of a gamma factor. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Exponential tilting of a gamma density lowers its rate by the
tilt and yields the stated exact normalization. -/
theorem gammaPDFReal_expTilt_eq {ν rate α y : ℝ}
    (hr : 0 < rate) (hR : 0 < rate-α) (hy : 0 ≤ y) :
    Real.exp (α*y)*gammaPDFReal ν rate y =
      (rate/(rate-α))^ν*gammaPDFReal ν (rate-α) y := by
  simp only [gammaPDFReal,ite_eq_left hy]
  rw [Real.div_rpow hr.le hR.le]
  have hE : Real.exp (α*y)*Real.exp (-(rate*y)) = Real.exp (-((rate-α)*y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : (rate-α)^ν ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  calc
    _ = (rate^ν/Real.Gamma ν * y^(ν-1))*
        (Real.exp (α*y)*Real.exp (-(rate*y))) := by ring
    _ = _ := by rw [hE]; field_simp

/-- The square density ratio used in the moving gamma energy test
is a constant times a gamma density of order one lower than the
reference shape. This holds on the common positive support. -/
theorem gammaPDFReal_sq_div_sizeBiasedTilt_eq {ν rate α y : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (hR : 0 < rate-α) (hS : 0 < rate+α) (hy : 0 < y) :
    (gammaPDFReal ν rate y)^2 / gammaPDFReal (ν+1) (rate-α) y =
      (ν/(ν-1)*(rate/(rate-α))^(ν+1)*(rate/(rate+α))^(ν-1))*
        gammaPDFReal (ν-1) (rate+α) y := by
  simp only [gammaPDFReal,ite_eq_left hy.le]
  rw [Real.div_rpow hr.le hR.le,Real.div_rpow hr.le hS.le]
  have hE : (Real.exp (-(rate*y)))^2 =
      Real.exp (-((rate-α)*y))*Real.exp (-((rate+α)*y)) := by
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hY : (y^(ν-1))^2 = y^(ν+1-1)*y^(ν-1-1) := by
    rw [pow_two,← Real.rpow_add hy,← Real.rpow_add hy]
    congr 1
    ring
  have hRate : (rate^ν)^2 = rate^(ν+1)*rate^(ν-1) := by
    rw [pow_two,← Real.rpow_add hr,← Real.rpow_add hr]
    congr 1
    ring
  have hΓ₁ : Real.Gamma (ν+1) = ν*Real.Gamma ν :=
    Real.Gamma_add_one (by linarith : ν ≠ 0)
  have hΓ₂ : Real.Gamma ν = (ν-1)*Real.Gamma (ν-1) := by
    have hh := Real.Gamma_add_one (by linarith : ν-1 ≠ 0)
    simpa only [sub_add_cancel] using hh
  have hPositive : 0 < Real.Gamma (ν-1) := Real.Gamma_pos_of_pos (by linarith)
  have hyPow := (Real.rpow_pos_of_pos hy (ν+1-1)).ne'
  have hRatePow₁ := (Real.rpow_pos_of_pos hR (ν+1)).ne'
  have hRatePow₂ := (Real.rpow_pos_of_pos hS (ν-1)).ne'
  rw [mul_pow,mul_pow,div_pow,hRate,hY,hE,hΓ₁,hΓ₂]
  field_simp [hPositive.ne',hyPow,hRatePow₁,hRatePow₂,show ν-1 ≠ 0 by linarith,
    show ν ≠ 0 by linarith,(Real.exp_pos (-((rate-α)*y))).ne']

/-- The gamma density ratios in the tilted horizontal coercivity
test have an explicit common bound throughout the initial tilt
range. In particular the zero-tilt constant is ν/(ν−1). -/
theorem integral_gammaPDFReal_sq_div_sizeBiasedTilt
    {ν rate α : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hα : 0 ≤ α) (hA : α ≤ rate/4) :
    let J := ∫ y in Ioi (0 : ℝ),
      (gammaPDFReal ν rate y)^2 / gammaPDFReal (ν+1) (rate-α) y
    J = ν/(ν-1)*(rate/(rate-α))^(ν+1)*(rate/(rate+α))^(ν-1) ∧
      J ≤ ν/(ν-1)*(4/3:ℝ)^(ν+1) := by
  intro J
  let C := ν/(ν-1)*(rate/(rate-α))^(ν+1)*(rate/(rate+α))^(ν-1)
  have hR : 0 < rate-α := by linarith
  have hS : 0 < rate+α := by linarith
  have hJ : J = C := calc
    _ = ∫ y in Ioi (0 : ℝ), C*gammaPDFReal (ν-1) (rate+α) y :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy =>
        gammaPDFReal_sq_div_sizeBiasedTilt_eq hν hr hR hS hy
    _ = C := by
      have hShape : 0 < ν-1 := by linarith
      have hPdf : (∫ y in Ioi (0 : ℝ), gammaPDFReal (ν-1) (rate+α) y) = 1 := calc
        _ = ∫ y in Ioi (0 : ℝ),
            ((rate+α)^(ν-1)/Real.Gamma (ν-1))*(y^(ν-1-1)*Real.exp (-((rate+α)*y))) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y hy
          simp only [gammaPDFReal,ite_eq_left ((show 0 < y from hy).le),mul_assoc]
        _ = 1 := by
          rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hShape hS,
            Real.div_rpow zero_le_one hS.le,Real.one_rpow]
          field_simp [(Real.Gamma_pos_of_pos hShape).ne',(Real.rpow_pos_of_pos hS _).ne']
      rw [integral_const_mul,hPdf,mul_one]
  refine ⟨hJ,?_⟩
  rw [hJ]
  have h₁ : rate/(rate-α) ≤ (4/3 : ℝ) := (div_le_iff₀ hR).2 (by linarith)
  have h₂ : rate/(rate+α) ≤ 1 := (div_le_iff₀ hS).2 (by linarith)
  have hP := Real.rpow_le_rpow (div_nonneg hr.le hR.le) h₁ (by linarith : 0 ≤ ν+1)
  have hQ : (rate/(rate+α))^(ν-1) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr.le hS.le) h₂ (by linarith)
  have hConst : 0 ≤ ν/(ν-1) := by positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hP hConst) hQ (by positivity) (by positivity)).trans_eq
    (mul_one _)

/-- The original gamma-normalized factor mean under a positive
exponential tilt. The normalized factor is ν⁻¹ rate times y. -/
theorem gammaPDFReal_tilted_normalizedFactor
    {ν rate α y : ℝ} (hν : 0 < ν)
    (hr : 0 < rate) (hR : 0 < rate-α) (hy : 0 < y) :
    (rate*y/ν)*gammaPDFReal ν (rate-α) y =
      (rate/(rate-α))*gammaPDFReal (ν+1) (rate-α) y := by
  simp only [gammaPDFReal,ite_eq_left hy.le,show ν+1-1 = ν by ring]
  rw [Real.Gamma_add_one hν.ne',Real.rpow_add hR,Real.rpow_one]
  have hyPow : y * y^(ν-1) = y^ν := by
    conv_lhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    congr 1
    ring
  calc
    _ = rate/ν*((rate-α)^ν/Real.Gamma ν)*(y*y^(ν-1))*Real.exp (-((rate-α)*y)) := by ring
    _ = _ := by rw [hyPow]; field_simp [(Real.Gamma_pos_of_pos hν).ne',hR.ne',hν.ne']

/-- The reference-weighted square likelihood ratio of the tilted
law reduces to one further normalized gamma density. -/
theorem gammaPDFReal_sq_div_tilt_weighted
    {ν rate α y : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (hR : 0 < rate-α) (hS : 0 < rate+α) (hy : 0 < y) :
    (rate*y/ν)*(gammaPDFReal ν rate y)^2/gammaPDFReal ν (rate-α) y =
      ((rate/(rate+α))*(rate/(rate-α))^ν*(rate/(rate+α))^ν)*
        gammaPDFReal (ν+1) (rate+α) y := by
  simp only [gammaPDFReal,ite_eq_left hy.le,show ν+1-1 = ν by ring]
  rw [Real.Gamma_add_one hν.ne',Real.rpow_add hS,Real.rpow_one,
    Real.div_rpow hr.le hR.le,Real.div_rpow hr.le hS.le]
  have hE : (Real.exp (-(rate*y)))^2 =
      Real.exp (-((rate-α)*y))*Real.exp (-((rate+α)*y)) := by
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hY : y * y^(ν-1) = y^ν := by
    conv_lhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    congr 1
    ring
  let D := Real.Gamma ν
  have hD : D ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hRP := (Real.rpow_pos_of_pos hR ν).ne'
  have hSP := (Real.rpow_pos_of_pos hS ν).ne'
  have hyP := (Real.rpow_pos_of_pos hy (ν-1)).ne'
  have hExp := (Real.exp_pos (-((rate-α)*y))).ne'
  rw [mul_pow,mul_pow,div_pow,hE,pow_two]
  calc
    _ = (rate * (rate^ν)^2 * (y*y^(ν-1)) *
        Real.exp (-((rate+α)*y)))/(ν*D*(rate-α)^ν) := by
      change _ = (rate*(rate^ν)^2*(y*y^(ν-1))*Real.exp (-((rate+α)*y)))/(ν*Real.Gamma ν*(rate-α)^ν)
      field_simp [hν.ne',hD,hRP,hyP,hExp]
    _ = _ := by
      rw [hY]
      dsimp only [D]
      field_simp [hν.ne',hS.ne',hD,hRP,hSP]

/-- The scalar correction coming from replacing the original mean by
the tilted mean vanishes uniformly as the maximum tilt goes to zero. -/
theorem exists_uniform_small_tiltedGammaMeanCorrection
    {ν rate : ℝ} (hr : 0 < rate) {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ rate/4 ∧ ∀ α ∈ Icc 0 α₀,
      |(rate/(rate+α))*(rate/(rate-α))^ν*(rate/(rate+α))^ν-(rate-α)/rate| ≤ ε := by
  let f := fun α : ℝ =>
    (rate/(rate+α))*(rate/(rate-α))^ν*(rate/(rate+α))^ν-(rate-α)/rate
  have c₁ : ContinuousAt (fun α => rate/(rate+α)) 0 :=
    continuousAt_const.div (continuous_const.add continuous_id).continuousAt (by simpa using hr.ne')
  have c₂ : ContinuousAt (fun α => rate/(rate-α)) 0 :=
    continuousAt_const.div (continuous_const.sub continuous_id).continuousAt (by simpa using hr.ne')
  have hC : ContinuousAt f 0 := by
    have h₁ := c₁.rpow_const (p := ν) (Or.inl (by simp [hr.ne']))
    have h₂ := c₂.rpow_const (p := ν) (Or.inl (by simp [hr.ne']))
    exact ((c₁.mul h₂).mul h₁).sub
      (((continuous_const.sub continuous_id).div_const rate).continuousAt)
  have hzero : f 0 = 0 := by
    simp [f,hr.ne']
  have hNear : ∀ᶠ α in 𝓝 (0 : ℝ), |f α| < ε := by
    have h := hC.norm.eventually_lt_const (by simpa only [hzero,norm_zero] using hε)
    simpa only [Real.norm_eq_abs] using h
  obtain ⟨δ,hδ,hAll⟩ := Metric.eventually_nhds_iff.mp hNear
  let α₀ := min (δ/2) (rate/4)
  refine ⟨α₀,lt_min (by positivity) (by positivity),min_le_right _ _,fun α hα => ?_⟩
  have hNearα : dist α 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hα.1]
    exact hα.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  exact (hAll hNearα).le

/-- The gamma density over its positive half-line has unit integral. -/
theorem integral_gammaPDFReal_positive_eq_one {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) :
    (∫ y in Ioi (0 : ℝ), gammaPDFReal ν rate y) = 1 := calc
  _ = ∫ y in Ioi (0 : ℝ), (rate^ν/Real.Gamma ν)*(y^(ν-1)*Real.exp (-(rate*y))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [gammaPDFReal,ite_eq_left (show 0 ≤ y from (show 0 < y from hy).le),mul_assoc]
  _ = 1 := by
    rw [integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi hν hr,
      Real.div_rpow zero_le_one hr.le,Real.one_rpow]
    field_simp [(Real.Gamma_pos_of_pos hν).ne',(Real.rpow_pos_of_pos hr _).ne']

/-- On a moving gamma pivot the exact squared error of the rank-one
reference mean is the corresponding scalar analytic correction.
It converges uniformly to zero as the maximum tilt shrinks. -/
theorem gammaTilt_referenceMeanError
    {ν rate α : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hR : 0 < rate-α) (hS : 0 < rate+α) :
    IntegrableOn (fun y => (rate*y/ν)*gammaPDFReal ν (rate-α) y *
      (gammaPDFReal ν rate y / gammaPDFReal ν (rate-α) y-(rate-α)/rate)^2) (Ioi (0 : ℝ)) ∧
      (∫ y in Ioi (0 : ℝ), (rate*y/ν)*gammaPDFReal ν (rate-α) y *
        (gammaPDFReal ν rate y / gammaPDFReal ν (rate-α) y-(rate-α)/rate)^2) =
        (rate/(rate+α))*(rate/(rate-α))^ν*(rate/(rate+α))^ν-(rate-α)/rate := by
  let S := volume.restrict (Ioi (0 : ℝ))
  let π := gammaPDFReal ν rate
  let P := gammaPDFReal ν (rate-α)
  let m := fun y : ℝ => rate*y/ν
  let d := (rate-α)/rate
  let C := (rate/(rate+α))*(rate/(rate-α))^ν*(rate/(rate+α))^ν
  have hE : ∀ᵐ y ∂S, 0 < y :=
    self_mem_ae_restrict (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hπ (y : ℝ) (hy : 0 < y) : m y*π y = gammaPDFReal (ν+1) rate y := by
    have h := gammaPDFReal_tilted_normalizedFactor
      (α := 0) hν hr (by simpa using hr) hy
    simpa [m,π,hr.ne'] using h
  have hP (y : ℝ) (hy : 0 < y) :
      m y*P y = (rate/(rate-α))*gammaPDFReal (ν+1) (rate-α) y :=
    gammaPDFReal_tilted_normalizedFactor hν hr hR hy
  have hC (y : ℝ) (hy : 0 < y) :
      m y*(π y)^2/P y = C*gammaPDFReal (ν+1) (rate+α) y :=
    gammaPDFReal_sq_div_tilt_weighted hν hr hR hS hy
  have hIπ : (∫ y, m y*π y ∂S) = 1 := by
    rw [integral_congr_ae (hE.mono fun y hy => hπ y hy)]
    exact integral_gammaPDFReal_positive_eq_one (by positivity) hr
  have hIP : (∫ y, m y*P y ∂S) = rate/(rate-α) := by
    rw [integral_congr_ae (hE.mono fun y hy => hP y hy),integral_const_mul]
    rw [integral_gammaPDFReal_positive_eq_one (by positivity) hR,mul_one]
  have hIC : (∫ y, m y*(π y)^2/P y ∂S) = C := by
    rw [integral_congr_ae (hE.mono fun y hy => hC y hy),integral_const_mul]
    rw [integral_gammaPDFReal_positive_eq_one (by positivity) hS,mul_one]
  have hI₁ : Integrable (fun y => m y*π y) S := by
    by_contra h
    rw [integral_undef h] at hIπ
    norm_num at hIπ
  have hI₂ : Integrable (fun y => m y*P y) S := by
    by_contra h
    rw [integral_undef h] at hIP
    exact (div_pos hr hR).ne' hIP.symm
  have hI₃ : Integrable (fun y => m y*(π y)^2/P y) S := by
    by_contra h
    rw [integral_undef h] at hIC
    have hpos : 0 < C := by dsimp only [C]; positivity
    exact hpos.ne' hIC.symm
  have he : (fun y => m y*P y*(π y/P y-d)^2) =ᵐ[S]
      fun y => m y*(π y)^2/P y - (2*d)*(m y*π y)+d^2*(m y*P y) := by
    filter_upwards [hE] with y hy
    have hPy : 0 < P y := by
      change 0 < gammaPDFReal ν (rate-α) y
      simp only [gammaPDFReal,ite_eq_left (show 0 ≤ y from (show 0 < y from hy).le)]
      exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hR _) (Real.Gamma_pos_of_pos hν))
        (Real.rpow_pos_of_pos hy _)) (Real.exp_pos _)
    change m y*P y*(π y/P y-d)^2 =
      m y*(π y)^2/P y - (2*d)*(m y*π y)+d^2*(m y*P y)
    field_simp [hPy.ne']
    ring
  let a := fun y => m y*(π y)^2/P y
  let b := fun y => (2*d)*(m y*π y)
  let c := fun y => d^2*(m y*P y)
  have he' : (fun y => m y*P y*(π y/P y-d)^2) =ᵐ[S] a-b+c := he
  have ha : Integrable a S := hI₃
  have hb : Integrable b S := hI₁.const_mul _
  have hc : Integrable c S := hI₂.const_mul _
  have hsum :
      (∫ y, (a-b+c) y ∂S) = (∫ y, (a-b) y ∂S)+(∫ y, c y ∂S) :=
    integral_add (ha.sub hb) hc
  have hsub : (∫ y, (a-b) y ∂S) = (∫ y, a y ∂S)-(∫ y, b y ∂S) :=
    integral_sub ha hb
  refine ⟨((ha.sub hb).add hc).congr he'.symm,?_⟩
  change (∫ y, m y*P y*(π y/P y-d)^2 ∂S) = C-d
  rw [integral_congr_ae he',hsum,hsub]
  dsimp only [a,b,c]
  rw [integral_const_mul,integral_const_mul,hIπ,hIP,hIC]
  dsimp only [d]
  field_simp [hr.ne',hR.ne']
  ring

theorem exists_gammaTilt_referenceMeanError_uniform_le
    {ν rate ε : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ rate/4 ∧ ∀ α ∈ Icc 0 α₀,
      (∫ y in Ioi (0 : ℝ), (rate*y/ν)*gammaPDFReal ν (rate-α) y *
        (gammaPDFReal ν rate y / gammaPDFReal ν (rate-α) y-(rate-α)/rate)^2) ≤ ε := by
  obtain ⟨α₀,ha,hA,h⟩ := exists_uniform_small_tiltedGammaMeanCorrection
    (ν := ν) hr hε
  refine ⟨α₀,ha,hA,fun α hα => ?_⟩
  have hR : 0 < rate-α := by linarith only [hr,hα.2,hA]
  have hS : 0 < rate+α := by linarith only [hr,hα.1]
  rw [(gammaTilt_referenceMeanError hν hr hR hS).2]
  exact (le_abs_self _).trans (h α hα)

private theorem integral_weighted_pairing_sq_le
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (W f g : Y → ℝ)
    (hW : AEStronglyMeasurable W μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hW₀ : ∀ᵐ y ∂μ, 0 ≤ W y)
    (hF : Integrable (fun y => W y*(f y)^2) μ)
    (hG : Integrable (fun y => W y*(g y)^2) μ) :
    (∫ y, W y*f y*g y ∂μ)^2 ≤
      (∫ y, W y*(f y)^2 ∂μ)*(∫ y, W y*(g y)^2 ∂μ) := by
  let a := fun y => Real.sqrt (W y)*f y
  let b := fun y => Real.sqrt (W y)*g y
  have hW' := Real.continuous_sqrt.comp_aestronglyMeasurable hW
  have haa : AEStronglyMeasurable a μ := hW'.mul hf
  have hba : AEStronglyMeasurable b μ := hW'.mul hg
  have haeq : (fun y => (a y)^2) =ᵐ[μ] fun y => W y*(f y)^2 :=
    hW₀.mono fun y hy => by change (Real.sqrt (W y)*f y)^2 = _; rw [mul_pow,Real.sq_sqrt hy]
  have hbeq : (fun y => (b y)^2) =ᵐ[μ] fun y => W y*(g y)^2 :=
    hW₀.mono fun y hy => by change (Real.sqrt (W y)*g y)^2 = _; rw [mul_pow,Real.sq_sqrt hy]
  have ha := (memLp_two_iff_integrable_sq haa).mpr (hF.congr haeq.symm)
  have hb := (memLp_two_iff_integrable_sq hba).mpr (hG.congr hbeq.symm)
  have ha' : MemLp (fun y => |a y|) 2 μ := MemLp.ae_eq (ae_of_all _ fun _ => rfl) ha.abs
  have hb' : MemLp (fun y => |b y|) 2 μ := MemLp.ae_eq (ae_of_all _ fun _ => rfl) hb.abs
  have hCS : (∫ y, |a y| * |b y| ∂μ) ≤
      Real.sqrt (∫ y, (a y)^2 ∂μ)*Real.sqrt (∫ y, (b y)^2 ∂μ) := by
    simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (ae_of_all μ fun y => abs_nonneg (a y)) (ae_of_all μ fun y => abs_nonneg (b y))
        (by simpa using ha') (by simpa using hb')
  have hAbseq : (fun y => W y*f y*g y) =ᵐ[μ] fun y => a y*b y := hW₀.mono fun y hy => by
    change W y*f y*g y = (Real.sqrt (W y)*f y)*(Real.sqrt (W y)*g y)
    rw [show (Real.sqrt (W y)*f y)*(Real.sqrt (W y)*g y) =
      (Real.sqrt (W y))^2*f y*g y by ring,Real.sq_sqrt hy]
  have hAbs : |∫ y, W y*f y*g y ∂μ| ≤
      Real.sqrt (∫ y, (a y)^2 ∂μ)*Real.sqrt (∫ y, (b y)^2 ∂μ) := calc
    _ = |∫ y, a y*b y ∂μ| := by rw [integral_congr_ae hAbseq]
    _ ≤ ∫ y, |a y*b y| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := by simp_rw [abs_mul]; exact hCS
  have hs := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    integral_congr_ae haeq,integral_congr_ae hbeq] at hs
  exact hs

/-- The original and tilted weighted means differ by at most an
arbitrarily small multiple of the same tilted horizontal norm,
uniformly over tilts in a sufficiently short fixed range. -/
theorem exists_gammaTilt_mean_switch_budget
    {ν rate ε : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ rate/4 ∧ ∀ α ∈ Icc 0 α₀, ∀ f : ℝ → ℝ,
      let W := fun y => (rate*y/ν)*gammaPDFReal ν (rate-α) y
      AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) →
      IntegrableOn (fun y => (rate*y/ν)*gammaPDFReal ν rate y*f y) (Ioi (0 : ℝ)) →
      IntegrableOn (fun y => gammaPDFReal (ν+1) (rate-α) y*f y) (Ioi (0 : ℝ)) →
      IntegrableOn (fun y => W y*(f y)^2) (Ioi (0 : ℝ)) →
      ((∫ y in Ioi (0 : ℝ), (rate*y/ν)*gammaPDFReal ν rate y*f y)-
        (∫ y in Ioi (0 : ℝ), gammaPDFReal (ν+1) (rate-α) y*f y))^2 ≤
          ε*(∫ y in Ioi (0 : ℝ), W y*(f y)^2) := by
  obtain ⟨α₀,ha,hA,hSmall⟩ := exists_uniform_small_tiltedGammaMeanCorrection
    (ν := ν) hr hε
  refine ⟨α₀,ha,hA,?_⟩
  intro α hα f W hf hOld hNew hF
  let S := volume.restrict (Ioi (0 : ℝ))
  let m := fun y : ℝ => rate*y/ν
  let π := gammaPDFReal ν rate
  let P := gammaPDFReal ν (rate-α)
  let K := gammaPDFReal (ν+1) (rate-α)
  let d := (rate-α)/rate
  let χ := fun y => π y/P y-d
  have hR : 0 < rate-α := by linarith only [hr,hα.2,hA]
  have hS : 0 < rate+α := by linarith only [hr,hα.1]
  have hmMeas : Measurable m := by unfold m; fun_prop
  have hWmeas : Measurable W := hmMeas.mul (measurable_gammaPDFReal _ _)
  have hχmeas : Measurable χ := ((measurable_gammaPDFReal ν rate).div
    (measurable_gammaPDFReal ν (rate-α))).sub measurable_const
  have hSupp : ∀ᵐ y ∂S, 0 < y :=
    self_mem_ae_restrict (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hW₀ : ∀ᵐ y ∂S, 0 ≤ W y := hSupp.mono fun y hy => by
    dsimp only [W]
    rw [gammaPDFReal,ite_eq_left hy.le]
    positivity
  have hG : Integrable (fun y => W y*(χ y)^2) S :=
    (gammaTilt_referenceMeanError hν hr hR hS).1
  have hSmall' : (∫ y, W y*(χ y)^2 ∂S) ≤ ε :=
    (gammaTilt_referenceMeanError hν hr hR hS).2.trans_le ((le_abs_self _).trans (hSmall α hα))
  have hPair := integral_weighted_pairing_sq_le S W f χ hWmeas.aestronglyMeasurable hf
    hχmeas.aestronglyMeasurable hW₀ hF hG
  have heq : (fun y => W y*f y*χ y) =ᵐ[S] fun y => m y*π y*f y-K y*f y := by
    filter_upwards [hSupp] with y hy
    have he : m y*P y = rate/(rate-α)*K y :=
      gammaPDFReal_tilted_normalizedFactor hν hr hR hy
    have hPy : 0 < P y := by
      change 0 < gammaPDFReal ν (rate-α) y
      rw [gammaPDFReal,ite_eq_left hy.le]
      exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hR _)
        (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos hy _)) (Real.exp_pos _)
    change m y*P y*f y*(π y/P y-d) = _
    have hKd : m y*P y*d = K y := by rw [he]; dsimp only [d]; field_simp [hr.ne',hR.ne']
    rw [mul_sub]
    have h₁ : m y*P y*f y*(π y/P y) = m y*π y*f y := by field_simp [hPy.ne']
    rw [h₁]
    congr 1
    calc
      _ = m y*P y*d*f y := by ring
      _ = _ := by rw [hKd]
  rw [integral_congr_ae heq,integral_sub hOld hNew] at hPair
  have hF₀ : 0 ≤ ∫ y, W y*(f y)^2 ∂S :=
    integral_nonneg_of_ae (hW₀.mono fun y hy => mul_nonneg hy (sq_nonneg _))
  exact hPair.trans ((mul_le_mul_of_nonneg_left hSmall' hF₀).trans_eq (mul_comm _ _))

end DufetelleMath.MathematicalFinance
