import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianFlow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Foundations.MeasureTheory.MeasurablePrefixIntegral

/-! Joint measurability of frozen Lamperti terminal transports and their densities. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

/-- Monotonicity makes the inverse of a measurable family of terminal
maps jointly measurable, using its interval preimages. -/
theorem measurable_gaussianTerminal_inverse
    {E : Type*} [MeasurableSpace E] (F : E → ℝ ≃o ℝ)
    (hm : Measurable (fun x : E × ℝ => F x.1 x.2)) :
    Measurable (fun x : E × ℝ => (F x.1).symm x.2) := by
  apply measurable_of_Iio
  intro t
  have hSet :
      (fun x : E × ℝ => (F x.1).symm x.2) ⁻¹' Iio t = {x | x.2 < F x.1 t} := by
    ext x
    change (F x.1).symm x.2 < t ↔ x.2 < F x.1 t
    rw [← (F x.1).lt_iff_lt,(F x.1).apply_symm_apply]
  rw [hSet]
  exact measurableSet_lt measurable_snd (hm.comp (measurable_fst.prodMk measurable_const))

/-- At differentiability points of a jointly measurable scalar family,
the derivative in the scalar coordinate is jointly measurable. -/
theorem measurable_gaussianTerminal_jacobian
    {E : Type*} [MeasurableSpace E] (F J : E → ℝ → ℝ)
    (hm : Measurable (Function.uncurry F)) (hJ : ∀ e z, HasDerivAt (F e) (J e z) z) :
    Measurable (Function.uncurry J) := by
  let b := fun n : ℕ => (1 : ℝ)/(n+1)
  have hb : Tendsto b atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall (fun n => by
      change b n ≠ 0
      exact (by dsimp [b]; positivity : 0 < b n).ne')
  let Q := fun (n : ℕ) (z : E × ℝ) => (F z.1 (z.2+b n)-F z.1 z.2)/b n
  have hQ (n : ℕ) : Measurable (Q n) :=
    ((hm.comp (measurable_fst.prodMk (measurable_snd.add_const (b n)))).sub hm).div_const _
  apply measurable_of_tendsto_metrizable hQ
  apply tendsto_pi_nhds.mpr
  intro z
  have hz := (hJ z.1 z.2).tendsto_slope_zero.comp hb
  simpa only [Q,Function.uncurry,Function.comp_def,div_eq_mul_inv,smul_eq_mul,mul_comm] using hz

/-- The density at a fixed terminal point is jointly measurable as soon as
the forward transports are jointly measurable and differentiable. -/
theorem measurable_gaussianTerminal_density
    {E : Type*} [MeasurableSpace E] (F : E → ℝ ≃o ℝ) (J : E → ℝ → ℝ)
    (hm : Measurable (fun x : E × ℝ => F x.1 x.2))
    (hJ : ∀ e z, HasDerivAt (F e) (J e z) z) :
    Measurable (fun x : E × ℝ => gaussianTransportDensity ((F x.1).symm x.2) (J x.1 ((F x.1).symm x.2))) := by
  have hi := measurable_gaussianTerminal_inverse F hm
  have hj := measurable_gaussianTerminal_jacobian (fun e z => F e z) J hm hJ
  exact ((measurable_gaussianPDFReal 0 1).comp hi).div (hj.comp (measurable_fst.prodMk hi))

/-- The terminal Lamperti transports and their Jacobians are measurable
jointly in the frozen inputs and the reserved Gaussian coordinate. -/
theorem exists_measurable_varianceClock_reserved_terminal_family
    {E : Type*} [MeasurableSpace E] {T : ℝ} (hT : 0 ≤ T)
    (u q w input : E → C(Icc (0 : ℝ) T,ℝ))
    (huM : Measurable u) (hqM : Measurable q) (hwM : Measurable w) (hiM : Measurable input)
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a')
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ a' z ∧ a' z ≤ S)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B)
    (hu : ∀ e s, lo ≤ u e s ∧ u e s ≤ hi) (hq : ∀ e s, 0 ≤ q e s) (hw : ∀ e s, 0 ≤ w e s)
    (hDamp : ∀ e s, w e s*S ≤ C*q e s)
    (hA : ∀ e, 0 < ∫ s in (0 : ℝ)..T,q e (projIcc 0 T hT s)) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let tT : I := ⟨T,hT,le_rfl⟩
    let A := fun e => ∫ s in (0 : ℝ)..T,q e (cl s)
    let D := fun e (t : I) => (∫ s in (0 : ℝ)..t.val,u e (cl s)*q e (cl s))/Real.sqrt (A e)
    ∃ (F : E → ℝ ≃o ℝ) (J : E → ℝ → ℝ) (Z : E → ℝ → C(I,ℝ)),
      (∀ e g t, Z e g t = input e t+g*D e t-
        ∫ s in (0 : ℝ)..t.val,w e (cl s)*a (Z e g (cl s))) ∧
      (∀ e g, F e g = Z e g tT ∧ HasDerivAt (F e) (J e g) g ∧
        lo*Real.sqrt (A e)/(1+C*A e) ≤ J e g ∧ J e g ≤ hi*Real.sqrt (A e)) ∧
      Measurable (Function.uncurry Z) ∧ Measurable (fun z : E × ℝ => F z.1 z.2) ∧
      Measurable (Function.uncurry J) ∧
      Measurable (fun z : E × ℝ => (F z.1).symm z.2) ∧
      Measurable (fun z : E × ℝ =>
        gaussianTransportDensity ((F z.1).symm z.2) (J z.1 ((F z.1).symm z.2))) := by
  intro I cl tT A D
  let P := C(I,ℝ)
  have hCq (e : E) : Continuous (fun s => q e (cl s)) := (q e).continuous.comp continuous_projIcc
  have hCu (e : E) : Continuous (fun s => u e (cl s)) := (u e).continuous.comp continuous_projIcc
  have hDcont (e : E) : Continuous (fun t : ℝ =>
      (∫ s in (0 : ℝ)..t,u e (cl s)*q e (cl s))/Real.sqrt (A e)) :=
    (intervalIntegral.continuous_primitive
      (fun x y => ((hCu e).mul (hCq e)).intervalIntegrable x y) 0).div_const _
  let d (e : E) : P := ⟨D e,(hDcont e).comp continuous_subtype_val⟩
  have hmEval : Measurable (fun z : P × I => z.1 z.2) :=
    continuous_eval.measurable
  have hmCl : Measurable cl := continuous_projIcc.measurable
  have hmQ : Measurable (fun z : E × ℝ => q z.1 (cl z.2)) :=
    hmEval.comp ((hqM.comp measurable_fst).prodMk (hmCl.comp measurable_snd))
  have hmU : Measurable (fun z : E × ℝ => u z.1 (cl z.2)) :=
    hmEval.comp ((huM.comp measurable_fst).prodMk (hmCl.comp measurable_snd))
  have hmA : Measurable A := by
    simp only [A,intervalIntegral.integral_of_le hT]
    exact (DufetelleMath.MeasureTheory.measurable_prefix_setIntegral _ hmQ).comp
      (measurable_id.prodMk measurable_const)
  have hmD : Measurable d := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun e => D e t)
    simp only [D,intervalIntegral.integral_of_le t.2.1]
    exact ((DufetelleMath.MeasureTheory.measurable_prefix_setIntegral _ (hmU.mul hmQ)).comp
      (measurable_id.prodMk measurable_const)).div (Real.continuous_sqrt.measurable.comp hmA)
  obtain ⟨flow,hFlowC,hFlow,_,_⟩ := exists_dissipativeLampertiFlow_continuous hT hDa hCa'
    (fun z => (hSign z).1) hL hB hLip hBound
  let c := fun e => (⟨w e,hw e⟩ : {p : P // ∀ s, 0 ≤ p s})
  let Z (e : E) (g : ℝ) : P := flow (input e+g • d e,c e)
  have hmZ : Measurable (Function.uncurry Z) := hFlowC.measurable.comp
    (((hiM.comp measurable_fst).add (measurable_snd.smul (hmD.comp measurable_fst))).prodMk
      (hwM.subtype_mk.comp measurable_fst))
  have hZE (e : E) (g : ℝ) (t : I) : Z e g t =
      input e t+g*D e t-∫ s in (0 : ℝ)..t.val,w e (cl s)*a (Z e g (cl s)) := by
    exact hFlow (input e+g • d e,c e) t
  have hExist (e : E) := exists_varianceClock_reservedGaussian_terminal_flow hT (u e) (q e)
    (w e) (input e) hDa hCa' hL hK hB hC hlo hhi hSign hLip hLip' hBound
      (hu e) (hq e) (hw e) (hDamp e) (hA e)
  choose Z' F J hZ' hF hInv using hExist
  have heq (e : E) (g : ℝ) : Z e g tT = Z' e g tT := by
    let p := fun s : ℝ => (input e+g • d e) (cl s)
    let cw := fun s : ℝ => w e (cl s)
    let A₁ := fun s : ℝ => Z e g (cl s)
    let A₂ := fun s : ℝ => Z' e g (cl s)
    have hCw : Continuous cw := (w e).continuous.comp continuous_projIcc
    have hp : Continuous p := (input e+g • d e).continuous.comp continuous_projIcc
    have h1 (s : ℝ) (hs : s ∈ Icc 0 T) :
        A₁ s = p s-∫ r in (0:ℝ)..s,cw r*a (A₁ r) := by
      have h := hZE e g (cl s)
      have hs' : (cl s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hT hs)
      rw [hs'] at h
      exact h
    have h2 (s : ℝ) (hs : s ∈ Icc 0 T) :
        A₂ s = p s-∫ r in (0:ℝ)..s,cw r*a (A₂ r) := by
      have h := hZ' e g (cl s)
      have hs' : (cl s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hT hs)
      rw [hs'] at h
      exact h
    have hDiff := abs_sub_lampertiPaths_le_on hDa hCa'
      ((Z e g).continuous.comp continuous_projIcc) ((Z' e g).continuous.comp continuous_projIcc)
      hCw hCw hp hp (fun z => (hSign z).1) (fun s => hw e (cl s)) hT h1 h2
      (B := 0) (fun s _ => by simp only [sub_self,zero_mul,intervalIntegral.integral_zero,abs_zero,le_refl])
    have hs : cl T = tT := projIcc_val hT tT
    change |Z e g (cl T)-Z' e g (cl T)| ≤ 2*0 at hDiff
    rw [hs,mul_zero,abs_le] at hDiff
    linarith only [hDiff.1,hDiff.2]
  have hmF : Measurable (fun z : E × ℝ => F z.1 z.2) := by
    have hEq : (fun z : E × ℝ => F z.1 z.2) = fun z => Z z.1 z.2 tT := by
      funext z
      exact (hF z.1 z.2).1.trans (heq z.1 z.2).symm
    rw [hEq]
    exact (ContinuousMap.measurable_eval tT).comp hmZ
  have hdF (e : E) (g : ℝ) : HasDerivAt (F e) (J e g) g := (hF e g).2.1
  refine ⟨F,J,Z,hZE,fun e g => ⟨(hF e g).1.trans (heq e g).symm,(hF e g).2⟩,
    hmZ,hmF,measurable_gaussianTerminal_jacobian (fun e z => F e z) J hmF hdF,
    measurable_gaussianTerminal_inverse F hmF,measurable_gaussianTerminal_density F J hmF hdF⟩

end DufetelleMath.MathematicalFinance
