/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentContinuationAnchor

/-! Interpolation of the primitive reference fields for V13, Theorem 4.2. -/

open LSV MeasureTheory Set
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private theorem blend_one_lower {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {m x : ℝ} (hm : m ≤ x) :
    min 1 m ≤ (1 - θ) + θ * x := by
  have hleft := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) m) (sub_nonneg.mpr hθ₁)
  have hright := mul_le_mul_of_nonneg_left ((min_le_right (1 : ℝ) m).trans hm) hθ₀
  linarith

private theorem blend_one_pos (θ : ↥(Icc (0 : ℝ) 1)) {x : ℝ} (hx : 0 < x) :
    0 < (1 - (θ : ℝ)) + (θ : ℝ) * x :=
  (lt_min zero_lt_one hx).trans_le (blend_one_lower θ.prop.1 θ.prop.2 le_rfl)

/-- Interpolate the six primitive reference fields. The marginal, moment and
conditional density are derived from the resulting fields on each slice. -/
def interpolateTangentReference (θ : ↥(Icc (0 : ℝ) 1)) (d : TorusLSVData) : TorusLSVData where
  Lx := d.Lx
  Ly := d.Ly
  hLx := d.hLx
  hLy := d.hLy
  p := fun z => (1 - (θ : ℝ)) + (θ : ℝ) * d.p z
  V := fun z => (1 - (θ : ℝ)) + (θ : ℝ) * d.V z
  rho := fun z => (θ : ℝ) * d.rho z
  a := fun x => (1 - (θ : ℝ)) + (θ : ℝ) * d.a x
  eta := fun y => (1 - (θ : ℝ)) + (θ : ℝ) * d.eta y
  b := fun y => (θ : ℝ) * d.b y
  sp := contDiff_const.add (contDiff_const.mul d.sp)
  sV := contDiff_const.add (contDiff_const.mul d.sV)
  srho := contDiff_const.mul d.srho
  sa := contDiff_const.add (contDiff_const.mul d.sa)
  seta := contDiff_const.add (contDiff_const.mul d.seta)
  sb := contDiff_const.mul d.sb
  pp := fun z => blend_one_pos θ (d.pp z)
  pV := fun z => blend_one_pos θ (d.pV z)
  pa := fun x => blend_one_pos θ (d.pa x)
  peta := fun y => blend_one_pos θ (d.peta y)
  per_p := d.per_p.map (fun v => (1 - (θ : ℝ)) + (θ : ℝ) * v)
  per_V := d.per_V.map (fun v => (1 - (θ : ℝ)) + (θ : ℝ) * v)
  per_rho := d.per_rho.map (fun v => (θ : ℝ) * v)
  per_a := fun x => congrArg (fun v => (1 - (θ : ℝ)) + (θ : ℝ) * v) (d.per_a x)
  per_eta := fun y => congrArg (fun v => (1 - (θ : ℝ)) + (θ : ℝ) * v) (d.per_eta y)
  per_b := fun y => congrArg (fun v => (θ : ℝ) * v) (d.per_b y)

@[simp]
theorem interpolateTangentReference_zero (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) :
    interpolateTangentReference ⟨0, left_mem_Icc.mpr zero_le_one⟩ d = tangentContinuationAnchorData := by
  cases d with
  | mk Lx Ly hLx hLy p V rho a eta b sp sV srho sa seta sb pp pV pa peta per_p per_V per_rho per_a per_eta per_b =>
    change Lx = 1 at hx
    change Ly = 1 at hy
    subst Lx
    subst Ly
    simp [interpolateTangentReference, tangentContinuationAnchorData]

@[simp]
theorem interpolateTangentReference_one (d : TorusLSVData) :
    interpolateTangentReference ⟨1, right_mem_Icc.mpr zero_le_one⟩ d = d := by
  cases d
  simp [interpolateTangentReference]

/-- Any common positive lower bound of the original positive fields gives the
common positive lower bound `min 1 m` all along the interpolation. -/
theorem interpolateTangentReference_lower (θ : ↥(Icc (0 : ℝ) 1)) (d : TorusLSVData) {m : ℝ}
    {z : ℝ × ℝ} {x y : ℝ} (hp : m ≤ d.p z) (hv : m ≤ d.V z) (ha : m ≤ d.a x) (hη : m ≤ d.eta y) :
    let ref := interpolateTangentReference θ d
    min 1 m ≤ ref.p z ∧ min 1 m ≤ ref.V z ∧ min 1 m ≤ ref.a x ∧ min 1 m ≤ ref.eta y :=
  ⟨blend_one_lower θ.prop.1 θ.prop.2 hp, blend_one_lower θ.prop.1 θ.prop.2 hv,
    blend_one_lower θ.prop.1 θ.prop.2 ha, blend_one_lower θ.prop.1 θ.prop.2 hη⟩

/-- Interpolation preserves a uniform strict correlation bound up to the
same constant, without a loss at either endpoint. -/
theorem interpolateTangentReference_rho_le (θ : ↥(Icc (0 : ℝ) 1)) (d : TorusLSVData)
    {z : ℝ × ℝ} {R : ℝ} (hρ : |d.rho z| ≤ R) : |(interpolateTangentReference θ d).rho z| ≤ R := by
  change |(θ : ℝ) * d.rho z| ≤ R
  rw [abs_mul, abs_of_nonneg θ.prop.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) θ.prop.2).trans hρ

/-- Differentiating the normalized density along the primitive interpolation
introduces a marginal time derivative at interior parameters. -/
theorem hasDerivAt_interpolatedConditionalDensity {q π : ℝ → ℝ} {t dq dπ θ : ℝ}
    (hq : HasDerivAt q dq t) (hπ : HasDerivAt π dπ t)
    (hden : (1 - θ) + θ * q t ≠ 0) :
    HasDerivAt (fun s => ((1 - θ) + θ * (q s * π s)) / ((1 - θ) + θ * q s))
      ((θ * q t / ((1 - θ) + θ * q t)) * dπ +
        (θ * (1 - θ) * (π t - 1) / ((1 - θ) + θ * q t)^2) * dq) t := by
  have num : HasDerivAt (fun s => (1 - θ) + θ * (q s * π s))
      (θ * (dq * π t + q t * dπ)) t :=
    ((hq.mul hπ).const_mul θ).const_add (1 - θ)
  have den : HasDerivAt (fun s => (1 - θ) + θ * q s) (θ * dq) t :=
    (hq.const_mul θ).const_add (1 - θ)
  convert (num.div den hden) using 1
  field_simp [hden]
  ring

/-- The derivative of the inverse conditional density on the primitive
path is the density weight times the difference of two relative derivatives. -/
theorem hasDerivAt_interpolatedInverseFibreDensity {q p : ℝ → ℝ} {t dq dp θ : ℝ}
    (hq : HasDerivAt q dq t) (hp : HasDerivAt p dp t)
    (hqθ : (1 - θ) + θ * q t ≠ 0) (hpθ : (1 - θ) + θ * p t ≠ 0) :
    let L (w : ℝ → ℝ) (s : ℝ) := (1 - θ) + θ * w s
    HasDerivAt (fun s => L q s / L p s)
      ((L q t / L p t) * (θ * dq / L q t - θ * dp / L p t)) t := by
  intro L
  have num : HasDerivAt (L q) (θ * dq) t := (hq.const_mul θ).const_add (1 - θ)
  have den : HasDerivAt (L p) (θ * dp) t := (hp.const_mul θ).const_add (1 - θ)
  have nq : L q t ≠ 0 := hqθ
  have np : L p t ≠ 0 := hpθ
  convert (num.div den np) using 1
  field_simp [nq, np]

/-- Integrating the interpolated unit-torus density blends the two price marginals. -/
theorem interpolateTangentReference_q (θ : ↥(Icc (0 : ℝ) 1)) (d : TorusLSVData)
    (hy : d.Ly = 1) (x : ℝ) :
    (interpolateTangentReference θ d).q x = (1 - (θ : ℝ)) + (θ : ℝ) * d.q x := by
  change (∫ y in Icc 0 d.Ly, (1 - (θ : ℝ)) + (θ : ℝ) * d.p (x,y)) =
    (1 - (θ : ℝ)) + (θ : ℝ) * ∫ y in Icc 0 d.Ly, d.p (x,y)
  have ip : IntegrableOn (fun y : ℝ => d.p (x,y)) (Icc 0 d.Ly) :=
    (d.sp.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have ic : IntegrableOn (fun _ : ℝ => 1 - (θ : ℝ)) (Icc 0 d.Ly) :=
    continuous_const.integrableOn_Icc
  rw [integral_add ic (ip.const_mul _), integral_const_mul, hy]
  simp

/-- Bounds for the primitive time derivatives control the relative growth of
all inverse conditional densities on the interpolation. -/
theorem interpolatedInverseFibreDensity_relative_le (θ : ↥(Icc (0 : ℝ) 1))
    {q p dq dp q₀ p₀ Q P : ℝ} (hq₀ : 0 < q₀) (hp₀ : 0 < p₀) (hq : q₀ ≤ q) (hp : p₀ ≤ p)
    (hQ : |dq| ≤ Q) (hP : |dp| ≤ P) :
    let qθ := (1 - (θ : ℝ)) + (θ : ℝ) * q
    let pθ := (1 - (θ : ℝ)) + (θ : ℝ) * p
    (qθ / pθ) * ((θ : ℝ) * dq / qθ - (θ : ℝ) * dp / pθ) ≤
      (Q / min 1 q₀ + P / min 1 p₀) * (qθ / pθ) := by
  intro qθ pθ
  have qmin : 0 < min 1 q₀ := lt_min zero_lt_one hq₀
  have pmin : 0 < min 1 p₀ := lt_min zero_lt_one hp₀
  have qlow : min 1 q₀ ≤ qθ := blend_one_lower θ.prop.1 θ.prop.2 hq
  have plow : min 1 p₀ ≤ pθ := blend_one_lower θ.prop.1 θ.prop.2 hp
  have thetaBound {x M : ℝ} (hx : x ≤ |x|) (hM : |x| ≤ M) : (θ : ℝ) * x ≤ M :=
    (mul_le_mul_of_nonneg_left hx θ.prop.1).trans
      ((mul_le_of_le_one_left (abs_nonneg x) θ.prop.2).trans hM)
  have qTerm : (θ : ℝ) * dq / qθ ≤ Q / min 1 q₀ :=
    (div_le_div_of_nonneg_right (thetaBound (le_abs_self dq) hQ) (qmin.trans_le qlow).le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg dq).trans hQ) qmin qlow)
  have pTerm : -((θ : ℝ) * dp) / pθ ≤ P / min 1 p₀ := by
    rw [← mul_neg]
    have h : |-dp| ≤ P := by simpa only [abs_neg] using hP
    exact (div_le_div_of_nonneg_right (thetaBound (le_abs_self (-dp)) h) (pmin.trans_le plow).le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg dp).trans hP) pmin plow)
  rw [sub_eq_add_neg, ← neg_div, mul_comm (Q / min 1 q₀ + P / min 1 p₀)]
  exact mul_le_mul_of_nonneg_left (add_le_add qTerm pTerm)
    (div_nonneg (qmin.trans_le qlow).le (pmin.trans_le plow).le)

end DufetelleMath.MathematicalFinance
