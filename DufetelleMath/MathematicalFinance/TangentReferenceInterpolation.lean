import DufetelleMath.MathematicalFinance.TangentContinuationAnchor

/-! Interpolation of the primitive reference fields for V13, Theorem 4.2. -/

open LSV Set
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

end DufetelleMath.MathematicalFinance
