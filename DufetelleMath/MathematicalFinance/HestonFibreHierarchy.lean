/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PlanarDominatedDynkin
import LSV.PlanarGenerator
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The polynomial Heston generator and the weak calendar hierarchy of its fibre moments. -/

open LSV MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The real generator on a smooth strike test times a nonnegative
integer power of the factor. This is the weak test algebra of (48.1)
and uses no division by the factor at its boundary. -/
theorem hestonPlanarGenerator_fibrePower (c : PlanarCoefficientField)
    (κ θ ξ ρ ℓ t x y : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (n : ℕ)
    (hdx : c.drift 0 (t,x,y) = -ℓ^2*y/2)
    (hdy : c.drift 1 (t,x,y) = κ*(θ-y))
    (hxx : c.covariance 0 (t,x,y) = ℓ^2*y)
    (hxy : c.covariance 1 (t,x,y) = ρ*ξ*ℓ*y)
    (hyy : c.covariance 2 (t,x,y) = ξ^2*y) :
    c.generator (fun z : ℝ × ℝ => φ z.1 * z.2^n) (t,x,y) =
      ℓ^2*y^(n+1)*(deriv (deriv φ) x-deriv φ x)/2 +
      (n : ℝ)*ρ*ξ*ℓ*y^n*deriv φ x -
      (n : ℝ)*κ*y^n*φ x +
      (n : ℝ)*(κ*θ+((n : ℝ)-1)*ξ^2/2)*y^(n-1)*φ x := by
  let F := fun z : ℝ × ℝ => φ z.1 * z.2^n
  let DX := fun z : ℝ × ℝ => deriv φ z.1 * z.2^n
  let DY := fun z : ℝ × ℝ => φ z.1 * ((n : ℝ)*z.2^(n-1))
  have hF : ContDiff ℝ ∞ F := (hφ.comp contDiff_fst).mul (contDiff_snd.pow n)
  have hDX : partialX F = DX := by
    funext z
    have h := smooth_slice_derivative_x _ hF z.1 z.2
    exact h.deriv.symm.trans (((hφ.differentiable (by simp) z.1).hasDerivAt).mul_const (z.2^n)).deriv
  have hDY : partialY F = DY := by
    funext z
    have h := smooth_slice_derivative_y _ hF z.1 z.2
    simpa only [F,DY,Pi.pow_apply,id_eq,mul_one] using
      h.deriv.symm.trans (((hasDerivAt_id z.2).pow n).const_mul (φ z.1)).deriv
  have hDXsmooth : ContDiff ℝ ∞ DX := hDX ▸ smooth_partialX _ hF
  have hDYsmooth : ContDiff ℝ ∞ DY := hDY ▸ smooth_partialY _ hF
  have hφ₂ : ContDiff ℝ (1+1) φ := hφ.of_le (by simp)
  have hDxDiff : Differentiable ℝ (deriv φ) := hφ₂.deriv'.differentiable (by norm_num)
  have hDXX : partialX DX (x,y) = deriv (deriv φ) x * y^n := by
    exact (smooth_slice_derivative_x _ hDXsmooth x y).deriv.symm.trans
      ((hDxDiff x).hasDerivAt.mul_const (y^n)).deriv
  have hDYX : partialY DX (x,y) = deriv φ x * ((n : ℝ)*y^(n-1)) := by
    simpa only [DX,Pi.pow_apply,id_eq,mul_one] using
      (smooth_slice_derivative_y _ hDXsmooth x y).deriv.symm.trans
        (((hasDerivAt_id y).pow n).const_mul (deriv φ x)).deriv
  have hDYY : partialY DY (x,y) = φ x * ((n : ℝ)*((n-1 : ℕ) : ℝ)*y^(n-1-1)) := by
    have h := (((hasDerivAt_id y).pow (n-1)).const_mul (n : ℝ)).const_mul (φ x)
    simpa only [DY,Pi.pow_apply,id_eq,mul_one,mul_assoc] using
      (smooth_slice_derivative_y _ hDYsmooth x y).deriv.symm.trans h.deriv
  change c.generator F (t,x,y) = _
  rw [c.generator_formula, hdx,hdy,hxx,hxy,hyy,hDX,hDY,hDXX,hDYX,hDYY]
  dsimp only [DX,DY]
  have hLower : y*((n : ℝ)*y^(n-1)) = (n : ℝ)*y^n := by
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hSecond : y*((n : ℝ)*((n-1 : ℕ) : ℝ)*y^(n-1-1)) =
      (n : ℝ)*((n : ℝ)-1)*y^(n-1) := by
    cases n with
    | zero => simp
    | succ k =>
        simp only [Nat.cast_succ, Nat.add_sub_cancel, add_sub_cancel_right]
        cases k with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hAlg : -ℓ^2*y/2*(deriv φ x*y^n)+κ*(θ-y)*(φ x*((n : ℝ)*y^(n-1)))+
       ℓ^2*y*(deriv (deriv φ) x*y^n)/2+ρ*ξ*ℓ*y*(deriv φ x*((n : ℝ)*y^(n-1)))+
       ξ^2*y*(φ x*((n : ℝ)*((n-1 : ℕ) : ℝ)*y^(n-1-1)))/2 =
      ℓ^2*(y^n*y)*(deriv (deriv φ) x-deriv φ x)/2 +
      ρ*ξ*ℓ*deriv φ x*(y*((n : ℝ)*y^(n-1))) -
      κ*φ x*(y*((n : ℝ)*y^(n-1))) +
      κ*θ*φ x*((n : ℝ)*y^(n-1)) + ξ^2*φ x*(y*((n : ℝ)*((n-1 : ℕ) : ℝ)*y^(n-1-1)))/2 := by ring
  rw [hAlg,hLower,hSecond,pow_succ]
  ring

/-- The fibre moment is a measure on log-strikes, obtained by
weighting the joint law by the factor power and projecting. -/
noncomputable def hestonFibrePowerMeasure (μ : Measure (ℝ × ℝ)) (n : ℕ) : Measure ℝ :=
  (μ.withDensity (fun z => ENNReal.ofReal (z.2^n))).map Prod.fst

theorem integral_hestonFibrePowerMeasure {μ : Measure (ℝ × ℝ)}
    (hSupp : ∀ᵐ z ∂μ, 0 ≤ z.2) (n : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ x, φ x ∂hestonFibrePowerMeasure μ n) = ∫ z, z.2^n*φ z.1 ∂μ := by
  unfold hestonFibrePowerMeasure
  rw [integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
  have hDensity : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^n)) :=
    (measurable_snd.pow_const n).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hDensity
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _]
  exact integral_congr_ae (hSupp.mono (fun z hz => by
    change (ENNReal.ofReal (z.2^n)).toReal • φ z.1 = z.2^n * φ z.1
    rw [ENNReal.toReal_ofReal (pow_nonneg hz _), smul_eq_mul]))

/-- The zero-marked marginal is the usual first marginal. -/
theorem hestonFibrePowerMeasure_zero (μ : Measure (ℝ × ℝ)) :
    hestonFibrePowerMeasure μ 0 = μ.map Prod.fst := by
  simp [hestonFibrePowerMeasure]

private theorem abs_pow_le_one_add_higher {x : ℝ} {j n : ℕ} (hj : j ≤ n) :
    |x|^j ≤ 1+|x|^n := by
  by_cases h : |x| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hj).trans (le_add_of_nonneg_left zero_le_one)

/-- The weak fibre source at a fixed time. -/
noncomputable def hestonFibrePowerWeakRhs
    (κ θ ξ ρ : ℝ) (ℓ φ : ℝ → ℝ) (n : ℕ) (μ : Measure (ℝ × ℝ)) : ℝ :=
    (∫ x, (ℓ x)^2*(deriv (deriv φ) x - deriv φ x)/2 ∂hestonFibrePowerMeasure μ (n+1)) +
    (n : ℝ)*ρ*ξ*(∫ x, ℓ x*deriv φ x ∂hestonFibrePowerMeasure μ n) -
    (n : ℝ)*κ*(∫ x, φ x ∂hestonFibrePowerMeasure μ n) +
    (n : ℝ)*(κ*θ+((n : ℝ)-1)*ξ^2/2)*(∫ x, φ x ∂hestonFibrePowerMeasure μ (n-1))

/-- Pairing the planar generator with the joint law gives precisely
the four projected fibre moments of (48.1). The law needs only its
highest factor moment at this stage. -/
theorem integral_hestonPlanarGenerator_fibrePower
    (c : PlanarCoefficientField) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (κ θ ξ ρ t : ℝ) (ℓ : ℝ → ℝ) (hℓ : Measurable ℓ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (n : ℕ)
    (hSupp : ∀ᵐ z ∂μ, 0 ≤ z.2) (hMoment : Integrable (fun z => |z.2|^(n+1)) μ)
    {L B : ℝ} (hL : 0 ≤ L) (hLB : ∀ x, |ℓ x| ≤ L)
    (hTest : ∀ x, |φ x| ≤ B ∧ |deriv φ x| ≤ B ∧ |deriv (deriv φ) x| ≤ B)
    (hCoeff : ∀ x y, c.drift 0 (t,x,y) = -(ℓ x)^2*y/2 ∧
      c.drift 1 (t,x,y) = κ*(θ-y) ∧ c.covariance 0 (t,x,y) = (ℓ x)^2*y ∧
      c.covariance 1 (t,x,y) = ρ*ξ*ℓ x*y ∧ c.covariance 2 (t,x,y) = ξ^2*y) :
    (∫ z, c.generator (fun p : ℝ × ℝ => φ p.1 * p.2^n) (t,z) ∂μ) =
      hestonFibrePowerWeakRhs κ θ ξ ρ ℓ φ n μ := by
  let f := fun x => (ℓ x)^2*(deriv (deriv φ) x - deriv φ x)/2
  let g := fun x => ℓ x*deriv φ x
  have hφ₂ : ContDiff ℝ (1+1) φ := hφ.of_le (by simp)
  have hD₁ : Continuous (deriv φ) := hφ₂.deriv'.continuous
  have hD₂ : Continuous (deriv (deriv φ)) :=
    (ContDiff.deriv' (n := 0) (by simpa using hφ₂.deriv')).continuous
  have hf : Measurable f := ((hℓ.pow_const 2).mul (hD₂.measurable.sub hD₁.measurable)).div_const 2
  have hg : Measurable g := hℓ.mul hD₁.measurable
  have hPower (k : ℕ) (hk : k ≤ n+1) : Integrable (fun z : ℝ × ℝ => z.2^k) μ := by
    apply ((integrable_const 1).add hMoment).mono'
      (measurable_snd.pow_const k).aestronglyMeasurable
    refine ae_of_all _ (fun z => ?_)
    change ‖z.2^k‖ ≤ 1 + |z.2|^(n+1)
    rw [Real.norm_eq_abs, abs_pow]
    exact abs_pow_le_one_add_higher hk
  have hIntegrable (k : ℕ) (hk : k ≤ n+1) (p : ℝ → ℝ) (hP : Measurable p)
      {C : ℝ} (hPBound : ∀ x, |p x| ≤ C) : Integrable (fun z : ℝ × ℝ => z.2^k*p z.1) μ :=
    (hPower k hk).mul_bdd (hP.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hPBound z.1))
  have hfB (x : ℝ) : |f x| ≤ L^2*B := by
    dsimp only [f]
    rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hDer : |deriv (deriv φ) x - deriv φ x| ≤ 2*B :=
      (abs_sub _ _).trans (by linarith only [(hTest x).2.1,(hTest x).2.2])
    calc
      _ ≤ L^2*(2*B)/2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hLB x) 2) hDer (abs_nonneg _) (by positivity))
          (by norm_num)
      _ = _ := by ring
  have hgB (x : ℝ) : |g x| ≤ L*B := by
    dsimp only [g]
    rw [abs_mul]
    exact mul_le_mul (hLB x) (hTest x).2.1 (abs_nonneg _) hL
  have hfI := hIntegrable (n+1) le_rfl f hf hfB
  have hgI := (hIntegrable n (by omega) g hg hgB).const_mul ((n : ℝ)*ρ*ξ)
  have hφI := (hIntegrable n (by omega) φ hφ.continuous.measurable (fun x => (hTest x).1)).const_mul
    ((n : ℝ)*κ)
  have hφ'I := (hIntegrable (n-1) (by omega) φ hφ.continuous.measurable (fun x => (hTest x).1)).const_mul
    ((n : ℝ)*(κ*θ+((n : ℝ)-1)*ξ^2/2))
  change _ = (∫ x, f x ∂hestonFibrePowerMeasure μ (n+1)) +
    (n : ℝ)*ρ*ξ*(∫ x, g x ∂hestonFibrePowerMeasure μ n) -
    (n : ℝ)*κ*(∫ x, φ x ∂hestonFibrePowerMeasure μ n) +
    (n : ℝ)*(κ*θ+((n : ℝ)-1)*ξ^2/2)*(∫ x, φ x ∂hestonFibrePowerMeasure μ (n-1))
  rw [integral_hestonFibrePowerMeasure hSupp _ hf,integral_hestonFibrePowerMeasure hSupp _ hg,
    integral_hestonFibrePowerMeasure hSupp _ hφ.continuous.measurable,
    integral_hestonFibrePowerMeasure hSupp _ hφ.continuous.measurable,
    ← integral_const_mul ((n : ℝ)*ρ*ξ) (fun z : ℝ × ℝ => z.2^n*g z.1),
    ← integral_const_mul ((n : ℝ)*κ) (fun z : ℝ × ℝ => z.2^n*φ z.1),
    ← integral_const_mul ((n : ℝ)*(κ*θ+((n : ℝ)-1)*ξ^2/2))
      (fun z : ℝ × ℝ => z.2^(n-1)*φ z.1),
    ← integral_add' hfI hgI, ← integral_sub' (hfI.add hgI) hφI,
    ← integral_add' ((hfI.add hgI).sub hφI) hφ'I]
  apply integral_congr_ae
  refine ae_of_all _ (fun z => ?_)
  obtain ⟨hdx,hdy,hxx,hxy,hyy⟩ := hCoeff z.1 z.2
  dsimp only [f,g,Pi.add_apply,Pi.sub_apply]
  change c.generator (fun p => φ p.1 * p.2^n) (t,z.1,z.2) = _
  rw [hestonPlanarGenerator_fibrePower c κ θ ξ ρ (ℓ z.1) t z.1 z.2 φ hφ n hdx hdy hxx hxy hyy]
  ring

/-- A polynomial envelope of degree n+1 for the generator of a
fibre test, uniform on a time band with bounded leverage. -/
theorem hestonPlanarGenerator_fibrePower_bound (c : PlanarCoefficientField)
    (κ θ ξ ρ : ℝ) (ℓ : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (n : ℕ)
    {T L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hLB : ∀ t ∈ Icc 0 T, ∀ x, |ℓ t x| ≤ L)
    (hTest : ∀ x, |φ x| ≤ B ∧ |deriv φ x| ≤ B ∧ |deriv (deriv φ) x| ≤ B)
    (hCoeff : ∀ t ∈ Icc 0 T, ∀ x y, c.drift 0 (t,x,y) = -(ℓ t x)^2*y/2 ∧
      c.drift 1 (t,x,y) = κ*(θ-y) ∧ c.covariance 0 (t,x,y) = (ℓ t x)^2*y ∧
      c.covariance 1 (t,x,y) = ρ*ξ*ℓ t x*y ∧ c.covariance 2 (t,x,y) = ξ^2*y) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y,
      ‖c.generator (fun p : ℝ × ℝ => φ p.1*p.2^n) (t,x,y)‖ ≤ K*(1+|y|^(n+1)) := by
  let A := L^2*B
  let C := (n : ℝ)* |ρ| * |ξ| *L*B
  let E := (n : ℝ)* |κ| *B
  let F := (n : ℝ)* |κ*θ+((n : ℝ)-1)*ξ^2/2| *B
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨A+C+E+F, by positivity, fun t ht x y => ?_⟩
  obtain ⟨hdx,hdy,hxx,hxy,hyy⟩ := hCoeff t ht x y
  rw [hestonPlanarGenerator_fibrePower c κ θ ξ ρ (ℓ t x) t x y φ hφ n hdx hdy hxx hxy hyy]
  let R := 1+|y|^(n+1)
  let g₁ := (ℓ t x)^2*y^(n+1)*(deriv (deriv φ) x-deriv φ x)/2
  let g₂ := (n : ℝ)*ρ*ξ*ℓ t x*y^n*deriv φ x
  let g₃ := (n : ℝ)*κ*y^n*φ x
  let g₄ := (n : ℝ)*(κ*θ+((n : ℝ)-1)*ξ^2/2)*y^(n-1)*φ x
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hp (j : ℕ) (hj : j ≤ n+1) : |y|^j ≤ R := abs_pow_le_one_add_higher hj
  have h₁ : |g₁| ≤ A*R := by
    simp only [g₁,A,abs_div,abs_mul,abs_pow,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hDiff : |deriv (deriv φ) x-deriv φ x| ≤ 2*B :=
      (abs_sub _ _).trans (by linarith only [(hTest x).2.1,(hTest x).2.2])
    calc
      _ ≤ L^2*R*(2*B)/2 := by
        gcongr
        · exact hLB t ht x
        · exact hp (n+1) le_rfl
      _ = _ := by ring
  have h₂ : |g₂| ≤ C*R := by
    simp only [g₂,C,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
    calc
      _ ≤ (n : ℝ)* |ρ| * |ξ| *L*R*B := by
        gcongr
        · exact hLB t ht x
        · exact hp n (by omega)
        · exact (hTest x).2.1
      _ = _ := by ring
  have h₃ : |g₃| ≤ E*R := by
    simp only [g₃,E,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
    calc
      _ ≤ (n : ℝ)* |κ| *R*B := by
        gcongr
        · exact hp n (by omega)
        · exact (hTest x).1
      _ = _ := by ring
  have h₄ : |g₄| ≤ F*R := by
    simp only [g₄,F,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
    calc
      _ ≤ (n : ℝ)* |κ*θ+((n : ℝ)-1)*ξ^2/2| *R*B := by
        gcongr
        · exact hp (n-1) (by omega)
        · exact (hTest x).1
      _ = _ := by ring
  change ‖g₁+g₂-g₃+g₄‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |g₁+g₂-g₃|+|g₄| := abs_add_le _ _
    _ ≤ |g₁+g₂|+|g₃|+|g₄| := add_le_add_left (abs_sub _ _) _
    _ ≤ |g₁|+|g₂|+|g₃|+|g₄| := by linarith only [abs_add_le g₁ g₂]
    _ ≤ A*R+C*R+E*R+F*R := by linarith only [h₁,h₂,h₃,h₄]
    _ = _ := by ring

/-- Equation (48.1) in integrated weak form for a canonical Heston
law carrying the compact-test martingale problem. The highest factor
moment of the supremum removes the exits. No density or boundary trace
is needed to state the weak evolution. -/
theorem hestonFibrePower_weak_evolution
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (c : PlanarCoefficientField)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (hi : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (c.generator ψ) ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
    (κ θ ξ ρ : ℝ) (ℓ : ℝ → ℝ → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (n : ℕ) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLB : ∀ t ∈ Icc (0 : ℝ) d.T, ∀ x, |ℓ t x| ≤ L)
    (hTest : ∀ x, |φ x| ≤ B ∧ |deriv φ x| ≤ B ∧ |deriv (deriv φ) x| ≤ B)
    (hCoeff : ∀ t ∈ Icc (0 : ℝ) d.T, ∀ x y, c.drift 0 (t,x,y) = -(ℓ t x)^2*y/2 ∧
      c.drift 1 (t,x,y) = κ*(θ-y) ∧ c.covariance 0 (t,x,y) = (ℓ t x)^2*y ∧
      c.covariance 1 (t,x,y) = ρ*ξ*ℓ t x*y ∧ c.covariance 2 (t,x,y) = ξ^2*y)
    (hNonneg : ∀ᵐ u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) ∂(P : Measure _),
      ∀ t : Icc (0 : ℝ) d.T, 0 ≤ (u t).2)
    (hMoment : Integrable (fun u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) =>
      ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuous ℝ (Icc (0 : ℝ) d.T) u‖^(n+1)) (P : Measure _))
    (t : Icc (0 : ℝ) d.T) :
    let law := fun s => (planarPathMarginal d.T hT.le P s : Measure (ℝ × ℝ))
    (∫ x, φ x ∂hestonFibrePowerMeasure (law t) n) =
      (∫ x, φ x ∂hestonFibrePowerMeasure (law 0) n) +
        ∫ s in Ioc (0 : ℝ) (t : ℝ), hestonFibrePowerWeakRhs κ θ ξ ρ (ℓ s) φ n (law s) := by
  intro law
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let factor := (ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuous ℝ (Icc (0 : ℝ) d.T)
  let Q := fun u => 1 + ‖factor u‖^(n+1)
  have hQ : Integrable Q μ := (integrable_const 1).add hMoment
  have hProj (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) (s : Icc (0 : ℝ) d.T) :
      |(u s).2| ≤ ‖factor u‖ :=
    (factor u).norm_coe_le_norm s
  have hPow (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) (s : Icc (0 : ℝ) d.T) :
      |(u s).2|^(n+1) ≤ ‖factor u‖^(n+1) :=
    pow_le_pow_left₀ (abs_nonneg _) (hProj u s) _
  obtain ⟨K,hK,hGrowth⟩ := hestonPlanarGenerator_fibrePower_bound c κ θ ξ ρ ℓ φ hφ n
    hL hB hLB hTest hCoeff
  let D := fun u => (B+K)*Q u
  have hD : Integrable D μ := hQ.const_mul (B+K)
  let ψ := fun z : ℝ × ℝ => φ z.1*z.2^n
  have hψ : ContDiff ℝ ∞ ψ := (hφ.comp contDiff_fst).mul (contDiff_snd.pow n)
  have hDTest : ∀ᵐ u ∂μ, ∀ s : Icc (0 : ℝ) d.T, ‖ψ (u s)‖ ≤ D u := by
    apply ae_of_all
    intro u s
    have hLower : |(u s).2|^n ≤ Q u := by
      exact (abs_pow_le_one_add_higher (x := (u s).2) (Nat.le_succ n)).trans
        (add_le_add le_rfl (hPow u s))
    rw [Real.norm_eq_abs]
    dsimp only [ψ,D]
    rw [abs_mul,abs_pow]
    exact mul_le_mul ((hTest (u s).1).1.trans (le_add_of_nonneg_right hK))
      hLower (by positivity) (by positivity)
  have hDGenerator : ∀ᵐ u ∂μ, ∀ s ∈ Ioc (0 : ℝ) d.T,
      ‖c.generator ψ (s,u (scalarTimeClamp d.T hT.le s))‖ ≤ D u := by
    apply ae_of_all
    intro u s hs
    have h := hGrowth s ⟨hs.1.le,hs.2⟩ (u (scalarTimeClamp d.T hT.le s)).1
      (u (scalarTimeClamp d.T hT.le s)).2
    exact h.trans (mul_le_mul (le_add_of_nonneg_left hB)
      (add_le_add le_rfl (hPow u (scalarTimeClamp d.T hT.le s))) (by positivity) (by positivity))
  have hEvo := planar_generator_integral_evolution_of_domination d hT c P hi hM ψ hψ D hD
    hDTest hDGenerator t
  have hSupp (s : ℝ) : ∀ᵐ z ∂law s, 0 ≤ z.2 := by
    change ∀ᵐ z ∂μ.map (fun u => u (scalarTimeClamp d.T hT.le s)), 0 ≤ z.2
    rw [ae_map_iff (ContinuousMap.measurable_eval _).aemeasurable
      (measurableSet_le measurable_const measurable_snd)]
    exact hNonneg.mono (fun u hu => hu _)
  have hMom (s : ℝ) : Integrable (fun z : ℝ × ℝ => |z.2|^(n+1)) (law s) := by
    change Integrable _ (μ.map (fun u => u (scalarTimeClamp d.T hT.le s)))
    have hm : Measurable (fun z : ℝ × ℝ => |z.2|^(n+1)) := by fun_prop
    apply (integrable_map_measure hm.aestronglyMeasurable (ContinuousMap.measurable_eval _).aemeasurable).mpr
    apply hMoment.mono' (hm.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
    exact ae_of_all _ (fun u => by
      change ‖|(u (scalarTimeClamp d.T hT.le s)).2|^(n+1)‖ ≤ ‖factor u‖^(n+1)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hPow u (scalarTimeClamp d.T hT.le s))
  have hEndpoint (s : Icc (0 : ℝ) d.T) :
      (∫ x, φ x ∂hestonFibrePowerMeasure (law s) n) = ∫ u, ψ (u s) ∂μ := by
    rw [integral_hestonFibrePowerMeasure (hSupp s) _ hφ.continuous.measurable]
    have hψMeas : StronglyMeasurable (fun z : ℝ × ℝ => z.2^n*φ z.1) :=
      ((continuous_snd.pow n).mul (hφ.continuous.comp continuous_fst)).stronglyMeasurable
    change (∫ z : ℝ × ℝ, z.2^n*φ z.1 ∂(planarPathMarginal d.T hT.le P s : Measure (ℝ × ℝ))) = _
    rw [planarPathMarginal_integral d.T hT.le P s _ hψMeas]
    rw [show scalarTimeClamp d.T hT.le (s : ℝ) = s from Subtype.ext (scalarTimeClamp_value _ _ _ s.2)]
    simp only [ψ,mul_comm,μ]
  have hKernel : (∫ s in Ioc (0 : ℝ) (t : ℝ), hestonFibrePowerWeakRhs κ θ ξ ρ (ℓ s) φ n (law s)) =
      ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ u, c.generator ψ (s,u (scalarTimeClamp d.T hT.le s)) ∂μ := by
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    refine ae_of_all _ (fun s hs => ?_)
    have hgMeas : StronglyMeasurable (fun z => c.generator ψ (s,z)) :=
      ((c.generator_measurable ψ hψ).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    have hℓs : Measurable (ℓ s) := hℓ.comp (measurable_const.prodMk measurable_id)
    have he := integral_hestonPlanarGenerator_fibrePower c κ θ ξ ρ s (ℓ s) hℓs φ hφ n
      (hSupp s) (hMom s) hL (hLB s ⟨hs.1.le,hs.2.trans t.2.2⟩) hTest
      (hCoeff s ⟨hs.1.le,hs.2.trans t.2.2⟩)
    exact he.symm.trans (planarPathMarginal_integral d.T hT.le P s _ hgMeas)
  change (∫ x, φ x ∂hestonFibrePowerMeasure (law t) n) =
    (∫ x, φ x ∂hestonFibrePowerMeasure (law (t₀ : ℝ)) n) +
      ∫ s in Ioc (0 : ℝ) (t : ℝ), hestonFibrePowerWeakRhs κ θ ξ ρ (ℓ s) φ n (law s)
  rw [hEndpoint t, hEndpoint t₀, hKernel]
  exact hEvo

end DufetelleMath.MathematicalFinance
