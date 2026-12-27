/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PriceComparisonBudget
import LSV.Classical.OriginalWholeSpaceCovariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Local coefficient estimates for the exponential-price comparison. -/

open Set

set_option autoImplicit false

namespace LSV

/-- On a positive range, taking a square root preserves a linear bound
on differences. -/
theorem sqrt_abs_sub_le_of_pos_lower {a b m : ℝ} (hm : 0 < m)
    (ha : m ≤ a) (hb : m ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ (2 * Real.sqrt m)⁻¹ * |a - b| := by
  have hc : 0 < 2 * Real.sqrt m := mul_pos (by norm_num) (Real.sqrt_pos.mpr hm)
  have hsum : 2 * Real.sqrt m ≤ Real.sqrt a + Real.sqrt b := by
    have := Real.sqrt_le_sqrt ha
    have := Real.sqrt_le_sqrt hb
    linarith
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (Real.sqrt a - Real.sqrt b))
  have he : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt (hm.le.trans ha), Real.sq_sqrt (hm.le.trans hb)]
  rw [he] at h
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  exact h

theorem abs_exp_sub_le_of_mem {R x y : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
    |Real.exp x - Real.exp y| ≤ Real.exp R * |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => Real.differentiable_exp z)
    (fun z hz => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos z).le]
      exact Real.exp_le_exp.mpr hz.2)
    (convex_Icc (-R) R) hy hx

private theorem norm_smul_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (u v : E) :
    ‖a • u - b • v‖ ≤ |a - b| * ‖u‖ + |b| * ‖u - v‖ := by
  have he : a • u - b • v = (a - b) • u + b • (u - v) := by
    rw [sub_smul, smul_sub]
    abel
  rw [he]
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le ((a - b) • u) (b • (u - v))

/-- The factor-first correlation vector, with its complementary coefficient. -/
noncomputable def factorFirstCorrelation (r : ℝ) : ℝ × ℝ :=
  (r, Real.sqrt (1 - r^2))

private theorem norm_factorFirstCorrelation_le_one {r ρ : ℝ} (hρ : ρ < 1) (hr : |r| ≤ ρ) :
    ‖factorFirstCorrelation r‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(by simpa only [factorFirstCorrelation, Real.norm_eq_abs] using hr.trans hρ.le), ?_⟩
  rw [factorFirstCorrelation, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 - r^2 ≤ 1 by linarith [sq_nonneg r])

private theorem norm_factorFirstCorrelation_sub_le {r s ρ : ℝ} (hρ : ρ < 1)
    (hr : |r| ≤ ρ) (hs : |s| ≤ ρ) :
    ‖factorFirstCorrelation r - factorFirstCorrelation s‖ ≤
      (1 + ρ / Real.sqrt (1 - ρ^2)) * |r - s| := by
  have hC : 0 ≤ ρ / Real.sqrt (1 - ρ^2) := div_nonneg ((abs_nonneg r).trans hr) (Real.sqrt_nonneg _)
  rw [Prod.norm_def, max_le_iff]
  change |r - s| ≤ _ ∧ |Real.sqrt (1 - r^2) - Real.sqrt (1 - s^2)| ≤ _
  rw [add_mul, one_mul]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hC (abs_nonneg _)),
    (correlation_complement_abs_sub_le r s ρ hρ hr hs).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

/-- The smooth-in-price factors of the price diffusion, before multiplication
by the inverse root of the conditional moment. -/
noncomputable def factorFirstPricePrefactor (x a rootV ρ : ℝ) : ℝ × ℝ :=
  (Real.exp x * Real.sqrt a * rootV) • factorFirstCorrelation ρ

/-- The coefficient hypotheses of Proposition 15.4 give uniform local
bounds on the prefactor and its price increments. The two prices are
evaluated at the same time and factor. -/
theorem factorFirstPricePrefactor_bounds {R m M V La Lv Lr ρ : ℝ}
    (hm : 0 < m) (hV : 0 ≤ V) (hLa : 0 ≤ La) (hLv : 0 ≤ Lv) (hLr : 0 ≤ Lr)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ {x y a b u v r s : ℝ}, x ∈ Icc (-R) R → y ∈ Icc (-R) R →
        a ∈ Icc m M → b ∈ Icc m M → |u| ≤ V → |v| ≤ V → |r| ≤ ρ → |s| ≤ ρ →
        |a - b| ≤ La * |x - y| → |u - v| ≤ Lv * |x - y| → |r - s| ≤ Lr * |x - y| →
        ‖factorFirstPricePrefactor x a u r‖ ≤ C ∧ ‖factorFirstPricePrefactor y b v s‖ ≤ C ∧
        ‖factorFirstPricePrefactor x a u r - factorFirstPricePrefactor y b v s‖ ≤ L * |x - y| := by
  let E := Real.exp R
  let A := Real.sqrt M
  let B := (2 * Real.sqrt m)⁻¹ * La
  let G := 1 + ρ / Real.sqrt (1 - ρ^2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨E * A * V, (E * A + E * B) * V + E * A * Lv + E * A * V * (G * Lr),
    by positivity, by positivity, ?_⟩
  intro x y a b u v r s hx hy ha hb hu hv hr hs hab huv hrs
  have hex : |Real.exp x| ≤ E := by rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hx.2
  have hey : |Real.exp y| ≤ E := by rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hy.2
  have hsa : |Real.sqrt a| ≤ A := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt ha.2
  have hsb : |Real.sqrt b| ≤ A := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hb.2
  have hsab : |Real.sqrt a - Real.sqrt b| ≤ B * |x - y| := by
    dsimp [B]
    rw [mul_assoc]
    exact (sqrt_abs_sub_le_of_pos_lower hm ha.1 hb.1).trans
      (mul_le_mul_of_nonneg_left hab (by positivity))
  have hprod {u v u' v' Cu Cv Lu Lv d : ℝ} (hu : |u'| ≤ Cu) (hv : |v| ≤ Cv)
      (hLu : |u - u'| ≤ Lu * d) (hLv : |v - v'| ≤ Lv * d) :
      |u * v - u' * v'| ≤ (Lu * Cv + Cu * Lv) * d := by
    calc
      _ ≤ |u - u'| * |v| + |u'| * |v - v'| := by
        simpa only [smul_eq_mul, Real.norm_eq_abs] using norm_smul_sub_le u u' v v'
      _ ≤ (Lu * d) * Cv + Cu * (Lv * d) :=
        add_le_add (mul_le_mul hLu hv (abs_nonneg _) ((abs_nonneg _).trans hLu))
          (mul_le_mul hu hLv (abs_nonneg _) ((abs_nonneg _).trans hu))
      _ = _ := by ring
  have hpx : |Real.exp x * Real.sqrt a * u| ≤ E * A * V := by
    rw [abs_mul, abs_mul]
    gcongr
  have hpy : |Real.exp y * Real.sqrt b * v| ≤ E * A * V := by
    rw [abs_mul, abs_mul]
    gcongr
  have hpb : |Real.exp y * Real.sqrt b| ≤ E * A := by rw [abs_mul]; gcongr
  have hbase := hprod hey hsa (abs_exp_sub_le_of_mem hx hy) hsab
  have hamp := hprod hpb hu hbase huv
  have hr₁ := norm_factorFirstCorrelation_le_one hρ hr
  have hs₁ := norm_factorFirstCorrelation_le_one hρ hs
  have hcor : ‖factorFirstCorrelation r - factorFirstCorrelation s‖ ≤ (G * Lr) * |x - y| := by
    rw [mul_assoc]
    exact (norm_factorFirstCorrelation_sub_le hρ hr hs).trans (mul_le_mul_of_nonneg_left hrs hG)
  refine ⟨?_, ?_, ?_⟩
  · rw [factorFirstPricePrefactor, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hpx hr₁ (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · rw [factorFirstPricePrefactor, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hpy hs₁ (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · unfold factorFirstPricePrefactor
    refine (norm_smul_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ (((E * A + E * B) * V + E * A * Lv) * |x - y|) * 1 +
          (E * A * V) * ((G * Lr) * |x - y|) :=
        add_le_add (mul_le_mul hamp hr₁ (norm_nonneg _) (by positivity))
          (mul_le_mul hpy hcor (norm_nonneg _) (by positivity))
      _ = _ := by ring

/-- Exact factorization of the two volatility coefficients used by the
canonical exponential-price integrals. -/
theorem OriginalLSVCoefficientValues.factorFirstPricePrefactor_eq
    (d : OriginalLSVCoefficientValues) (p : ℝ × (ℝ × ℝ) → ℝ)
    (t x y : ℝ) (ht : t ∈ Icc 0 d.T) :
    let k := Real.exp x * Real.sqrt (d.wholeSpaceEffectiveVariance p (t,(x,y)))
    let r := d.rho (t,(x,y))
    ((k * r, k * Real.sqrt (1 - r^2)) : ℝ × ℝ) =
      (Real.sqrt (d.wholeSpaceConditionalMoment p (t,x)))⁻¹ •
        factorFirstPricePrefactor x (d.a (t,x)) (Real.sqrt (Real.exp (d.ell (t,(x,y))))) r := by
  dsimp [wholeSpaceEffectiveVariance, factorFirstPricePrefactor, factorFirstCorrelation]
  rw [Real.sqrt_div (mul_nonneg (d.amin_pos.le.trans (d.a_bounds t ht x).1) (Real.exp_pos _).le),
    Real.sqrt_mul (d.amin_pos.le.trans (d.a_bounds t ht x).1)]
  apply Prod.ext <;> simp only [div_eq_mul_inv] <;> ring

end LSV
