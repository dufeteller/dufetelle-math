/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentAlgebra
import LSV.Classical.WholeSpaceUniformGaussianMoment
import LSV.Classical.GaussianTimewiseBudgets
import LSV.ContinuousLawMomentConvergence
import Mathlib.Tactic

/-! Uniform-in-time moment convergence on the periodic subsequence at a fixed outer index. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

theorem uniform_moment_bridge {Ω ι : Type*} [MeasurableSpace Ω]
    (P : ℕ → ι → ProbabilityMeasure Ω) (Q : ι → ProbabilityMeasure Ω)
    (f : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ n t, MemLp f 2 (P n t : Measure Ω))
    (hQ : ∀ t, MemLp f 2 (Q t : Measure Ω))
    (hPb : ∀ n t, (∫ x, (f x)^2 ∂(P n t : Measure Ω)) ≤ C)
    (hQb : ∀ t, (∫ x, (f x)^2 ∂(Q t : Measure Ω)) ≤ C)
    (hclip : ∀ R : ℝ, 0 < R → ∀ e : ℝ, 0 < e → ∃ N : ℕ,
      ∀ n ≥ N, ∀ t : ι,
        |(∫ x, scalarClip R (f x) ∂(P n t : Measure Ω)) -
          (∫ x, scalarClip R (f x) ∂(Q t : Measure Ω))| < e) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, ∀ t : ι,
      |(∫ x, f x ∂(P n t : Measure Ω)) -
        (∫ x, f x ∂(Q t : Measure Ω))| < e := by
  intro e he
  let R : ℝ := 1 + 8*C/e
  have hR : 0 < R := by dsimp [R]; positivity
  have hRe : e*R = e+8*C := by
    dsimp [R]
    field_simp [he.ne']
    <;> ring
  have htail : C/R < e/4 := by
    apply (div_lt_iff₀ hR).mpr
    nlinarith only [hRe, hC, he]
  obtain ⟨N,hN⟩ := hclip R hR (e/2) (by linarith)
  refine ⟨N, ?_⟩
  intro n hn t
  have hp := scalarClip_integral_error (P n t : Measure Ω) f (hP n t) C R hR (hPb n t)
  have hq := scalarClip_integral_error (Q t : Measure Ω) f (hQ t) C R hR (hQb t)
  have hm := hN n hn t
  let a := ∫ x, f x ∂(P n t : Measure Ω)
  let b := ∫ x, scalarClip R (f x) ∂(P n t : Measure Ω)
  let c := ∫ x, scalarClip R (f x) ∂(Q t : Measure Ω)
  let d := ∫ x, f x ∂(Q t : Measure Ω)
  change |a-b| ≤ C/R at hp
  change |d-c| ≤ C/R at hq
  change |b-c| < e/2 at hm
  change |a-d| < e
  have h1 := abs_sub_le a b d
  have h2 := abs_sub_le b c d
  rw [abs_sub_comm c d] at h2
  linarith only [h1,h2,hp,hq,hm,htail]


theorem uniform_bcf_to_moment {Ω ι : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ω] [BorelSpace Ω]
    (P : ℕ→ι→ProbabilityMeasure Ω) (Q : ι→ProbabilityMeasure Ω)
    (f : Ω→ℝ) (hf : Continuous f) (C : ℝ) (hC : 0≤C)
    (hP : ∀ n t, MemLp f 2 (P n t : Measure Ω))
    (hQ : ∀ t, MemLp f 2 (Q t : Measure Ω))
    (hPb : ∀ n t, (∫ x,(f x)^2 ∂(P n t : Measure Ω))≤C)
    (hQb : ∀ t, (∫ x,(f x)^2 ∂(Q t : Measure Ω))≤C)
    (hconv : ∀ g : Ω→ᵇℝ,TendstoUniformly
      (fun n t=>∫ x,g x ∂(P n t : Measure Ω))
      (fun t=>∫ x,g x ∂(Q t : Measure Ω)) atTop) :
    ∀ e>0,∃ N : ℕ,∀ n≥N,∀ t,
      |(∫ x,f x ∂(P n t : Measure Ω))-(∫ x,f x ∂(Q t : Measure Ω))|<e := by
  apply uniform_moment_bridge P Q f C hC hP hQ hPb hQb
  intro R hR e he
  let g : Ω→ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x=>scalarClip R (f x)) (by unfold scalarClip; fun_prop) R
    (fun x=>scalarClip_bound R hR.le (f x))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp (hconv g) e he)
  refine ⟨N,fun n hn t=>?_⟩
  have hh := hN n hn t
  rw [Real.dist_eq,abs_sub_comm] at hh
  exact hh

theorem gaussian_exp_square_bound (r κ z : ℝ) (hκ : 0<κ) :
    (Real.exp (r*z))^2≤Real.exp (r^2/κ)*Real.exp (κ*z^2) := by
  rw [pow_two,←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := linear_gaussian_exponent (2*r) z κ hκ
  have he : (2*r)^2/(4*κ)=r^2/κ := by ring
  rw [he] at h
  linarith

theorem gaussian_exp_L2 (μ : Measure (ℝ×ℝ)) [IsProbabilityMeasure μ]
    (r κ B : ℝ) (hκ : 0<κ)
    (hi : Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) μ)
    (hb : (∫ z : ℝ × ℝ,Real.exp (κ*z.2^2) ∂μ)≤B) :
    MemLp (fun z : ℝ×ℝ=>Real.exp (r*z.2)) 2 μ ∧
      (∫ z : ℝ × ℝ,(Real.exp (r*z.2))^2 ∂μ)≤Real.exp (r^2/κ)*B := by
  have hm : Continuous (fun z : ℝ×ℝ=>Real.exp (r*z.2)) := by fun_prop
  have hi' : Integrable (fun z : ℝ×ℝ=>(Real.exp (r*z.2))^2) μ := by
    apply (hi.const_mul (Real.exp (r^2/κ))).mono' (hm.pow 2).aestronglyMeasurable
    exact ae_of_all _ (fun z=>by
      change ‖(Real.exp (r*z.2))^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact gaussian_exp_square_bound r κ z.2 hκ)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi',?_⟩
  have hh := integral_mono hi' (hi.const_mul (Real.exp (r^2/κ)))
    (fun z=>gaussian_exp_square_bound r κ z.2 hκ)
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

-- Fixed outer n: no uniform Gaussian constant across the Heston sequence.
theorem uniform_exponential_moment_transfer {ι : Type*}
    (P : ℕ→ι→ProbabilityMeasure (ℝ×ℝ)) (Q : ι→ProbabilityMeasure (ℝ×ℝ))
    (r κ B M : ℝ) (hκ : 0<κ) (hB : 0≤B)
    (hP : ∀ n t,Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (P n t : Measure _))
    (hQ : ∀ t,Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (Q t : Measure _))
    (hPb : ∀ n t,(∫ z : ℝ × ℝ,Real.exp (κ*z.2^2) ∂(P n t : Measure _))≤B)
    (hQb : ∀ t,(∫ z : ℝ × ℝ,Real.exp (κ*z.2^2) ∂(Q t : Measure _))≤B)
    (hM : ∀ t,(∫ z : ℝ × ℝ,Real.exp (r*z.2) ∂(Q t : Measure _))≤M)
    (hconv : ∀ g : (ℝ×ℝ)→ᵇℝ,TendstoUniformly
      (fun n t=>∫ x,g x ∂(P n t : Measure _))
      (fun t=>∫ x,g x ∂(Q t : Measure _)) atTop) :
    ∃ N : ℕ,∀ n≥N,∀ t,
      (∫ z : ℝ × ℝ,Real.exp (r*z.2) ∂(P n t : Measure _))≤M+1 := by
  have hp (n t) := gaussian_exp_L2 (P n t : Measure _) r κ B hκ (hP n t) (hPb n t)
  have hq t := gaussian_exp_L2 (Q t : Measure _) r κ B hκ (hQ t) (hQb t)
  obtain ⟨N,hN⟩ := uniform_bcf_to_moment P Q (fun z=>Real.exp (r*z.2))
    (by fun_prop) (Real.exp (r^2/κ)*B) (by positivity)
    (fun n t=>(hp n t).1) (fun t=>(hq t).1) (fun n t=>(hp n t).2)
    (fun t=>(hq t).2) hconv 1 (by norm_num)
  refine ⟨N,fun n hn t=>?_⟩
  linarith [(abs_lt.mp (hN n hn t)).2,hM t]

-- Exact envelopes once the actual centered coefficient is identified as a
-- convex combination of shifted kernel averages and zero.
theorem logvariance_power_envelope (ell z p : ℝ) (hp : 0≤p)
    (hl : min 0 (z-1)≤ell) (hu : ell≤max 0 (z+1)) :
    Real.exp (p*ell)≤1+Real.exp p*Real.exp (p*z) ∧
    Real.exp (-p*ell)≤1+Real.exp p*Real.exp (-p*z) := by
  constructor
  · rcases le_total (z+1) 0 with h|h
    · rw [max_eq_left h] at hu
      have hh := Real.exp_le_exp.mpr (show p*ell≤0 by nlinarith [mul_nonneg hp (neg_nonneg.mpr hu)])
      rw [Real.exp_zero] at hh
      linarith [Real.exp_pos p,Real.exp_pos (p*z),mul_nonneg (Real.exp_pos p).le (Real.exp_pos (p*z)).le]
    · rw [max_eq_right h] at hu
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hp)
      rw [show p*(z+1)=p+p*z by ring,Real.exp_add] at hh
      linarith
  · rcases le_total 0 (z-1) with h|h
    · rw [min_eq_left h] at hl
      have hh := Real.exp_le_exp.mpr (show -p*ell≤0 by nlinarith [mul_nonneg hp hl])
      rw [Real.exp_zero] at hh
      linarith [mul_nonneg (Real.exp_pos p).le (Real.exp_pos (-p*z)).le]
    · rw [min_eq_right h] at hl
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (show -p≤0 by linarith))
      rw [show -p*(z-1)=p+(-p*z) by ring,Real.exp_add] at hh
      linarith

-- Extract the common Gaussian bound for the actual centered periodic laws.
-- The proof is the inner-law part of uniform_factor_gaussian_moment.
theorem actual_centered_periodic_gaussian
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure _)) :
    ∃ κ B : ℝ,0<κ ∧ 0≤B ∧
      ∀ j (t : Icc (0:ℝ) d.T),
        let Q := d.periodicEntropyFamilyLaw hT lam hlam μ₀ (C.subsequence j) t
        Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (Q : Measure _) ∧
        (∫ z : ℝ × ℝ,Real.exp (κ*z.2^2) ∂(Q : Measure (ℝ × ℝ)))≤B := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩ := d.classical_actual_uniform_gaussian hT lam hlampos μ₀ hi₀
  refine ⟨κ,B,hκ,hB,?_⟩
  intro j t
  let k := C.subsequence j
  let g := d.classicalScalarCurve hT k lam hlam μ₀
  let F := d.periodicEntropyFamily hT lam hlam μ₀
  have hb := (hbudget k (F.systems k) (F.limit k)).1 t t.2
  have hm := centeredTorusRepresentative_measurable g.initial.Lx g.initial.Ly
  have hf : StronglyMeasurable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) :=
    (show Continuous (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) by fun_prop).stronglyMeasurable
  change Integrable _ (Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly) _) ∧ _
  constructor
  · exact (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr hb.1
  · change (∫ z : ℝ × ℝ,Real.exp (κ*z.2^2) ∂Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly) _)≤B
    rw [integral_map_of_stronglyMeasurable hm hf]
    exact hb.2


end
end LSV.HestonPreparation
