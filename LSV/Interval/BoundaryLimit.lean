/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Occupation

/-!
# Removal of the factor cutoff in integrated test identities

Translate a fixed transition function along log U. Its first two derivatives
are uniformly bounded and eventually vanish at each point. The integrable
bounds from the occupation measure give the limit by dominated convergence.
-/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ 2 (cutoff n) :=
  (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)

private theorem cutoff_second_continuous (n : ℕ) :
    Continuous (deriv (deriv (cutoff n))) := by
  have hc : ContDiff ℝ (1+1) (cutoff n) := cutoff_smooth n
  exact (contDiff_succ_iff_deriv.mp hc).2.2.continuous_deriv le_rfl

private theorem both_zero {f : ℝ → ℝ} {x c : ℝ} (he : f =ᶠ[𝓝 x] fun _ => c) :
    deriv f x = 0 ∧ deriv (deriv f) x = 0 := by
  refine ⟨he.deriv_eq.trans (deriv_const x c),?_⟩
  rw [he.deriv.deriv_eq]
  simp

private theorem derivatives_zero {n : ℕ} {s : ℝ}
    (h : s < n ∨ (n : ℝ)+1 < s) :
    deriv (cutoff n) s = 0 ∧ deriv (deriv (cutoff n)) s = 0 := by
  rcases h with h | h
  · apply both_zero (c := 1)
    filter_upwards [gt_mem_nhds h] with z hz
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · apply both_zero (c := 0)
    filter_upwards [lt_mem_nhds h] with z hz
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ s : ℝ,
      ‖deriv (cutoff n) s‖ ≤ K ∧ ‖deriv (deriv (cutoff n)) s‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((cutoff_contDiff 0).continuous_deriv le_rfl).continuousOn
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (cutoff_second_continuous 0).continuousOn
  refine ⟨max 0 (max K L),le_max_left _ _,?_⟩
  intro n s
  by_cases h : s < n ∨ (n : ℝ)+1 < s
  · obtain ⟨h₁,h₂⟩ := derivatives_zero h
    simp [h₁,h₂]
  push Not at h
  have hs : s-n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩
  have he : cutoff n = fun x => cutoff 0 (x - n) := by
    funext x
    unfold cutoff
    congr 1
    push_cast
    ring
  have hd : deriv (cutoff n) = fun x => deriv (cutoff 0) (x - n) := by
    funext x
    rw [he, deriv_comp_sub_const]
  rw [hd,deriv_comp_sub_const]
  exact ⟨(hK _ hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hL _ hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {g F : Ω → ℝ}

/-- The term where no derivative hits the cutoff. -/
theorem cutoff_integral (hg : Measurable g) (hi : Integrable F m) :
    Tendsto (fun n => ∫ w, cutoff n (g w) * F w ∂m) atTop (𝓝 (∫ w, F w ∂m)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => ‖F w‖)
    (fun n => (((cutoff_contDiff n).continuous.measurable.comp hg).aestronglyMeasurable).mul
      hi.aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun w => ?_
    have h : ‖cutoff n (g w)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (show 0 ≤ cutoff n (g w) from Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  · refine ae_of_all _ fun w => tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_eventually (g w)] with n hn
    simp [hn.1]

/-- Every first and second derivative error vanishes in L¹. -/
theorem cutoff_errors (hg : Measurable g) (hi : Integrable F m) :
    Tendsto (fun n => ∫ w, |deriv (cutoff n) (g w) * F w| ∂m) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ w, |deriv (deriv (cutoff n)) (g w) * F w| ∂m) atTop (𝓝 0) := by
  obtain ⟨K,_,h⟩ := cutoff_uniform
  have main (D : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (D n))
      (hb : ∀ n s, ‖D n s‖ ≤ K) (hz : ∀ (n : ℕ) (s : ℝ), s < (n : ℝ) → D n s = 0) :
      Tendsto (fun n => ∫ w, |D n (g w) * F w| ∂m) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := m)
      (F := fun n w => |D n (g w) * F w|) (f := fun _ => (0 : ℝ)) (fun w => K * ‖F w‖)
      (fun n => continuous_abs.comp_aestronglyMeasurable
        (((hc n).measurable.comp hg).aestronglyMeasurable.mul hi.aestronglyMeasurable))
      (hi.norm.const_mul K) (fun n => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs, norm_mul]
        exact mul_le_mul_of_nonneg_right (hb n _) (norm_nonneg _))
      (ae_of_all _ fun w => tendsto_const_nhds.congr' (by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (g w))]
          with n hn
        simp [hz n (g w) hn]))
    simpa using ht
  exact ⟨main (fun n => deriv (cutoff n))
    (fun n => (cutoff_contDiff n).continuous_deriv le_rfl) (fun n s => (h n s).1)
    (fun _ _ hn => (derivatives_zero (Or.inl hn)).1),
    main (fun n => deriv (deriv (cutoff n))) cutoff_second_continuous
      (fun n s => (h n s).2) (fun _ _ hn => (derivatives_zero (Or.inl hn)).2)⟩

variable {d : Model} {P : Potential d} {D : Directions d}
  {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

/-- The integrable majorant multiplying the derivatives of the cutoff in
the product rule, up to a uniform bound on the test and its first derivatives. -/
def boundaryWeight (P : Potential d) (p : Cylinder → ℝ) (w : Point) : ℝ :=
  |P.action w| + P.energy w +
  |d.eta w * P.phiY (Potential.ty w)| * (d.eta w + Real.sqrt (d.variance p w))

theorem DensityLimit.boundary_errors (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    {μ₀ μT : ProbabilityMeasure (ℝ × ℝ)} (h₀ : P.Initial μ₀)
    (hT : ∀ᵐ w ∂(μT : Measure (ℝ × ℝ)), w.2 ∈ d.I)
    (hbal : P.TruncatedBalance μ₀ μT (d.occupation p)) :
    Tendsto (fun n => ∫ w, |deriv (cutoff n) (P.phi (Potential.ty w)) *
      boundaryWeight P p w| ∂d.occupation p) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ w, |deriv (deriv (cutoff n)) (P.phi (Potential.ty w)) *
      boundaryWeight P p w| ∂d.occupation p) atTop (𝓝 0) := by
  obtain ⟨ha,he,hm,_⟩ := H.boundary_control B A hp hp0 h₀ hT hbal
  have mt : Measurable Potential.ty :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact cutoff_errors (g := fun w => P.phi (Potential.ty w)) (F := boundaryWeight P p)
    (P.mU.log.comp mt) ((ha.abs.add he).add hm)

/-- The extra weak derivative of the root cutoff, raised to the r-th
power and integrated against p, tends to zero for every admissible r. -/
theorem DensityLimit.root_cutoff_error (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    {μ₀ μT : ProbabilityMeasure (ℝ × ℝ)} (h₀ : P.Initial μ₀)
    (hT : ∀ᵐ w ∂(μT : Measure (ℝ × ℝ)), w.2 ∈ d.I)
    (hbal : P.TruncatedBalance μ₀ μT (d.occupation p)) :
    ∀ r : ℝ, B.Allows r →
      Tendsto (fun n => ∫ w, |deriv (cutoff n) (P.phi (Potential.ty w)) *
        P.phiY (Potential.ty w)|^r ∂d.occupation p) atTop (𝓝 0) := by
  intro r hr
  obtain ⟨_,_,_,h⟩ := H.boundary_control B A hp hp0 h₀ hT hbal
  have hi := h r hr
  have hr0 := zero_lt_one.trans hr.1
  obtain ⟨K,_,hk⟩ := cutoff_uniform
  let g := fun w => P.phi (Potential.ty w)
  let Y := fun w => P.phiY (Potential.ty w)
  have mt : Measurable Potential.ty :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have mg : Measurable g := P.mU.log.comp mt
  have my : Measurable Y := (P.my.comp mt).div (P.mU.comp mt)
  have hlim := tendsto_integral_of_dominated_convergence (μ := d.occupation p)
    (F := fun n w => |deriv (cutoff n) (g w) * Y w|^r) (f := fun _ => (0 : ℝ))
    (fun w => K^r * |Y w|^r)
    (fun n => by
      have md := ((cutoff_contDiff n).continuous_deriv le_rfl).measurable.comp mg
      exact ((continuous_abs.measurable.comp (md.mul my)).pow_const r).aestronglyMeasurable)
    (hi.const_mul (K^r)) (fun n => ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hb := (hk n (g w)).1
      rw [Real.norm_eq_abs] at hb
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hb hr0.le)
        (Real.rpow_nonneg (abs_nonneg _) _))
    (ae_of_all _ fun w => tendsto_const_nhds.congr' (by
      filter_upwards [cutoff_eventually (g w)] with n hn
      simp only [hn.2,zero_mul,abs_zero,Real.zero_rpow hr0.ne']))
  simpa only [integral_zero] using hlim


end
end LSV.Interval
