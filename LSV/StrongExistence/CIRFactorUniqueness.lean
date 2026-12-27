/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.StoppedLipschitzFactor
import LSV.StrongExistence.FactorFirstPricePrefactor
import LSV.StrongExistence.AdaptedPlanarExit

/-! Compact localization for pathwise comparison of positive CIR factors. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LSV

/-- On the nonnegative half-line the CIR diffusion satisfies the
Yamada–Watanabe square-root modulus. -/
theorem cir_square_root_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ |x - y| := by
  have oneSide (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      (Real.sqrt u - Real.sqrt v)^2 ≤ v - u := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (Real.sqrt_nonneg u)
    nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt (hu.trans huv), h]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using oneSide x y hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), ← neg_sub, neg_sq]
    exact oneSide y x hy h

/-- The positive localization stops at either boundary of the compact
factor interval. The planar lift encodes both inequalities in one ball. -/
noncomputable def positiveFactorExit {T : ℝ} (hT : 0 ≤ T) (r : ℝ) (u : C(Icc (0 : ℝ) T, ℝ)) :
    Icc (0 : ℝ) T :=
  planarPathExit T hT r ⟨fun t => (u t, r + r⁻¹ - u t),
    u.continuous.prodMk (continuous_const.sub u.continuous)⟩

theorem positiveFactorExit_isStoppingTime {T : ℝ} [Fact (0 ≤ T)]
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0 : ℝ) T, ℝ)) (hX : StronglyAdapted ℱ (fun t ω => X ω t)) (r : ℝ) :
    IsStoppingTime ℱ (fun ω => (positiveFactorExit Fact.out r (X ω) : WithTop (Icc (0 : ℝ) T))) := by
  apply planarPathExit_adapted ℱ (fun ω => ⟨fun t => (X ω t,r+r⁻¹-X ω t),
    (X ω).continuous.prodMk (continuous_const.sub (X ω).continuous)⟩) _ r
  exact fun t => (hX t).prodMk (stronglyMeasurable_const.sub (hX t))

theorem mem_Icc_of_positive_time_before_factor_exit {T s r : ℝ} (hT : 0 ≤ T)
    (hs : s ∈ Icc 0 T) (hsp : 0 < s) (u : C(Icc (0 : ℝ) T, ℝ))
    (hle : s ≤ (positiveFactorExit hT r u).val) :
    u (scalarTimeClamp T hT s) ∈ Icc r⁻¹ r := by
  let Z : VectorPath T := ⟨fun t => (u t, r+r⁻¹-u t),
    u.continuous.prodMk (continuous_const.sub u.continuous)⟩
  have h := norm_le_of_positive_time_before_planar_exit hT hs hsp Z hle
  have h₁ := (norm_fst_le (Z (scalarTimeClamp T hT s))).trans h
  have h₂ := (norm_snd_le (Z (scalarTimeClamp T hT s))).trans h
  change |u (scalarTimeClamp T hT s)| ≤ r at h₁
  change |r + r⁻¹ - u (scalarTimeClamp T hT s)| ≤ r at h₂
  exact ⟨by linarith [(abs_le.mp h₂).2], (abs_le.mp h₁).2⟩

/-- The positive-factor stopping times increase with the compact interval. -/
theorem positiveFactorExit_mono {T : ℝ} (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, ℝ))
    {r R : ℝ} (hr : 0 < r) (hle : r ≤ R) :
    positiveFactorExit hT r u ≤ positiveFactorExit hT R u := by
  let Z := fun k : ℝ => (⟨fun t => (u t,k+k⁻¹-u t),
    u.continuous.prodMk (continuous_const.sub u.continuous)⟩ : VectorPath T)
  change planarPathExit T hT r (Z r) ≤ planarPathExit T hT R (Z R)
  by_contra! h
  let t := planarPathExit T hT R (Z R)
  have ht : t.val < T := (show t.val < (planarPathExit T hT r (Z r)).val from h).trans_le
    (planarPathExit T hT r (Z r)).property.2
  have ha := (planarPathAlive_iff_lt_exit T hT r t ht (Z r)).2 h
  have hb : PlanarPathAlive R t (Z R) := by
    apply (planarPathAlive_iff hT _ _ _).2
    intro s hs
    have hh := (planarPathAlive_iff hT _ _ _).1 ha s hs
    rw [Prod.norm_def, max_lt_iff] at hh ⊢
    change |u s| < r ∧ |r + r⁻¹ - u s| < r at hh
    change |u s| < R ∧ |R + R⁻¹ - u s| < R
    have hx : r⁻¹ < u s := by linarith [(abs_lt.mp hh.2).2]
    have hu : u s < R := (le_abs_self _).trans_lt (hh.1.trans_le hle)
    have hR : 0 < R := hr.trans_le hle
    exact ⟨hh.1.trans_le hle, abs_lt.mpr
      ⟨by linarith [inv_pos.mpr hR], by linarith [(inv_anti₀ hr hle).trans_lt hx]⟩⟩
  exact (lt_irrefl t) ((planarPathAlive_iff_lt_exit T hT R t ht (Z R)).1 hb)

/-- A continuous strictly positive path on the full horizon eventually
survives all the compact positive-factor localizations. -/
theorem positiveFactorExit_exhausts {T : ℝ} (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, ℝ))
    (hu : ∀ t, 0 < u t) :
    ∃ j : ℕ, ∀ n ≥ j, (positiveFactorExit hT (n + 1 : ℝ) u).val = T := by
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let t₁ : Icc (0 : ℝ) T := ⟨T,hT,le_rfl⟩
  have hn : (univ : Set (Icc (0 : ℝ) T)).Nonempty := ⟨t₀,mem_univ _⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn hn u.continuous.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn hn u.continuous.continuousOn
  have ha' (t : Icc (0 : ℝ) T) : u a ≤ u t := ha (mem_univ _)
  have hb' (t : Icc (0 : ℝ) T) : u t ≤ u b := hb (mem_univ _)
  obtain ⟨j,hj⟩ := exists_nat_gt (max (u a)⁻¹ (u b))
  refine ⟨j, fun n hn => ?_⟩
  let r := (n + 1 : ℝ)
  let Z : VectorPath T := ⟨fun t => (u t,r+r⁻¹-u t),
    u.continuous.prodMk (continuous_const.sub u.continuous)⟩
  have hR : (j : ℝ) < r := by dsimp [r]; exact_mod_cast Nat.lt_succ_of_le hn
  have hr : 0 < r := by dsimp [r]; positivity
  have h₁ (t : Icc (0 : ℝ) T) : u t < r := (hb' t).trans_lt ((le_max_right _ _).trans_lt (hj.trans hR))
  have h₂ (t : Icc (0 : ℝ) T) : r⁻¹ < u t := by
    have h : (u a)⁻¹ < r := (le_max_left _ _).trans_lt (hj.trans hR)
    have h' := (inv_lt_inv₀ hr (inv_pos.mpr (hu a))).2 h
    rw [inv_inv] at h'
    exact h'.trans_le (ha' t)
  have halive : PlanarPathAlive r t₁ Z := by
    apply (planarPathAlive_iff hT _ _ _).2
    intro t _
    rw [Prod.norm_def, max_lt_iff]
    change |u t| < r ∧ |r + r⁻¹ - u t| < r
    rw [abs_of_pos (hu _), abs_lt]
    exact ⟨h₁ t, by constructor <;> linarith [h₁ t,h₂ t, inv_pos.mpr hr]⟩
  exact le_antisymm (planarPathExit T hT r Z).property.2 (planarPathAlive_le_exit T hT r t₁ Z halive)

/-- Two positive CIR factors agree up to a common compact stop once their
common-driver difference has its quadratic compensator. The drift is the
actual difference of the two affine drifts. -/
theorem cir_stopped_factor_difference_zero
    {T : ℝ} (hT : 0 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X Y : Ω → C(Icc (0 : ℝ) T, ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (κ σ : ℝ) (τ : Ω → Icc (0 : ℝ) T) (hτ : Measurable τ)
    (N : Icc (0 : ℝ) T → Ω → ℝ)
    (hN₀ : ∀ᵐ ω ∂μ, N ⟨0,le_rfl,hT⟩ ω = 0)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0,le_rfl,hT⟩ = Y ω ⟨0,le_rfl,hT⟩)
    (hEq : ∀ᵐ ω ∂μ, ∀ t,
      X ω (min t (τ ω)) - Y ω (min t (τ ω)) = N t ω +
        ∫ s in Ioc 0 (min t (τ ω)).val,
          -κ * (X ω (scalarTimeClamp T hT s) - Y ω (scalarTimeClamp T hT s)))
    (m r : ℝ) (hm : 0 < m) (hr : 0 ≤ r)
    (hK : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 T, s ≤ (τ ω).val →
      X ω (scalarTimeClamp T hT s) ∈ Icc m r ∧
        Y ω (scalarTimeClamp T hT s) ∈ Icc m r)
    (hQ : Martingale (fun t ω => (N t ω)^2 -
      ∫ s in Ioc 0 (min t (τ ω)).val,
        (σ * Real.sqrt (X ω (scalarTimeClamp T hT s)) -
          σ * Real.sqrt (Y ω (scalarTimeClamp T hT s)))^2) ℱ μ) :
    ∀ᵐ ω ∂μ, ∀ t, X ω (min t (τ ω)) = Y ω (min t (τ ω)) := by
  let D : Ω → C(Icc (0 : ℝ) T, ℝ) := fun ω => ⟨fun t => X ω (min t (τ ω)) - Y ω (min t (τ ω)),
    ((X ω).continuous.sub (Y ω).continuous).comp (continuous_id.min continuous_const)⟩
  let U := fun s ω => X ω (scalarTimeClamp T hT s)
  let V := fun s ω => Y ω (scalarTimeClamp T hT s)
  let g := fun s ω => (Iic (τ ω).val).indicator (fun s => -κ * (U s ω - V s ω)) s
  let q := fun s ω => (Iic (τ ω).val).indicator
    (fun s => (σ * Real.sqrt (U s ω) - σ * Real.sqrt (V s ω))^2) s
  have hEval : Continuous (fun w : C(Icc (0 : ℝ) T, ℝ) × Icc (0 : ℝ) T => w.1 w.2) := by fun_prop
  have hD : Measurable D := ContinuousMap.measurable_iff_eval.2 (fun t =>
    (hEval.measurable.comp (hX.prodMk (measurable_const.min hτ))).sub
      (hEval.measurable.comp (hY.prodMk (measurable_const.min hτ))))
  have hU : Measurable (fun w : ℝ × Ω => U w.1 w.2) :=
    hEval.measurable.comp ((hX.comp measurable_snd).prodMk
      ((scalarTimeClamp T hT).continuous.measurable.comp measurable_fst))
  have hV : Measurable (fun w : ℝ × Ω => V w.1 w.2) :=
    hEval.measurable.comp ((hY.comp measurable_snd).prodMk
      ((scalarTimeClamp T hT).continuous.measurable.comp measurable_fst))
  have hp := measurableSet_le measurable_fst (measurable_subtype_coe.comp (hτ.comp measurable_snd))
  have hg : Measurable (fun w : ℝ × Ω => g w.1 w.2) :=
    (measurable_const.mul (hU.sub hV)).ite hp measurable_const
  have hq : Measurable (fun w : ℝ × Ω => q w.1 w.2) :=
    (((measurable_const.mul hU.sqrt).sub (measurable_const.mul hV.sqrt)).pow_const 2).ite hp measurable_const
  have hEq' : ∀ᵐ ω ∂μ, ∀ t, D ω t = N t ω + ∫ s in Ioc 0 t.val, g s ω := by
    filter_upwards [hEq] with ω hω t
    change _ = _ + ∫ s in Ioc 0 t.val, (Iic (τ ω).val).indicator (fun s => -κ * (U s ω - V s ω)) s
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
    exact hω t
  have hQ' : Martingale (fun t ω => (N t ω)^2 - ∫ s in Ioc 0 t.val, q s ω) ℱ μ := by
    convert hQ using 1
    ext t ω
    dsimp only [q,U,V]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
    rfl
  have hD' : ∀ᵐ ω ∂μ, ∀ t, |D ω t| ≤ 2 * r := by
    filter_upwards [hK,hinit] with ω hω h₀ t
    let u := min t (τ ω)
    by_cases h : 0 < u.val
    · have he : scalarTimeClamp T hT u.val = u :=
        Subtype.ext (scalarTimeClamp_value T hT u.val u.property)
      obtain ⟨hx,hy⟩ := hω u.val ⟨h,u.property.2⟩ (min_le_right _ _)
      rw [he] at hx hy
      change |X ω u - Y ω u| ≤ 2 * r
      apply (abs_sub _ _).trans
      rw [abs_of_pos (hm.trans_le hx.1),abs_of_pos (hm.trans_le hy.1)]
      linarith [hx.2,hy.2]
    · have he : u = ⟨0,le_rfl,hT⟩ := Subtype.ext (le_antisymm (le_of_not_gt h) u.property.1)
      change |X ω u - Y ω u| ≤ _
      rw [he,h₀,sub_self,abs_zero]
      positivity
  let C := (2 * Real.sqrt m)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ᵐ w : ℝ × Ω ∂(volume.restrict (Ioc 0 T)).prod μ,
      let x := D w.2 (scalarTimeClamp T hT w.1)
      (g w.1 w.2)^2 ≤ κ^2 * x^2 ∧ 0 ≤ q w.1 w.2 ∧ q w.1 w.2 ≤ (|σ| * C)^2 * x^2 := by
    have hfst : ∀ᵐ w : ℝ × Ω ∂(volume.restrict (Ioc 0 T)).prod μ, w.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hsnd : ∀ᵐ w : ℝ × Ω ∂(volume.restrict (Ioc 0 T)).prod μ, ∀ s ∈ Ioc 0 T, s ≤ (τ w.2).val →
        U s w.2 ∈ Icc m r ∧ V s w.2 ∈ Icc m r := Measure.quasiMeasurePreserving_snd.ae hK
    filter_upwards [hfst,hsnd] with w hw hk
    by_cases ha : w.1 ∈ Iic (τ w.2).val
    · obtain ⟨hx,hy⟩ := hk w.1 hw ha
      have ht : scalarTimeClamp T hT w.1 ≤ τ w.2 := by
        change (scalarTimeClamp T hT w.1).val ≤ _
        rwa [scalarTimeClamp_value T hT w.1 (Ioc_subset_Icc_self hw)]
      let a := U w.1 w.2
      let b := V w.1 w.2
      have hd : D w.2 (scalarTimeClamp T hT w.1) = a - b := by
        change X w.2 (min _ _) - Y w.2 (min _ _) = _
        rw [min_eq_left ht]
      dsimp only [g,q]
      rw [indicator_of_mem ha, indicator_of_mem ha, hd]
      refine ⟨?_, sq_nonneg _, ?_⟩
      · change (-κ * (a-b))^2 ≤ _
        rw [mul_pow,neg_sq]
      · have hb := sqrt_abs_sub_le_of_pos_lower hm hx.1 hy.1
        have h : |σ * Real.sqrt a - σ * Real.sqrt b| ≤ (|σ| * C) * |a-b| := by
          rw [← mul_sub,abs_mul,mul_assoc]
          exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        change (σ * Real.sqrt a - σ * Real.sqrt b)^2 ≤ _
        simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
    · dsimp only [g,q]
      rw [indicator_of_notMem ha,indicator_of_notMem ha,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact ⟨by positivity,le_rfl,by positivity⟩
  have h := stopped_lipschitz_factor_difference_zero hT μ ℱ D hD N g q hg hq hQ' hN₀ hEq'
    (2*r) (κ^2) ((|σ| * C)^2) (by positivity) (sq_nonneg _) (sq_nonneg _) hD' hbound
  exact h.mono (fun _ hw t => sub_eq_zero.mp (hw t))

end LSV
