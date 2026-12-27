/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The initial-time exponential weight that controls normalized
Volterra memory. -/

open MeasureTheory Set Filter
open scoped Interval Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- At time zero use the limiting value zero. Away from the initial
point the weight is the exponential of the reverse integral. -/
noncomputable def initialVolterraWeight (L : ℝ → ℝ) (T t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(∫ u in t..T, L u)) else 0

theorem initialVolterraWeight_ratio (L : ℝ → ℝ) {s t T : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : IntervalIntegrable L volume s t)
    (htT : IntervalIntegrable L volume t T) :
    initialVolterraWeight L T s/initialVolterraWeight L T t =
      Real.exp (-(∫ u in s..t, L u)) := by
  rw [initialVolterraWeight,initialVolterraWeight,ite_eq_left hs,ite_eq_left ht,
    ← Real.exp_sub, ← intervalIntegral.integral_add_adjacent_intervals hst htT]
  congr 1
  abel

/-- For nonnegative damping the weight is positive, at most one,
and monotone on the physical time interval. -/
theorem initialVolterraWeight_pos_le_one (L : ℝ → ℝ) {T t : ℝ}
    (ht : t ∈ Ioc 0 T) (hL : ∀ u ∈ Icc t T, 0 ≤ L u) :
    0 < initialVolterraWeight L T t ∧ initialVolterraWeight L T t ≤ 1 := by
  rw [initialVolterraWeight,ite_eq_left ht.1]
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.2 hL))⟩

/-- An antitone damping rate controls all earlier weight ratios by a
single exponential with its right endpoint rate. -/
theorem initialVolterraWeight_ratio_le (L : ℝ → ℝ) {s t T : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ∈ Ioc 0 T)
    (hL : AntitoneOn L (Ioc 0 T))
    (hI : ∀ x ∈ Ioc 0 T, ∀ y ∈ Ioc 0 T, IntervalIntegrable L volume x y) :
    initialVolterraWeight L T s/initialVolterraWeight L T t ≤
      Real.exp (-L t*(t-s)) := by
  rcases hs.eq_or_lt with he | hs
  · subst s
    rw [initialVolterraWeight,ite_eq_right (lt_irrefl _),zero_div]
    exact Real.exp_nonneg _
  have hsI : s ∈ Ioc 0 T := ⟨hs,hst.trans ht.2⟩
  have hTI : T ∈ Ioc 0 T := ⟨ht.1.trans_le ht.2,le_rfl⟩
  have hB : (t-s)*L t ≤ ∫ u in s..t,L u := by
    have hh := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := L t))
      (hI s hsI t ht) (fun u hu => hL ⟨hs.trans_le hu.1,hu.2.trans ht.2⟩ ht hu.2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  rw [initialVolterraWeight_ratio L hs ht.1 (hI s hsI t ht) (hI t ht T hTI),Real.exp_le_exp]
  linarith only [hB]

/-- The domination (L(u)ge 1/u) forces the weight to vanish at the
initial point, with the explicit linear upper envelope (t/T). -/
theorem initialVolterraWeight_le_time_ratio (L : ℝ → ℝ) {t T : ℝ} (ht : 0 < t)
    (htT : t ≤ T) (hL : ∀ u ∈ Icc t T, u⁻¹ ≤ L u)
    (hI : IntervalIntegrable L volume t T) :
    initialVolterraWeight L T t ≤ t/T := by
  have hT := ht.trans_le htT
  have hInvC : ContinuousOn (fun u : ℝ => u⁻¹) (Icc t T) :=
    continuousOn_inv₀.mono fun u hu => (ht.trans_le hu.1).ne'
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume t T := hInvC.intervalIntegrable_of_Icc htT
  have hB := intervalIntegral.integral_mono_on htT hInv hI hL
  have hz : (0:ℝ) ∉ [[t,T]] := by rw [uIcc_of_le htT]; exact fun h => ht.not_ge h.1
  rw [integral_inv hz] at hB
  rw [initialVolterraWeight,ite_eq_left ht]
  calc
    _ ≤ Real.exp (-Real.log (T/t)) := Real.exp_le_exp.mpr (neg_le_neg hB)
    _ = _ := by rw [Real.exp_neg,Real.exp_log (div_pos hT ht),inv_div]

/-- The antitone rate produces a monotone weight up to any time at which
the damping rate is nonnegative. -/
theorem initialVolterraWeight_monotoneOn (L : ℝ → ℝ) {t T : ℝ}
    (ht : t ∈ Ioc 0 T) (hLt : 0 ≤ L t) (hL : AntitoneOn L (Ioc 0 T))
    (hI : ∀ x ∈ Ioc 0 T, ∀ y ∈ Ioc 0 T, IntervalIntegrable L volume x y) :
    MonotoneOn (initialVolterraWeight L T) (Icc 0 t) := by
  intro x hx y hy hxy
  rcases hy.1.eq_or_lt with he | hy₀
  · have hy' : y = 0 := he.symm
    have hx' : x = 0 := le_antisymm (hxy.trans hy'.le) hx.1
    rw [hx',hy']
  · have hyI : y ∈ Ioc 0 T := ⟨hy₀,hy.2.trans ht.2⟩
    have hw : 0 < initialVolterraWeight L T y := by
      rw [initialVolterraWeight,ite_eq_left hy₀]
      exact Real.exp_pos _
    apply (div_le_one hw).mp
    refine (initialVolterraWeight_ratio_le L hx.1 hxy hyI hL hI).trans ?_
    have hLy := hLt.trans (hL hyI ht hy.2)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLy)
      (sub_nonneg.mpr hxy))

/-- The antitone damping rate yields the quantitative uniform memory
bound for all positive real exponents. -/
theorem integral_initialVolterraWeight_ratio_rpow_le
    (L : ℝ → ℝ) {t T p : ℝ} (ht : t ∈ Ioc 0 T) (hp : 0 < p) (hLt : 0 < L t)
    (hL : AntitoneOn L (Ioc 0 T))
    (hI : ∀ x ∈ Ioc 0 T, ∀ y ∈ Ioc 0 T, IntervalIntegrable L volume x y) :
    (∫ s in (0:ℝ)..t, (initialVolterraWeight L T s/
      initialVolterraWeight L T t)^p) ≤ (p*L t)⁻¹ := by
  let c := p*L t
  have hc : 0 < c := mul_pos hp hLt
  have hW₀ (s : ℝ) : 0 ≤ initialVolterraWeight L T s := by
    unfold initialVolterraWeight
    split <;> positivity
  have hMon := initialVolterraWeight_monotoneOn L ht hLt.le hL hI
  have hW : IntervalIntegrable (fun s => (initialVolterraWeight L T s/
      initialVolterraWeight L T t)^p) volume 0 t := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    intro x hx y hy hxy
    exact Real.rpow_le_rpow (div_nonneg (hW₀ x) (hW₀ t))
      (div_le_div_of_nonneg_right (hMon hx hy hxy) (hW₀ t)) hp.le
  have hE : Continuous (fun s : ℝ => Real.exp (-c*(t-s))) := by fun_prop
  have hSlope (s : ℝ) :
      HasDerivAt (fun z : ℝ => Real.exp (-c*(t-z))/c) (Real.exp (-c*(t-s))) s := by
    have hh := ((((hasDerivAt_id s).const_sub t).const_mul (-c)).exp).div_const c
    convert hh using 1
    · rfl
    · change Real.exp (-c*(t-s)) = Real.exp (-c*(t-s))*(-c*(-1))/c
      rw [show -c*(-1) = c by ring,mul_div_cancel_right₀ _ hc.ne']
  calc
    _ ≤ ∫ s in (0:ℝ)..t, Real.exp (-c*(t-s)) := by
      apply intervalIntegral.integral_mono_on ht.1.le hW (hE.intervalIntegrable _ _)
      intro s hs
      have hh := Real.rpow_le_rpow (div_nonneg (hW₀ s) (hW₀ t))
        (initialVolterraWeight_ratio_le L hs.1 hs.2 ht hL hI) hp.le
      rw [← Real.exp_mul] at hh
      convert hh using 2
      dsimp only [c]
      ring
    _ = (1-Real.exp (-c*t))/c := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hSlope s)
        (hE.intervalIntegrable _ _),sub_self,mul_zero,Real.exp_zero,sub_zero,← sub_div]
    _ ≤ _ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) hc.le

/-- The log-slope requirement in the initial put pivot ensures that
a power of the damping ratio is bounded by the ratio of the reference
density floors. -/
theorem initialVolterraWeight_ratio_rpow_le_densityFloor
    (L m dm : ℝ → ℝ) {s t T α : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
    (hm : ∀ u ∈ Icc s t, 0 < m u)
    (hmDer : ∀ u ∈ Icc s t, HasDerivAt (fun v => Real.log (m v)) (dm u) u)
    (hBound : ∀ u ∈ Icc s t, dm u ≤ α*L u)
    (hI : IntervalIntegrable L volume s t) (htT : IntervalIntegrable L volume t T)
    (hDm : IntervalIntegrable dm volume s t) :
    (initialVolterraWeight L T s/initialVolterraWeight L T t)^α ≤ m s/m t := by
  have hh := intervalIntegral.integral_mono_on hst hDm (hI.const_mul α) hBound
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hmDer u (by rwa [← uIcc_of_le hst])) hDm,intervalIntegral.integral_const_mul] at hh
  have hms := hm s ⟨le_rfl,hst⟩
  have hmt := hm t ⟨hst,le_rfl⟩
  rw [initialVolterraWeight_ratio L hs ht hI htT,← Real.exp_mul,
    ← Real.exp_log (div_pos hms hmt),Real.exp_le_exp,Real.log_div hms.ne' hmt.ne']
  nlinarith only [hh]

/-- Integrating one power of the memory ratio against the damping rate
has the exact antiderivative needed for the pivot column estimate. -/
theorem integral_initialVolterraWeight_column (L : ℝ → ℝ) {s T α : ℝ}
    (hs : 0 < s) (hsT : s ≤ T) (hα : 0 < α) (hL : ContinuousOn L (Ioi 0)) :
    (∫ t in s..T, (initialVolterraWeight L T s/initialVolterraWeight L T t)^α*L t) =
      (1-Real.exp (-α*(∫ u in s..T, L u)))/α := by
  let f := fun t : ℝ => Real.exp (-α*(∫ u in s..t, L u))
  have hLI (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : IntervalIntegrable L volume x y :=
    (hL.mono (fun _ hz => hx.trans_le hz.1)).intervalIntegrable_of_Icc hxy
  have hC : ContinuousOn f (Icc s T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval' (hLI s T hs hsT) left_mem_uIcc
    rw [uIcc_of_le hsT] at hh
    exact Real.continuous_exp.comp_continuousOn (hh.const_mul (-α))
  have hD (t : ℝ) (ht : t ∈ Icc s T) : HasDerivAt f (-α*(f t*L t)) t := by
    have ht₀ := hs.trans_le ht.1
    have hc := (hL t ht₀).continuousAt (Ioi_mem_nhds ht₀)
    have hP := intervalIntegral.integral_hasDerivAt_right (hLI s t hs ht.1)
      (hL.stronglyMeasurableAtFilter isOpen_Ioi t ht₀) hc
    convert (hP.const_mul (-α)).exp using 1
    dsimp only [f]
    ring
  have hI : IntervalIntegrable (fun t => -α*(f t*L t)) volume s T :=
    ((hC.mul (hL.mono fun _ hz => hs.trans_le hz.1)).const_mul (-α)).intervalIntegrable_of_Icc hsT
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hD t (by rwa [← uIcc_of_le hsT])) hI
  rw [intervalIntegral.integral_const_mul] at hEq
  have hFun :
      (∫ t in s..T, (initialVolterraWeight L T s/initialVolterraWeight L T t)^α*L t) =
        ∫ t in s..T, f t*L t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hsT]
    intro t ht
    change (initialVolterraWeight L T s/initialVolterraWeight L T t)^α*L t = f t*L t
    rw [initialVolterraWeight_ratio L hs (hs.trans_le ht.1) (hLI s t hs ht.1)
      (hLI t T (hs.trans_le ht.1) ht.2),← Real.exp_mul]
    dsimp only [f]
    congr 2
    ring
  rw [hFun,eq_div_iff hα.ne']
  dsimp only [f] at hEq
  rw [intervalIntegral.integral_same,mul_zero,Real.exp_zero] at hEq
  linarith only [hEq]

/-- Initial-time damping exists for any local upper envelope of the
memory and density constants. The reciprocal-time bound is included
to force the weight to vanish at the origin. -/
noncomputable def initialVolterraDamping (C : ℝ → ℝ) (T t : ℝ) : ℝ :=
  max t⁻¹ (sSup (C '' Icc t T))

theorem initialVolterraDamping_antitoneOn (C : ℝ → ℝ) (T : ℝ)
    (hC : ∀ t ∈ Ioc 0 T, BddAbove (C '' Icc t T)) :
    AntitoneOn (initialVolterraDamping C T) (Ioc 0 T) := by
  intro s hs t ht hst
  unfold initialVolterraDamping
  refine max_le_max (inv_anti₀ hs.1 hst) ?_
  have hne : (C '' Icc t T).Nonempty := ⟨C t,⟨t,⟨le_rfl,ht.2⟩,rfl⟩⟩
  exact csSup_le_csSup (hC s hs) hne (Set.image_mono (Icc_subset_Icc_left hst))

theorem initialVolterraDamping_majorizes (C : ℝ → ℝ) {T t : ℝ} (ht : t ∈ Ioc 0 T)
    (hC : BddAbove (C '' Icc t T)) :
    t⁻¹ ≤ initialVolterraDamping C T t ∧ C t ≤ initialVolterraDamping C T t := by
  exact ⟨le_max_left _ _,(le_csSup hC ⟨t,⟨le_rfl,ht.2⟩,rfl⟩).trans (le_max_right _ _)⟩

theorem initialVolterraDamping_intervalIntegrable (C : ℝ → ℝ) {T x y : ℝ}
    (hC : ∀ t ∈ Ioc 0 T, BddAbove (C '' Icc t T))
    (hx : x ∈ Ioc 0 T) (hy : y ∈ Ioc 0 T) :
    IntervalIntegrable (initialVolterraDamping C T) volume x y :=
  ((initialVolterraDamping_antitoneOn C T hC).mono fun _ hz =>
    ⟨(lt_min hx.1 hy.1).trans_le hz.1,hz.2.trans (max_le hx.2 hy.2)⟩).intervalIntegrable

/-- A rate chosen to majorize the normalized time-memory coefficient
gives the small (L^p) row budget used in the normalized market map. -/
theorem initialVolterraWeight_memory_row_le
    (L : ℝ → ℝ) {t T p C e : ℝ} (ht : t ∈ Ioc 0 T) (hp : 0 < p) (hLt : 0 < L t)
    (hL : AntitoneOn L (Ioc 0 T))
    (hI : ∀ x ∈ Ioc 0 T, ∀ y ∈ Ioc 0 T, IntervalIntegrable L volume x y)
    (hC : 0 ≤ C) (hBudget : C^p ≤ e^p*(p*L t)) :
    C^p*(∫ s in (0:ℝ)..t, (initialVolterraWeight L T s/
      initialVolterraWeight L T t)^p) ≤ e^p := by
  have hh := integral_initialVolterraWeight_ratio_rpow_le L ht hp hLt hL hI
  calc
    _ ≤ C^p*(p*L t)⁻¹ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hC _)
    _ ≤ (e^p*(p*L t))*(p*L t)⁻¹ :=
      mul_le_mul_of_nonneg_right hBudget (by positivity)
    _ = _ := mul_inv_cancel_right₀ (mul_pos hp hLt).ne' _

/-- A pointwise domination by the density floor and the column
antiderivative transfer the same small budget to the pivot measure. -/
theorem initialVolterraWeight_memory_column_le
    (L m G : ℝ → ℝ) {s T α εp : ℝ} (hs : 0 < s) (hsT : s ≤ T)
    (hα : 0 < α) (hε : 0 ≤ εp) (hL : ContinuousOn L (Ioi 0))
    (hL₀ : ∀ t ∈ Icc s T, 0 ≤ L t) (hm : ∀ t ∈ Icc s T, 0 < m t)
    (hFloor : ∀ t ∈ Icc s T, (initialVolterraWeight L T s/
      initialVolterraWeight L T t)^α ≤ m s/m t)
    (hG : ∀ t ∈ Icc s T, G t ≤ m t*α*εp*L t)
    (hInt : IntervalIntegrable (fun t => (initialVolterraWeight L T s/
      initialVolterraWeight L T t)^(2*α)*G t) volume s T) :
    (∫ t in s..T, (initialVolterraWeight L T s/
      initialVolterraWeight L T t)^(2*α)*G t) ≤ m s*εp := by
  let U := fun t => initialVolterraWeight L T s/initialVolterraWeight L T t
  have hU₀ (t : ℝ) (ht : t ∈ Icc s T) : 0 < U t := by
    have ht₀ := hs.trans_le ht.1
    dsimp only [U]
    rw [initialVolterraWeight,initialVolterraWeight,ite_eq_left hs,ite_eq_left ht₀]
    positivity
  have hLI (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable L volume a b :=
    (hL.mono (fun _ hz => ha.trans_le hz.1)).intervalIntegrable_of_Icc hab
  have hUC : ContinuousOn (fun t => U t^α) (Icc s T) := by
    have hPrim := intervalIntegral.continuousOn_primitive_interval' (hLI s T hs hsT) left_mem_uIcc
    rw [uIcc_of_le hsT] at hPrim
    refine (Real.continuous_exp.comp_continuousOn (hPrim.const_mul (-α))).congr ?_
    intro t ht
    dsimp only [U]
    have ht₀ := hs.trans_le ht.1
    rw [initialVolterraWeight_ratio L hs ht₀ (hLI s t hs ht.1) (hLI t T ht₀ ht.2),
      ← Real.exp_mul]
    congr 1
    ring
  have hCol := integral_initialVolterraWeight_column L hs hsT hα hL
  have hConst : 0 ≤ m s*α*εp := mul_nonneg (mul_nonneg (hm s ⟨le_rfl,hsT⟩).le hα.le) hε
  calc
    _ ≤ ∫ t in s..T, (m s*α*εp)*(U t^α*L t) := by
      apply intervalIntegral.integral_mono_on hsT hInt
        (((hUC.mul (hL.mono fun _ hz => hs.trans_le hz.1)).const_mul _).intervalIntegrable_of_Icc hsT)
      intro t ht
      change U t^(2*α)*G t ≤ (m s*α*εp)*(U t^α*L t)
      have hr : 0 ≤ U t^α := Real.rpow_nonneg (hU₀ t ht).le _
      have hF := mul_le_mul_of_nonneg_right (hFloor t ht) (hm t ht).le
      change U t^α*m t ≤ m s/m t*m t at hF
      rw [div_mul_cancel₀ _ (hm t ht).ne'] at hF
      rw [two_mul,Real.rpow_add (hU₀ t ht)]
      have hB := mul_le_mul_of_nonneg_left (hG t ht) (mul_nonneg hr hr)
      have hM := mul_le_mul_of_nonneg_right hF
        (mul_nonneg (mul_nonneg hα.le hε) (mul_nonneg hr (hL₀ t ht)))
      nlinarith only [hB,hM]
    _ = (m s*α*εp)*((1-Real.exp (-α*(∫ u in s..T, L u)))/α) := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun z => (m s*α*εp)*z) hCol
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_nonneg (-α*(∫ u in s..T, L u)))) hα.le) hConst
      refine hh.trans_eq ?_
      field_simp [hα.ne']

/-- The locally bounded envelope produces a positive continuous weight
on the entire punctured time interval, with the required zero trace. -/
theorem exists_initialVolterraWeight_of_locally_bounded (C : ℝ → ℝ) {T : ℝ}
    (hT : 0 < T) (hC : ∀ t ∈ Ioc 0 T, BddAbove (C '' Icc t T)) :
    ∃ L w : ℝ → ℝ, AntitoneOn L (Ioc 0 T) ∧ ContinuousOn w (Ioc 0 T) ∧
      MonotoneOn w (Icc 0 T) ∧ Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ t ∈ Ioc 0 T, t⁻¹ ≤ L t ∧ C t ≤ L t ∧ 0 < w t ∧ w t ≤ 1) ∧
      ∀ t, w t = initialVolterraWeight L T t := by
  let L := initialVolterraDamping C T
  let w := initialVolterraWeight L T
  have hL := initialVolterraDamping_antitoneOn C T hC
  have hTI : T ∈ Ioc 0 T := ⟨hT,le_rfl⟩
  have hM (t : ℝ) (ht : t ∈ Ioc 0 T) : t⁻¹ ≤ L t ∧ C t ≤ L t :=
    initialVolterraDamping_majorizes C ht (hC t ht)
  have hL₀ (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 ≤ L t :=
    (inv_nonneg.mpr ht.1.le).trans (hM t ht).1
  have hI (x : ℝ) (hx : x ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioc 0 T) :
      IntervalIntegrable L volume x y := initialVolterraDamping_intervalIntegrable C hC hx hy
  have hMono := initialVolterraWeight_monotoneOn L hTI (hL₀ T hTI) hL hI
  have hCont : ContinuousOn w (Ioc 0 T) := by
    intro t ht
    let a := t/2
    have ha : a ∈ Ioc 0 T := ⟨div_pos ht.1 (by norm_num),by dsimp only [a]; linarith only [ht.1,ht.2]⟩
    have hat : a < t := by dsimp only [a]; linarith only [ht.1]
    have hF : ContinuousOn (fun x => ∫ u in x..T, L u) (Icc a T) := by
      have hh := intervalIntegral.continuousOn_primitive_interval' (hI T hTI a ha)
        (left_mem_uIcc : T ∈ [[T,a]])
      rw [uIcc_comm,uIcc_of_le ha.2] at hh
      refine hh.neg.congr fun x hx => ?_
      change (∫ u in x..T, L u) = -(∫ u in T..x, L u)
      exact intervalIntegral.integral_symm (f := L) (μ := volume) T x
    have hw : ContinuousOn w (Icc a T) := by
      refine (Real.continuous_exp.comp_continuousOn hF.neg).congr ?_
      intro x hx
      simp only [w,initialVolterraWeight,ite_eq_left (ha.1.trans_le hx.1),Function.comp_apply,Pi.neg_apply]
    have hMem : Icc a T ∈ 𝓝[Ioc (0:ℝ) T] t := by
      apply Filter.mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)) self_mem_nhdsWithin)
      intro x hx
      exact ⟨le_of_lt (show a < x from hx.1),hx.2.2⟩
    exact (continuousWithinAt_inter' hMem).mp
      ((hw t ⟨hat.le,ht.2⟩).mono inter_subset_right)
  have hLimit : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun b hb => Eventually.of_forall (fun t => hb.trans_le ?_),?_⟩
    · unfold w initialVolterraWeight
      split <;> positivity
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT (lt_min hT (mul_pos hb hT))] with t ht
      have htT : t ≤ T := (ht.2.trans_le (min_le_left _ _)).le
      have hWt : w t ≤ t/T := initialVolterraWeight_le_time_ratio L ht.1 htT
        (fun u hu => (hM u ⟨ht.1.trans_le hu.1,hu.2⟩).1)
        (hI t ⟨ht.1,htT⟩ T hTI)
      exact hWt.trans_lt ((div_lt_iff₀ hT).2 (ht.2.trans_le (min_le_right _ _)))
  refine ⟨L,w,hL,hCont,hMono,hLimit,?_,fun _ => rfl⟩
  intro t ht
  exact ⟨(hM t ht).1,(hM t ht).2,
    initialVolterraWeight_pos_le_one L ht (fun u hu => hL₀ u ⟨ht.1.trans_le hu.1,hu.2⟩)⟩

/-- Averaging over the preceding half of the time scale produces a
continuous antitone majorant. This construction keeps the chosen
damping rate usable in the column antiderivative. -/
theorem exists_continuous_initialVolterra_damping (C : ℝ → ℝ) {T : ℝ}
    (hT : 0 < T) (hC : ∀ t ∈ Ioc 0 T, BddAbove (C '' Icc t T)) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Ioi 0) ∧ AntitoneOn L (Ioi 0) ∧
      ∀ t ∈ Ioc 0 T, t⁻¹ ≤ L t ∧ C t ≤ L t := by
  let D := fun t => initialVolterraDamping C T (min t T)
  let L := fun t => 2*(∫ u in (1/2:ℝ)..1, D (t*u))
  have hD₀ := initialVolterraDamping_antitoneOn C T hC
  have hD : AntitoneOn D (Ioi 0) := by
    intro x hx y hy hxy
    exact hD₀ ⟨lt_min hx hT,min_le_right _ _⟩ ⟨lt_min hy hT,min_le_right _ _⟩
      (min_le_min_right _ hxy)
  have hDInt (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable D volume a b := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hD.mono (fun _ hz => ha.trans_le hz.1)
  have hab : (1/2:ℝ) ≤ 1 := by norm_num
  have hLI (t : ℝ) (ht : 0 < t) :
      IntervalIntegrable (fun u => D (t*u)) volume (1/2) 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    have hPos (z : ℝ) (hz : z ∈ Icc (1/2:ℝ) 1) : 0 < t*z :=
      mul_pos ht ((by norm_num : (0:ℝ) < 1/2).trans_le hz.1)
    exact hD (hPos x hx) (hPos y hy) (mul_le_mul_of_nonneg_left hxy ht.le)
  have hMono : AntitoneOn L (Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [L]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply intervalIntegral.integral_mono_on hab (hLI y hy) (hLI x hx)
    intro u hu
    have hu₀ := (by norm_num : (0:ℝ) < 1/2).trans_le hu.1
    exact hD (mul_pos hx hu₀) (mul_pos hy hu₀) (mul_le_mul_of_nonneg_right hxy hu₀.le)
  have hMaj (t : ℝ) (ht : 0 < t) : D t ≤ L t := by
    have hh := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := D t))
      (hLI t ht) (fun u hu => hD (mul_pos ht ((by norm_num : (0:ℝ) < 1/2).trans_le hu.1))
        ht (mul_le_of_le_one_right ht.le hu.2))
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    dsimp only [L]
    linarith only [hh]
  refine ⟨L,?_,hMono,?_⟩
  · intro t ht
    let a := t/4
    let b := 2*t
    have ha : 0 < a := div_pos ht (by norm_num)
    have hWin : a ≤ b := by dsimp only [a,b]; linarith only [show 0 < t from ht]
    let F := fun x => ∫ u in a..x, D u
    have hF : ContinuousOn F (Icc a b) := by
      have hh := intervalIntegral.continuousOn_primitive_interval' (hDInt a b ha hWin)
        (left_mem_uIcc : a ∈ [[a,b]])
      simpa only [F,uIcc_of_le hWin] using hh
    have hF₁ : ContinuousOn F (Ioo (t/2) b) :=
      hF.mono fun x hx => ⟨by dsimp only [a]; linarith only [hx.1,show 0 < t from ht],hx.2.le⟩
    have hF₂ : ContinuousOn (fun x => F (x/2)) (Ioo (t/2) b) := by
      apply hF.comp (by fun_prop)
      intro x hx
      refine ⟨?_,?_⟩
      · dsimp only [a]
        linarith only [hx.1]
      · dsimp only [b] at hx ⊢
        linarith only [hx.2,show 0 < t from ht]
    have hC₀ : ContinuousOn (fun x : ℝ => x⁻¹) (Ioo (t/2) b) :=
      continuousOn_inv₀.mono fun x hx => ((div_pos ht (by norm_num : (0:ℝ) < 2)).trans hx.1).ne'
    have hCont : ContinuousOn L (Ioo (t/2) b) := by
      refine ((hC₀.mul (hF₁.sub hF₂)).const_mul 2).congr ?_
      intro x hx
      have hx₀ : 0 < x := (div_pos ht (by norm_num : (0:ℝ) < 2)).trans hx.1
      have hax : a ≤ x/2 := by dsimp only [a]; linarith only [hx.1]
      have hxx : x/2 ≤ x := by linarith only [hx₀]
      change 2*(∫ u in (1/2:ℝ)..1, D (x*u)) = 2*(x⁻¹*(F x-F (x/2)))
      rw [intervalIntegral.integral_comp_mul_left D hx₀.ne',mul_one,mul_one_div,smul_eq_mul]
      dsimp only [F]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hDInt a (x/2) ha hax) (hDInt (x/2) x (by positivity) hxx),add_sub_cancel_left]
    have hIoo : Ioo (t/2) b ∈ 𝓝 t := Ioo_mem_nhds
      (by linarith only [show 0 < t from ht]) (by dsimp only [b]; linarith only [show 0 < t from ht])
    exact (hCont.continuousAt hIoo).continuousWithinAt
  · intro t ht
    have hBound := initialVolterraDamping_majorizes C ht (hC t ht)
    have hh : initialVolterraDamping C T t ≤ L t := by
      simpa only [D,min_eq_left ht.2] using hMaj t ht.1
    exact ⟨hBound.1.trans hh,hBound.2.trans hh⟩

end DufetelleMath.Analysis
