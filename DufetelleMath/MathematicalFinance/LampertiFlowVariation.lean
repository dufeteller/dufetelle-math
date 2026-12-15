import DufetelleMath.MathematicalFinance.LampertiIntegralFlow
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Quantitative spatial separation for an additive scalar flow. -/

open MeasureTheory Set Filter
open scoped Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- An additive input cancels between two paths driven by the same
input and drift. Their difference is the initial separation times
the exponential of an averaged spatial derivative. -/
theorem lampertiFlow_offset_exponential {b bx : ℝ → ℝ → ℝ} {X Z : ℝ → ℝ}
    (hB : Continuous (Function.uncurry b)) (hBx : Continuous (Function.uncurry bx))
    (hD : ∀ r x, HasDerivAt (b r) (bx r x) x) (hX : Continuous X) (hZ : Continuous Z)
    {T : ℝ} (hT : 0 ≤ T)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) T, X t - Z t = X 0 - Z 0 +
      ∫ r in (0 : ℝ)..t, (b r (X r) - b r (Z r))) :
    ∃ A : ℝ → ℝ, Continuous A ∧
      (∀ r, A r = ∫ θ in (0 : ℝ)..1, bx r (Z r + θ * (X r - Z r))) ∧
      ∀ t ∈ Icc (0 : ℝ) T, X t - Z t = (X 0 - Z 0) * Real.exp (∫ r in (0 : ℝ)..t, A r) := by
  obtain ⟨A, hA, hForm, hFactor⟩ := exists_lampertiPath_dividedDifference hBx hD hX hZ
  let D := fun t => X t - Z t
  let P := fun t => ∫ r in (0 : ℝ)..t, A r
  have hDP (t : ℝ) : HasDerivAt P (A t) t :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  let B := fun r => b r (X r) - b r (Z r)
  have hB₁ : Continuous B := (hB.comp (continuous_id.prodMk hX)).sub
    (hB.comp (continuous_id.prodMk hZ))
  let G := fun t => Real.exp (-P t) * D t
  have hDG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt G 0 (Icc (0 : ℝ) T) t := by
    have hDB : HasDerivAt (fun s => D 0 + ∫ r in (0 : ℝ)..s, B r) (B t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hB₁.intervalIntegrable _ _)
        hB₁.aestronglyMeasurable.stronglyMeasurableAtFilter hB₁.continuousAt).const_add _
    have hDW : HasDerivWithinAt D (B t) (Icc (0 : ℝ) T) t :=
      hDB.hasDerivWithinAt.congr (fun s hs => hDiff s hs) (hDiff t ht)
    have h := ((hDP t).neg.exp.hasDerivWithinAt).mul hDW
    rw [show B t = A t * D t from hFactor t] at h
    convert h using 1
    ring
  refine ⟨A, hA, hForm, fun t ht => ?_⟩
  have hConst := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := fun _ => 0) hDG (C := 0) (fun _ _ => by simp) ⟨le_rfl,hT⟩ ht
  have hEq : G t = D 0 := by
    have hG0 : G 0 = D 0 := by simp [G,P]
    have he := le_antisymm (by simpa only [hG0,zero_mul] using hConst) (norm_nonneg (G t-D 0))
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  change Real.exp (-P t) * D t = D 0 at hEq
  change D t = D 0 * Real.exp (P t)
  rw [Real.exp_neg, inv_mul_eq_div, div_eq_iff (Real.exp_ne_zero _)] at hEq
  exact hEq

/-- If the derivative of the drift is bounded by a time-dependent
budget, the spatial separation has the two exponential bounds.
In particular the flow preserves strict order in the starting point. -/
theorem lampertiFlow_offset_bounds {b bx : ℝ → ℝ → ℝ} {X Z k : ℝ → ℝ}
    (hB : Continuous (Function.uncurry b)) (hBx : Continuous (Function.uncurry bx))
    (hD : ∀ r x, HasDerivAt (b r) (bx r x) x) (hX : Continuous X) (hZ : Continuous Z)
    {T : ℝ} (hT : 0 ≤ T) (hk : Continuous k)
    (hBound : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, |bx r x| ≤ k r)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) T, X t - Z t = X 0 - Z 0 +
      ∫ r in (0 : ℝ)..t, (b r (X r) - b r (Z r)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |X 0 - Z 0| * Real.exp (-(∫ r in (0 : ℝ)..t, k r)) ≤ |X t - Z t| ∧
      |X t - Z t| ≤ |X 0 - Z 0| * Real.exp (∫ r in (0 : ℝ)..t, k r) ∧
      (X t < Z t ↔ X 0 < Z 0) := by
  obtain ⟨A, hA, hForm, hEq⟩ := lampertiFlow_offset_exponential hB hBx hD hX hZ hT hDiff
  have hAB (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : |A r| ≤ k r := by
    rw [hForm r]
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun θ => bx r (Z r + θ * (X r - Z r)))
      (C := k r) (fun θ _ => by simpa only [Real.norm_eq_abs] using hBound r hr _)
    simpa using hInt
  have hP : |∫ r in (0 : ℝ)..t, A r| ≤ ∫ r in (0 : ℝ)..t, k r := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    exact intervalIntegral.integral_mono_on ht.1 (hA.abs.intervalIntegrable _ _)
      (hk.intervalIntegrable _ _) (fun r hr => hAB r ⟨hr.1, hr.2.trans ht.2⟩)
  have hRange := abs_le.mp hP
  have hSep := hEq t ht
  have hOrder : X t < Z t ↔ X 0 < Z 0 := by
    calc
      _ ↔ X t - Z t < 0 := sub_neg.symm
      _ ↔ X 0 - Z 0 < 0 := by
        rw [hSep]
        simpa only [zero_mul] using
          (mul_lt_mul_iff_left₀ (b := X 0 - Z 0) (c := 0)
            (Real.exp_pos (∫ r in (0 : ℝ)..t, A r)))
      _ ↔ _ := sub_neg
  rw [hSep, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRange.1) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRange.2) (abs_nonneg _), hOrder⟩

/-- For every prescribed additive path and smooth Lipschitz drift,
the map sending the starting point to the state at a fixed time is
an order isomorphism. The forward and inverse Lipschitz constants
are the exponential of the same time-integrated derivative budget. -/
theorem exists_lampertiFlow_orderIso {b bx : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {T L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L)
    (noise : C(Icc (0 : ℝ) T, ℝ)) (hNoise : noise ⟨0, le_rfl, hT⟩ = 0)
    (hB : Continuous (Function.uncurry b)) (hBx : Continuous (Function.uncurry bx))
    (hD : ∀ r x, HasDerivAt (b r) (bx r x) x) (hk : Continuous k)
    (hBound : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, |bx r x| ≤ k r)
    (hUpper : ∀ r ∈ Icc (0 : ℝ) T, k r ≤ L) :
    ∃ flow : ℝ → C(Icc (0 : ℝ) T, ℝ),
      (∀ x t, flow x t = x + noise t +
        ∫ r in (0 : ℝ)..(t : ℝ), b r (flow x (projIcc 0 T hT r))) ∧
      Continuous (fun p : ℝ × Icc (0 : ℝ) T => flow p.1 p.2) ∧
      ∀ t : Icc (0 : ℝ) T, ∃ F : ℝ ≃o ℝ,
        (∀ x, F x = flow x t) ∧
        (∀ x y, |F x - F y| ≤ Real.exp (∫ r in (0 : ℝ)..(t : ℝ), k r) * |x-y|) ∧
        ∀ x y, |F.symm x - F.symm y| ≤ Real.exp (∫ r in (0 : ℝ)..(t : ℝ), k r) * |x-y| := by
  have hLip (r : ℝ) (hr : r ∈ Icc 0 T) (x y : ℝ) :
      |b r x - b r y| ≤ L * |x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hD r z).differentiableAt)
        (fun z _ => by rw [(hD r z).deriv, Real.norm_eq_abs]; exact (hBound r hr z).trans (hUpper r hr))
        (mem_univ y) (mem_univ x)
  have hExists (x : ℝ) := existsUnique_continuous_lampertiIntegralFlow hT hL
    (ContinuousMap.const _ x + noise) b hB hLip
  choose flow hFlow using fun x => (hExists x).exists
  let P := fun x r => flow x (projIcc 0 T hT r)
  have hP0 (x : ℝ) : P x 0 = x := by
    have hProj : projIcc 0 T hT 0 = ⟨0, le_rfl, hT⟩ := by simp
    change flow x (projIcc 0 T hT 0) = x
    rw [hProj, hFlow x]
    simp [hNoise]
  have hPCont (x : ℝ) : Continuous (P x) := (flow x).continuous.comp continuous_projIcc
  have hPEq (x y r : ℝ) (hr : r ∈ Icc 0 T) :
      P x r - P y r = P x 0 - P y 0 +
        ∫ s in (0 : ℝ)..r, (b s (P x s) - b s (P y s)) := by
    have hr0 : projIcc 0 T hT r = ⟨r,hr⟩ := projIcc_of_mem hT hr
    have hi (z : ℝ) : IntervalIntegrable (fun s => b s (P z s)) volume 0 r :=
      (hB.comp (continuous_id.prodMk (hPCont z))).intervalIntegrable _ _
    rw [hP0, hP0, intervalIntegral.integral_sub (hi x) (hi y)]
    change flow x (projIcc 0 T hT r) - flow y (projIcc 0 T hT r) = _
    rw [hr0,hFlow x,hFlow y]
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring
  have hCompare (t : Icc (0 : ℝ) T) (x y : ℝ) :
      |x-y| * Real.exp (-(∫ r in (0 : ℝ)..(t : ℝ), k r)) ≤ |flow x t-flow y t| ∧
      |flow x t-flow y t| ≤ |x-y| * Real.exp (∫ r in (0 : ℝ)..(t : ℝ), k r) ∧
      (flow x t < flow y t ↔ x < y) := by
    simpa only [P,projIcc_val,hP0] using
      lampertiFlow_offset_bounds hB hBx hD (hPCont x) (hPCont y) hT hk hBound (hPEq x y) t.2
  have hJoint : Continuous (fun p : ℝ × Icc (0 : ℝ) T => flow p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    let K := Real.exp (L*T)
    have hUniform (t : Icc (0 : ℝ) T) (x y : ℝ) : |flow x t-flow y t| ≤ |x-y| * K := by
      have hTime : (∫ r in (0 : ℝ)..(t : ℝ), k r) ≤ L*T := by
        calc
          _ ≤ ∫ r in (0 : ℝ)..(t : ℝ), L :=
            intervalIntegral.integral_mono_on t.2.1 (hk.intervalIntegrable _ _)
              intervalIntegrable_const (fun r hr => hUpper r ⟨hr.1,hr.2.trans t.2.2⟩)
          _ = L * (t : ℝ) := by simp [mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left t.2.2 hL
      exact (hCompare t x y).2.1.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTime) (abs_nonneg _))
    let control := fun q : ℝ × Icc (0 : ℝ) T =>
      |q.1-p.1| * K + |flow p.1 q.2-flow p.1 p.2|
    have hControl : Continuous control :=
      (((continuous_fst.sub continuous_const).abs).mul continuous_const).add
        ((((flow p.1).continuous.comp continuous_snd).sub continuous_const).abs)
    have hZero : control p = 0 := by simp [control]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hNear : ∀ᶠ q in 𝓝 p, control q < ε :=
      (hControl.continuousAt.eventually_lt continuousAt_const) (by rw [hZero]; exact hε)
    filter_upwards [hNear] with q hq
    rw [Real.dist_eq]
    exact ((abs_sub_le (flow q.1 q.2) (flow p.1 q.2) (flow p.1 p.2)).trans
      (add_le_add_left (hUniform q.2 q.1 p.1) _)).trans_lt hq
  refine ⟨flow, hFlow, hJoint, fun t => ?_⟩
  let f := fun x => flow x t
  let K := ∫ r in (0 : ℝ)..(t : ℝ), k r
  have hMono : StrictMono f := fun x y hxy => (hCompare t x y).2.2.mpr hxy
  have hPositive := Real.exp_pos K
  have hInv (x y : ℝ) : |x-y| ≤ Real.exp K * |f x-f y| := by
    have h := mul_le_mul_of_nonneg_left (hCompare t x y).1 hPositive.le
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
    exact h
  have hCont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    refine Metric.continuousAt_iff.mpr (fun ε hε => ⟨ε / Real.exp K, by positivity, ?_⟩)
    intro y hy
    rw [Real.dist_eq] at hy ⊢
    have he := (lt_div_iff₀ hPositive).mp hy
    exact (hCompare t y x).2.1.trans_lt he
  have hSurj : Function.Surjective f := by
    intro z
    let x := Real.exp K * (|z-f 0|+1)
    have hx : 0 < x := mul_pos hPositive (by positivity)
    have hLo := hMono (show -x < 0 by linarith only [hx])
    have hHi := hMono hx
    have hLeft := hInv (-x) 0
    have hRight := hInv x 0
    rw [sub_zero, abs_neg, abs_of_pos hx, abs_of_neg (sub_neg.mpr hLo)] at hLeft
    rw [sub_zero, abs_of_pos hx, abs_of_pos (sub_pos.mpr hHi)] at hRight
    have h₁ : |z-f 0|+1 ≤ -(f (-x) - f 0) := le_of_mul_le_mul_left hLeft hPositive
    have h₂ : |z-f 0|+1 ≤ f x - f 0 := le_of_mul_le_mul_left hRight hPositive
    have hz : z ∈ Icc (f (-x)) (f x) :=
      ⟨by linarith only [h₁, neg_abs_le (z-f 0)], by linarith only [h₂, le_abs_self (z-f 0)]⟩
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc (show -x ≤ x by linarith only [hx]) hCont.continuousOn hz
    exact ⟨y,hy⟩
  let F := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hMono) hSurj
  have hF (x : ℝ) : F x = f x := rfl
  refine ⟨F, hF, fun x y => ?_, fun x y => ?_⟩
  · change |f x-f y| ≤ Real.exp K * |x-y|
    rw [mul_comm]
    exact (hCompare t x y).2.1
  · simpa only [← hF, OrderIso.apply_symm_apply] using hInv (F.symm x) (F.symm y)

/-- The first variation in the starting point is the positive
exponential of the integrated derivative along the reference path. -/
theorem hasDerivAt_lampertiFlow_initial {b bx X : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hB : Continuous (Function.uncurry b)) (hBx : Continuous (Function.uncurry bx))
    (hD : ∀ r x, HasDerivAt (b r) (bx r x) x) (hX : Continuous (Function.uncurry X))
    (hStart : ∀ x, X x 0 = x)
    (hDiff : ∀ x y t, t ∈ Icc (0 : ℝ) T → X x t - X y t = x - y +
      ∫ r in (0 : ℝ)..t, (b r (X x r) - b r (X y r)))
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun y => X y t) (Real.exp (∫ r in (0 : ℝ)..t, bx r (X x r))) x := by
  let f := fun (p : ℝ × ℝ) θ => bx p.2 (X x p.2 + θ * (X p.1 p.2 - X x p.2))
  let A := fun y r => ∫ θ in (0 : ℝ)..1, f (y,r) θ
  have hFixed : Continuous (X x) := hX.comp (continuous_const.prodMk continuous_id)
  have hF : Continuous (Function.uncurry f) :=
    hBx.comp ((continuous_snd.comp continuous_fst).prodMk
      ((hFixed.comp (continuous_snd.comp continuous_fst)).add
        (continuous_snd.mul ((hX.sub (hFixed.comp continuous_snd)).comp continuous_fst))))
  have hA : Continuous (Function.uncurry A) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have hExp (y : ℝ) : X y t-X x t = (y-x) * Real.exp (∫ r in (0 : ℝ)..t, A y r) := by
    have hVar : Continuous (X y) := hX.comp (continuous_const.prodMk continuous_id)
    obtain ⟨B,_,hForm,hEq⟩ := lampertiFlow_offset_exponential hB hBx hD hVar hFixed hT
      (fun r hr => by simpa only [hStart] using hDiff y x r hr)
    simpa only [hStart, hForm, A, f] using hEq t ht
  have hARef (r : ℝ) : A x r = bx r (X x r) := by simp [A, f]
  have hCont : Continuous (fun y => Real.exp (∫ r in (0 : ℝ)..t, A y r)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA 0 t).rexp
  have hLim : Tendsto (fun y => Real.exp (∫ r in (0 : ℝ)..t, A y r))
      (𝓝[≠] x) (𝓝 (Real.exp (∫ r in (0 : ℝ)..t, bx r (X x r)))) := by
    have h := (hCont.continuousAt (x := x)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({x} : Set ℝ)ᶜ))
    simpa only [hARef] using h
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field, hExp, mul_comm (y-x), mul_div_cancel_right₀]
  exact sub_ne_zero.mpr hy

/-- Inverting a spatial flow with the first variation formula gives
the inverse Jacobian at its terminal coordinate. -/
theorem hasDerivAt_lampertiFlow_inverse {F : ℝ ≃o ℝ} {a : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (Real.exp (a x)) x) (z : ℝ) :
    HasDerivAt F.symm (Real.exp (-(a (F.symm z)))) z := by
  rw [Real.exp_neg]
  exact (hF (F.symm z)).of_local_left_inverse F.symm.continuous.continuousAt
    (Real.exp_ne_zero _) (Eventually.of_forall F.apply_symm_apply)

end DufetelleMath.MathematicalFinance
