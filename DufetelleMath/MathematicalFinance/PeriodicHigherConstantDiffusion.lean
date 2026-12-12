import DufetelleMath.MathematicalFinance.TangentFourierSobolev
import DufetelleMath.MathematicalFinance.PeriodicSobolevFourierTests
import Foundations.Analysis.DampedFourierDiffusion
import Foundations.Analysis.TimeEnergyShift

/-! Higher-order constant periodic diffusion with drift. -/

open MeasureTheory Set intervalIntegral LSV LSV.CommonMarginal
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private def mkIndex {s : ℕ} (a b : ℕ) (h : a + b ≤ s) : PeriodicDerivativeIndex s :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), h⟩

private theorem splitIndex {s : ℕ} (α : PeriodicDerivativeIndex (s + 2)) :
    ∃ (β : PeriodicDerivativeIndex s) (a b : ℕ), a + b ≤ 2 ∧
      α.val.1.val = β.val.1.val + a ∧ α.val.2.val = β.val.2.val + b := by
  let x := α.val.1.val
  let y := α.val.2.val
  let a := min x 2
  let b := min y (2 - a)
  have hxy : x + y ≤ s + 2 := α.prop
  have ha : a ≤ x := min_le_left _ _
  have hb : b ≤ y := min_le_left _ _
  have hab : a + b ≤ 2 := by dsimp [a, b]; omega
  have hleft : x - a + (y - b) ≤ s := by dsimp [a, b]; omega
  exact ⟨mkIndex (x - a) (y - b) hleft, a, b, hab, by change x = x - a + a; omega,
    by change y = y - b + b; omega⟩

private theorem small_monomial_norm_le (c d : ℂ) {a b : ℕ} (h : a + b ≤ 2) :
    ‖c ^ a * d ^ b‖ ≤ 1 + (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have nc := norm_nonneg c
  have nd := norm_nonneg d
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  all_goals
    simp only [pow_zero, pow_one, one_mul, mul_one, norm_pow, norm_mul, norm_one]
    nlinarith only [sq_nonneg ‖c‖, sq_nonneg ‖d‖, sq_nonneg (‖c‖ - ‖d‖),
      sq_nonneg (‖c‖ - 1), sq_nonneg (‖d‖ - 1)]

private theorem small_monomial_rate_bound (c d : ℂ) {κ : ℝ} (hκ : 0 < κ)
    {a b : ℕ} (h : a + b ≤ 2) :
    ‖c ^ a * d ^ b‖ ^ 2 ≤ (1 + κ⁻¹) ^ 2 * (1 + κ * (‖c‖ ^ 2 + ‖d‖ ^ 2)) ^ 2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) ((small_monomial_norm_le c d h).trans ?_)
  rw [add_mul, one_mul, mul_add κ⁻¹, ← mul_assoc κ⁻¹, inv_mul_cancel₀ hκ.ne', one_mul]
  nlinarith only [inv_nonneg.mpr hκ.le,
    mul_nonneg hκ.le (add_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖d‖))]

private theorem skew_rectangle_multiplier (L : ℝ) (i : ℤ) :
    conj (rectangleDerivativeMultiplier L i) = -rectangleDerivativeMultiplier L i := by
  dsimp only [rectangleDerivativeMultiplier]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- The spatial operator `κ Δ + β ∂x − 1` from `H^(s+2)` to `H^s`. -/
def periodicHigherDampedDiffusionForm (Lx Ly : ℝ) (s : ℕ) (κ β : ℝ) :
    periodicSobolevHn Lx Ly (s + 2) →L[ℝ] periodicSobolevHn Lx Ly s :=
  let Dx := periodicSobolevHnDx Lx Ly s
  let Dy := periodicSobolevHnDy Lx Ly s
  let Dx' := periodicSobolevHnDx Lx Ly (s + 1)
  let Dy' := periodicSobolevHnDy Lx Ly (s + 1)
  let P := periodicSobolevHnRestrict Lx Ly (Nat.le_succ (s + 1))
  κ • (Dx.comp Dx' + Dy.comp Dy') + β • Dx.comp P -
    periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)

/-- Time derivative minus the spatial generator on the higher parabolic graph. -/
def periodicHigherDampedDiffusionOperator (Lx Ly T : ℝ) (s : ℕ) (κ β : ℝ) :
    periodicHigherEnergyGraph Lx Ly T s →L[ℝ] Lp (periodicSobolevHn Lx Ly s) 2 (volume.restrict (Ioc 0 T)) :=
  Analysis.timeEnergyOperator (μ := volume.restrict (Ioc 0 T))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) 0
    (-periodicHigherDampedDiffusionForm Lx Ly s κ β)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Existence in the full higher-order graph for the constant damped
periodic generator, with arbitrary `L²(H^s)` forcing. -/
theorem exists_periodicHigherDampedDiffusionOperator_preimage {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ) (κ β : ℝ) (hκ : 0 < κ)
    (F : Lp (periodicSobolevHn Lx Ly s) 2 (volume.restrict (Ioc 0 T))) :
    ∃ G : periodicHigherEnergyGraph Lx Ly T s, periodicHigherDampedDiffusionOperator Lx Ly T s κ β G = F := by
  classical
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let C := Complex.ofRealCLM.compLpL 2 ν
  let R := Complex.reCLM.compLpL 2 ν
  let E := periodicSobolevHn Lx Ly (s + 2)
  let H := periodicSobolevHn Lx Ly s
  let _ : CompleteSpace H := completeSpace_periodicSobolevHn Lx Ly s
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let b := rectangleFourierBasis hx hy
  let c (i : Fin 2 → ℤ) := rectangleDerivativeMultiplier Lx (i 0)
  let d (i : Fin 2 → ℤ) := rectangleDerivativeMultiplier Ly (i 1)
  let rate (i : Fin 2 → ℤ) := (κ : ℂ) * ((c i)^2 + (d i)^2) + (β : ℂ) * c i - 1
  let A (i : Fin 2 → ℤ) := 1 + κ * (‖c i‖ ^ 2 + ‖d i‖ ^ 2)
  let idx0 : PeriodicDerivativeIndex s := ⟨(0, 0), by simp⟩
  let src (α : PeriodicDerivativeIndex s) (t : ℝ) := C ((F t).val α)
  let mon {n : ℕ} (α : PeriodicDerivativeIndex n) (i : Fin 2 → ℤ) := c i ^ α.val.1.val * d i ^ α.val.2.val
  have srcMem (α : PeriodicDerivativeIndex s) : MemLp (src α) 2 μ :=
    (C.comp ((ContinuousLinearMap.proj α).comp H.subtypeL)).comp_memLp' (Lp.memLp F)
  have getMode (α : PeriodicDerivativeIndex s) := Analysis.exists_damped_fourier_advection_diffusion_strong
    b hT (src α) c d κ β hκ (fun i => skew_rectangle_multiplier Lx (i 0))
    (fun i => skew_rectangle_multiplier Ly (i 1)) (srcMem α)
  choose U W Uc Uz iW pU eW eU spec using getMode
  have srcMode (α : PeriodicDerivativeIndex s) (t : ℝ) (i : Fin 2 → ℤ) :
      ⟪b i, src α t⟫_ℂ = mon α i * ⟪b i, src idx0 t⟫_ℂ := by
    have Hα := periodicSobolevHn_fourier_tests hx hy s (F t) α i
    simpa only [src, mon, mul_assoc] using Hα
  have um (α : PeriodicDerivativeIndex s) (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 2 → ℤ) :
      ⟪b i, U α t⟫_ℂ = mon α i * ⟪b i, U idx0 t⟫_ℂ := by
    rw [eU α t ht i, eU idx0 t ht i]
    unfold Analysis.forcedFourierMode
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    rw [srcMode α q i]
    ac_rfl
  have wm (α : PeriodicDerivativeIndex s) : ∀ᵐ t ∂μ, ∀ i,
      ⟪b i, W α t⟫_ℂ = mon α i * ⟪b i, W idx0 t⟫_ℂ := by
    filter_upwards [eW α, eW idx0, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t hwα hw₀ ht i
    rw [hwα i, hw₀ i, um α t (Ioc_subset_Icc_self ht) i, srcMode α t i]
    ring
  choose lower a e hSmall hi hj using fun α : PeriodicDerivativeIndex (s + 2) => splitIndex α
  let mult (α : PeriodicDerivativeIndex (s + 2)) (i : Fin 2 → ℤ) := c i ^ a α * d i ^ e α
  have hb (α : PeriodicDerivativeIndex (s + 2)) (i : Fin 2 → ℤ) :
      ‖mult α i‖ ^ 2 ≤ (1 + κ⁻¹) ^ 2 * A i ^ 2 := small_monomial_rate_bound (c i) (d i) hκ (hSmall α)
  choose D iD eD normD using fun α => spec (lower α) (mult α) ((1 + κ⁻¹) ^ 2) (sq_nonneg _) (hb α)
  have dm (α : PeriodicDerivativeIndex (s + 2)) : ∀ᵐ t ∂μ, ∀ i,
      ⟪b i, D α t⟫_ℂ = mon α i * ⟪b i, U idx0 t⟫_ℂ := by
    filter_upwards [eD α, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht htI i
    rw [ht i, um (lower α) t (Ioc_subset_Icc_self htI) i]
    dsimp only [mon, mult]
    rw [hi α, hj α, pow_add, pow_add]
    ac_rfl
  obtain ⟨G, iG, eG⟩ := exists_memLp_periodicSobolevHn_of_fourier μ hx hy (s + 2) (U idx0) D iD
    ((ae_all_iff.mpr dm).mono (by intro t ht α i; simpa only [mon, mul_assoc] using ht α i))
  obtain ⟨Q, iQ, eQ⟩ := exists_memLp_periodicSobolevHn_of_fourier μ hx hy s (W idx0) W iW
    ((ae_all_iff.mpr wm).mono (by intro t ht α i; simpa only [mon, mul_assoc] using ht α i))
  let g := iG.toLp G
  let q := iQ.toLp Q
  have gAE : g =ᵐ[μ] G := MemLp.coeFn_toLp iG
  have qAE : q =ᵐ[μ] Q := MemLp.coeFn_toLp iQ
  have eqDerivs (α : PeriodicDerivativeIndex s) : ∀ᵐ t ∂μ,
      D (mkIndex α.val.1.val α.val.2.val (s := s + 2) (by have := α.prop; omega)) t = U α t := by
    filter_upwards [dm (mkIndex α.val.1.val α.val.2.val (s := s + 2) (by have := α.prop; omega)),
      ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht htI
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, b.repr_apply_apply, ht i, um α t (Ioc_subset_Icc_self htI) i]
    rfl
  have hgraph : (g,q) ∈ periodicHigherEnergyGraph Lx Ly T s := by
    let P := periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)
    apply (Analysis.mem_zeroTraceTimeGraph P 0 g q).2
    filter_upwards [gAE, eG, ae_all_iff.mpr eqDerivs, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc]
      with t hg hgt hD ht
    apply Subtype.ext
    funext α
    let L := (ContinuousLinearMap.proj α).comp H.subtypeL
    have iq := (Lp.memLp q).integrable (by norm_num)
    have comm := L.intervalIntegral_comp_comm (a := 0) (b := t) iq.intervalIntegrable
    change (P (g t)).val α = L (∫ z in 0..t, q z ∂μ)
    change (g t).val (mkIndex α.val.1.val α.val.2.val (s := s + 2) (by have := α.prop; omega)) = _
    rw [hg, hgt, hD α, ← comm]
    rw [pU α t (Ioc_subset_Icc_self ht)]
    have iwt := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((iW α).integrable (by norm_num))).mono_set (by
        rw [uIcc_of_le ht.1.le, uIcc_of_le hT]
        exact Icc_subset_Icc_right ht.2)
    change R (∫ z in 0..t, W α z) = _
    rw [← R.intervalIntegral_comp_comm iwt, intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_of_le ht.1.le, Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)]
    apply MeasureTheory.integral_congr_ae
    apply ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2))
    filter_upwards [qAE, eQ] with z hq hz
    change R (W α z) = (q z).val α
    rw [hq, hz α]
  refine ⟨⟨(g,q), hgraph⟩, ?_⟩
  apply Lp.ext
  let B := periodicHigherDampedDiffusionForm Lx Ly s κ β
  have eL : (periodicHigherDampedDiffusionOperator Lx Ly T s κ β ⟨(g,q), hgraph⟩ : Lp H 2 μ) =
      (-B).compLpL 2 μ g + q := rfl
  rw [eL]
  filter_upwards [gAE, qAE, eG, eQ, ae_all_iff.mpr dm, ae_all_iff.mpr eW,
    ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc,
    Lp.coeFn_add ((-B).compLpL 2 μ g) q, (-B).coeFn_compLpL g] with t hg hq eGt eQt dmt eWt ht hadd hBg
  rw [hadd]
  change ((-B).compLpL 2 μ g) t + q t = F t
  rw [hBg, hq, hg, neg_apply, neg_add_eq_sub]
  apply Subtype.ext
  funext α
  let x := α.val.1.val
  let y := α.val.2.val
  have hxy : x + y ≤ s := α.prop
  let j₀ := mkIndex x y (s := s + 2) (by omega)
  let j₁ := mkIndex (x + 1) y (s := s + 2) (by omega)
  let j₂ := mkIndex (x + 2) y (s := s + 2) (by omega)
  let j₃ := mkIndex x (y + 2) (s := s + 2) (by omega)
  have ec : W α t = κ • (D j₂ t + D j₃ t) + β • D j₁ t - D j₀ t + src α t := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, b.repr_apply_apply, eWt α i, um α t (Ioc_subset_Icc_self ht) i]
    simp only [inner_add_right, inner_sub_right, inner_smul_right_eq_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_eq_complex_ofReal, dmt]
    dsimp only [rate, mon, j₀, j₁, j₂, j₃, mkIndex, x, y]
    rw [pow_add, pow_add, pow_add]
    ring
  have idRC : R (src α t) = (F t).val α := by
    let Z := (F t).val α
    change R (C Z) = Z
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL Z, Complex.reCLM.coeFn_compLpL (C Z)] with z hC hR
    rw [hR, hC]
    rfl
  change (Q t).val α - (κ • ((G t).val j₂ + (G t).val j₃) + β • (G t).val j₁ - (G t).val j₀) = (F t).val α
  rw [eQt α, eGt j₀, eGt j₁, eGt j₂, eGt j₃, ec,
    map_add, map_sub, map_add, map_smul, map_smul, map_add, idRC]
  abel

/-- The higher-order parabolic operator for constant diffusion and drift. -/
def periodicHigherDiffusionOperator (Lx Ly T : ℝ) (s : ℕ) (κ β : ℝ) :
    periodicHigherEnergyGraph Lx Ly T s →L[ℝ] Lp (periodicSobolevHn Lx Ly s) 2 (volume.restrict (Ioc 0 T)) :=
  let P := periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)
  Analysis.timeEnergyOperator (μ := volume.restrict (Ioc 0 T)) P 0
    (-(periodicHigherDampedDiffusionForm Lx Ly s κ β + P))

set_option maxHeartbeats 3000000 in
/-- Constant diffusion and drift are surjective on the higher periodic
parabolic graph. The original, undamped zero Fourier mode is included. -/
theorem exists_periodicHigherDiffusionOperator_preimage {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ) (κ β : ℝ) (hκ : 0 < κ)
    (F : Lp (periodicSobolevHn Lx Ly s) 2 (volume.restrict (Ioc 0 T))) :
    ∃ G : periodicHigherEnergyGraph Lx Ly T s, periodicHigherDiffusionOperator Lx Ly T s κ β G = F := by
  let J := periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)
  let _ : CompleteSpace (periodicSobolevHn Lx Ly s) := completeSpace_periodicSobolevHn Lx Ly s
  let D := periodicHigherDampedDiffusionForm Lx Ly s κ β
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have shift : -(D + J) + J = -D := by abel
  have shifted : Function.Surjective (Analysis.timeEnergyOperator (μ := μ) J 0 (-(D + J) + J)) := by
    rw [shift]
    exact exists_periodicHigherDampedDiffusionOperator_preimage hx hy hT s κ β hκ
  exact Analysis.timeEnergyOperator_surjective_of_shifted (T := T) J (-(D + J)) shifted F


end
end DufetelleMath.MathematicalFinance
