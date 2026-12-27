/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ActualVarianceClockFixingPrice
import DufetelleMath.MathematicalFinance.VarianceClockPriceScoreAdjoint

/-! The backward adjoint for actual bounded Borel grid payoffs. -/

open Filter LSV MeasureTheory ProbabilityTheory Set DufetelleMath.Probability
open scoped BigOperators ContDiff ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace DufetelleMath.MathematicalFinance

private def actualBorelCalibrationIdentity {P : Type*}
    [TopologicalSpace P] [Mul P] (G U : P → P) (g : P) : Prop :=
  ∀ᶠ g' in 𝓝 g, U g'*U g'*G (U g') = g'

private noncomputable def actualBorelCalendarEnergy {T : ℝ} (hT : 0 ≤ T)
    (e : C(Icc (0 : ℝ) T,ℝ)) (t : Icc (0 : ℝ) T) : ℝ :=
  ∫ s in (0 : ℝ)..t.val,(e (projIcc 0 T hT s))^2

private def actualBorelCalibrationContract {Ω K : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 < T)
    (P : Measure Ω) (r Kcal Ccal : ℝ) (u k : K → C(Icc (0 : ℝ) T,ℝ))
    (noisePath : K → Bool → Ω → C(Icc (0 : ℝ) T,ℝ))
    (Z : K → ℝ → Ω → C(Icc (0 : ℝ) T,ℝ)) (payoffPath : K → ℝ → Ω → ℝ) : Prop :=
    let Time := varianceClockTimeMeasure T
    let Curves := C(Icc (0 : ℝ) T,ℝ)
    let E := {e : Curves // ‖e‖ < r}
    let value := payoffPath
    ∀ (price : Curves → ℝ) (G U : Curves → Curves) (g : Curves) (DG DU : Curves →L[ℝ] Curves)
      (base : K) (select : E → K),
    (∀ t, 0 < U g t) → (∀ t, 0 < G (U g) t) →
    HasFDerivAt G DG (U g) → HasFDerivAt U DU g →
    actualBorelCalibrationIdentity G U g →
    (∀ e t, |DG e t| ≤ Kcal*Real.sqrt (actualBorelCalendarEnergy hT.le e t)) →
    (∀ᶠ g' in 𝓝 g, ‖U g'-U g-DU (g'-g)‖ ≤ Ccal*‖g'-g‖^2) →
    (∀ e, u e = U g) →
    (∀ e, ∀ᵐ w ∂P, noisePath e false w = noisePath base false w) →
    (∀ e : E, k (select e) = e.val) →
    (∀ e₁ e₂ e : E, ∀ c₁ c₂ : ℝ, e.val = c₁ • e₁.val+c₂ • e₂.val →
      ∀ᵐ w ∂P, noisePath (select e) true w = c₁ • noisePath (select e₁) true w+c₂ • noisePath (select e₂) true w) →
    Measurable (Z base 0) →
    price (U g) = (∫ w,value base 0 w ∂P) →
    (∀ e : E, price (U g+e.val) = ∫ w,value (select e) 1 w ∂P) →
    ∃ (DP : Curves →L[ℝ] ℝ) (R : Icc (0 : ℝ) T × Icc (0 : ℝ) T → ℝ) (p v : Lp ℝ 2 Time),
      HasFDerivAt price DP (U g) ∧
      Measurable R ∧ (∀ t s, t < s → R (t,s) = 0) ∧
      (∀ e t, DG e t = ∫ s,R (t,s)*e s ∂Time) ∧
      (∀ e, DP e = ∫ t,p t*e t ∂Time) ∧
      (∀ᵐ s ∂Time, p s = 2*U g s*G (U g) s*v s + ∫ t in Ici s,R (t,s)*((U g t)^2*v t) ∂Time) ∧
      (∀ z : Lp ℝ 2 Time, (∀ᵐ s ∂Time, p s = 2*U g s*G (U g) s*z s +
        ∫ t in Ici s,R (t,s)*((U g t)^2*z t) ∂Time) → z = v) ∧
      HasFDerivAt (price ∘ U) (DP.comp DU) g ∧
      (∀ e, (DP.comp DU) e = ∫ t,v t*e t ∂Time) ∧
      ∃ C ≥ 0, ∀ᶠ g' in 𝓝 g, |price (U g')-price (U g)-(∫ t,v t*(g'-g) t ∂Time)| ≤ C*‖g'-g‖^2

/-- Actual bounded Borel fixing payoffs have a recalibrated L² adjoint
when the physical height lines, moments, and calibration meet their
certificates. The partial derivative of the price respects the
admissible physical directions and solves the backward equation. -/
theorem exists_actual_varianceClock_calibrated_Borel_grid_price_L2_adjoint
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω K : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Nonempty K]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t w => (W t w)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ w, Continuous (W · w))
    (n : ℕ) (a b : Fin (n+1) → Icc (0 : ℝ) d.T) (hab : ∀ i, a i < b i)
    (hAdj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (hCells : ∀ i j, i ≠ j → Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))
    (q V : A → C(Icc (0 : ℝ) d.T,ℝ))
    (hqM : Measurable q) (hVM : Measurable V) (hq : ∀ x t, 0 ≤ q x t) (hV : ∀ x t, 0 ≤ V x t)
    (u k : K → C(Icc (0 : ℝ) d.T,ℝ))
    (N : K → Bool → A × Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (corr : K → Bool → A → C(Icc (0 : ℝ) d.T,ℝ)) (hCorr : ∀ e j, Measurable (corr e j))
    (Z : K → ℝ → A × Ω → C(Icc (0 : ℝ) d.T,ℝ)) (z₀ : A → ℝ) (hz₀ : Measurable z₀)
    (hStart : ∀ e θ, θ ∈ Icc (0 : ℝ) 1 → ∀ᵐ w ∂ν.prod μ, Z e θ w (a 0) = z₀ w.1)
    {drift : ℝ → ℝ} (hd : ContDiff ℝ 3 drift)
    {L K₂ B₀ S C lo hi K₃ v m Cnoise : ℝ}
    (hL : 0 ≤ L) (hK₂ : 0 ≤ K₂) (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C) (hlo : 0 < lo)
    (hSign : ∀ z, 0 ≤ deriv drift z ∧ deriv drift z ≤ S)
    (hLip : ∀ x y, |drift x-drift y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |deriv drift x-deriv drift y| ≤ K₂*|x-y|)
    (hDrv : ∀ x, |drift x| ≤ B₀ ∧ |deriv drift x| ≤ L ∧
      |deriv (deriv drift) x| ≤ K₂ ∧ |deriv (deriv (deriv drift)) x| ≤ K₃)
    (hK₃ : 0 ≤ K₃) (hv : 0 ≤ v) (hCnoise : 0 ≤ Cnoise)
    (hu : ∀ e r, lo ≤ u e r ∧ u e r ≤ hi)
    (hu₁ : ∀ e r, lo ≤ u e r+k e r ∧ u e r+k e r ≤ hi)
    (hDamp : ∀ x r, (hi+lo/2)^2*V x r*S ≤ C*q x r)
    {payoff : A × (Fin (n+1) → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hPay₀ : 0 ≤ B) (hPayB : ∀ y, |payoff y| ≤ B)
    {r Kcal Ccal : ℝ} (hr : 0 < r) (hKcal : 0 ≤ Kcal) (hCcal : 0 ≤ Ccal) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let P := ν.prod μ
    let height := fun e (j : Bool) => if j then k e else u e
    let driftHeight := fun e θ => u e+θ • k e
    let noisePath := fun e j (w : A × Ω) => N e j w + corr e j w.1
    let weight := fun (e : K) (θ : ℝ) (x : A) (s : ℝ) =>
      (driftHeight e θ (projIcc 0 d.T hT.le s))^2*V x (projIcc 0 d.T hT.le s)
    let 𝒢 := revealedFactorFiltration (A := A) ℱ
    let Wp := fun t (w : A × Ω) => W t w.2
    let f := fun e j t (x : A) => height e j t*Real.sqrt (q x t)
    let φ := fun j t x => (Ioc (a j) (b j)).indicator (fun s => Real.sqrt (q x s)) t
    let ψ := fun e j i t x => (Ioc (a i) (b i)).indicator (fun s => f e j s x) t
    let integrand : K → (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A → ℝ :=
      fun e => Sum.elim (fun i => ψ e i.1 i.2) φ
    let clock := fun i x => ∫ s in Ioc (a i).val (b i).val,q x (cl s)
    let κ := fun e => Real.sqrt (∫ s in (0 : ℝ)..d.T,(k e (cl s))^2)
    let centered := fun i e w => noisePath e true w-ContinuousMap.const I (noisePath e true w (a i))
    (∀ x i, 0 < clock i x) →
    (∀ i, HasAllFiniteMoments P (fun w => (Real.sqrt (clock i w.1))⁻¹)) →
    (∀ r : ℝ, 1 ≤ r → ∃ M : ℝ, ∀ t,
      Integrable (fun w : A × Ω => (V w.1 t)^r) P ∧ (∫ w,(V w.1 t)^r ∂P) ≤ M) →
    (∀ r : ℝ, 1 ≤ r → ∃ M : ℝ, ∀ t,
      Integrable (fun w : A × Ω => (q w.1 t)^r) P ∧ (∫ w,(q w.1 t)^r ∂P) ≤ M) →
    (∀ t, Integrable (fun w : A × Ω => V w.1 t) P ∧ (∫ w,V w.1 t ∂P) ≤ m) →
    (∀ t, Integrable (fun w : A × Ω => (V w.1 t)^2) P ∧ (∫ w,(V w.1 t)^2 ∂P) ≤ v^2) →
    (∀ e, Measurable (noisePath e true)) →
    (∀ i e, MemLp (fun w => ‖centered i e w‖) 4 P ∧
      lpNorm (fun w => ‖centered i e w‖) 4 P ≤ Cnoise*κ e) →
    (∀ e θ, θ ∈ Icc (0 : ℝ) 1 → ∀ᵐ w ∂P, ∀ t,
      Z e θ w t = z₀ w.1+N e false w t+θ*N e true w t+corr e false w.1 t+θ*corr e true w.1 t-
        ∫ s in (0 : ℝ)..t.val,weight e θ w.1 s * drift (Z e θ w (projIcc 0 d.T hT.le s))) →
    (∀ e j, d.IsFiniteEnergyItoIntegral hT.le P 𝒢 Wp
      (fun s w => f e j (cl s) w.1) (fun t w => N e j w t)) →
    (∀ e j, Martingale (fun t w => N e j w t) 𝒢 P) →
    ∀ J : K → (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A × Ω → ℝ,
    (∀ e i t, Measurable (J e i t)) → (∀ e i, ∀ᵐ w ∂P, Continuous (J e i · w)) →
    (∀ e i, d.IsFiniteEnergyItoIntegral hT.le P 𝒢 Wp (fun s w => integrand e i (cl s) w.1) (J e i)) →
    (∀ e i, Martingale (J e i) 𝒢 P) →
    (∀ e e' i, J e (.inr i) = J e' (.inr i)) →
    actualBorelCalibrationContract hT P r Kcal Ccal u k noisePath Z
      (fun e θ w => payoff (w.1,fun i => Z e θ w (b i))) := by
  intro I cl P height driftHeight noisePath weight 𝒢 Wp f φ ψ integrand clock κ centered hMass hInv
    hOccV hOccQ hMean hV₂ hNoiseM hNoiseB hFlow hN hNM J hJm hJc hJ hJM hCommon
  unfold actualBorelCalibrationContract
  intro Time Curves E value price G U g DG DU base select hU hG hDG hDU hCal hCausal hUrem hBaseH hBaseN
    hSelect hLinear hBaseM hPrice₀ hPrice₁
  obtain ⟨score,L₁,hL₁,M₂,hM₂,hRem,hScoreLin⟩ :=
    abs_actual_varianceClock_fixing_price_taylor_and_score_linearity d hT ν μ ℱ W hW hQ hWg hWc
      n a b hab hAdj hCells q V hqM hVM hq hV u k N corr hCorr Z z₀ hz₀ hStart hd
      hL hK₂ hB₀ hC hlo hSign hLip hLip' hDrv hK₃ hv hCnoise hu hu₁ hDamp hPay hPay₀ hPayB
      hMass hInv hOccV hOccQ hMean hV₂ hNoiseM hNoiseB hFlow hN hNM J hJm hJc hJ hJM hCommon
  obtain ⟨hBaseEq,hScoreLin⟩ := hScoreLin base (fun e => (hBaseH e).trans (hBaseH base).symm) hBaseN
  have hValueEq (e : K) : value e 0 =ᵐ[P] value base 0 := by
    filter_upwards [hBaseEq e] with w hw
    change payoff (w.1,fun i => Z e 0 w (b i)) = payoff (w.1,fun i => Z base 0 w (b i))
    rw [hw]
  have hValM : Measurable (value base 0) := hPay.comp
    (measurable_fst.prodMk (Measurable.of_eval (fun i => (ContinuousMap.measurable_eval (b i)).comp hBaseM)))
  have hκ (e : E) : κ (select e) = ‖ContinuousMap.toLp 2 Time ℝ e.val‖ := by
    rw [norm_varianceClockTime_toLp hT.le]
    change Real.sqrt (∫ s in (0 : ℝ)..d.T,(k (select e) (cl s))^2) = _
    rw [hSelect e]
    rfl
  obtain ⟨DP,R,p,v,hDP,_,hRm,hSupport,hRepr,hPair,hBack,hUnique,hDerivative,hPairing,hRemainder⟩ :=
    exists_varianceClock_calibrated_Borel_price_adjoint_of_admissible_scores P hT.le hr hPay₀ hL₁ hM₂
      hKcal hCcal (value base 0) hValM (fun w => hPayB _) price G U g DG DU (score ∘ select)
      hU hG hDG hDU (by simpa only [actualBorelCalibrationIdentity,pow_two] using hCal) hCausal hUrem (fun e => by
        have h := (hRem (select e)).2.1
        change (∫ w,|score (select e) w| ∂P) ≤ L₁*κ (select e) at h
        rw [hκ e] at h
        exact ⟨(hRem (select e)).1,h⟩) (fun e₁ e₂ e c₁ c₂ h => by
          have he : k (select e) = c₁ • k (select e₁)+c₂ • k (select e₂) := by
            rw [hSelect,hSelect,hSelect,h]
          exact hScoreLin (select e₁) (select e₂) (select e) c₁ c₂ he (hLinear e₁ e₂ e c₁ c₂ h))
      (fun e => by
        have h := (hRem (select e)).2.2
        change |(∫ w,value (select e) 1 w ∂P)-(∫ w,value (select e) 0 w ∂P)-
          (∫ w,value (select e) 0 w*score (select e) w ∂P)| ≤ B*M₂*(κ (select e))^2/2 at h
        rw [← hPrice₁ e,integral_congr_ae (hValueEq (select e)),← hPrice₀,hκ e,
          integral_congr_ae ((hValueEq (select e)).mono (fun w hw => congrArg (fun x => x*score (select e) w) hw))] at h
        exact h)
  exact ⟨DP,R,p,v,hDP,hRm,hSupport,hRepr,hPair,hBack,hUnique,hDerivative,hPairing,hRemainder⟩

end DufetelleMath.MathematicalFinance
