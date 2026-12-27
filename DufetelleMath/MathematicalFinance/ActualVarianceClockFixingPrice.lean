/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ReservedVarianceClockFixingPrice
import DufetelleMath.MathematicalFinance.ActualVarianceClockFixingLine
import DufetelleMath.MathematicalFinance.VarianceClockLinearCellScore

/-! Uniform Borel price remainders for actual variance-clock fixing families. -/

open Filter LSV MeasureTheory ProbabilityTheory Set DufetelleMath.Probability
open scoped BigOperators ContDiff ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 6200000

namespace DufetelleMath.MathematicalFinance

/-- Actual affine variance-clock paths have a uniform quadratic Borel
price remainder on a common reserve space. When their base height and
base noise agree, their scores respect linear combinations of shocks. -/
theorem abs_actual_varianceClock_fixing_price_taylor_and_score_linearity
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
    (hPay₀ : 0 ≤ B) (hPayB : ∀ y, |payoff y| ≤ B) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let P := ν.prod μ
    let height := fun e (j : Bool) => if j then k e else u e
    let driftHeight := fun e θ => u e+θ • k e
    let noisePath := fun e j (w : A × Ω) => N e j w + corr e j w.1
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
        ∫ s in (0 : ℝ)..t.val,(driftHeight e θ (projIcc 0 d.T hT.le s))^2*V w.1 (projIcc 0 d.T hT.le s)*
          drift (Z e θ w (projIcc 0 d.T hT.le s))) →
    (∀ e j, d.IsFiniteEnergyItoIntegral hT.le P 𝒢 Wp
      (fun s w => f e j (cl s) w.1) (fun t w => N e j w t)) →
    (∀ e j, Martingale (fun t w => N e j w t) 𝒢 P) →
    ∀ J : K → (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A × Ω → ℝ,
    (∀ e i t, Measurable (J e i t)) → (∀ e i, ∀ᵐ w ∂P, Continuous (J e i · w)) →
    (∀ e i, d.IsFiniteEnergyItoIntegral hT.le P 𝒢 Wp (fun s w => integrand e i (cl s) w.1) (J e i)) →
    (∀ e i, Martingale (J e i) 𝒢 P) →
    (∀ e e' i, J e (.inr i) = J e' (.inr i)) →
    let value := fun e θ w => payoff (w.1,fun i => Z e θ w (b i))
    ∃ (score : K → A × Ω → ℝ), ∃ L₁ ≥ 0, ∃ M₂ ≥ 0, (∀ e,
      Integrable (score e) P ∧ (∫ w,|score e w| ∂P) ≤ L₁*κ e ∧
      |(∫ w,value e 1 w ∂P)-(∫ w,value e 0 w ∂P)-(∫ w,value e 0 w*score e w ∂P)|
        ≤ B*M₂*(κ e)^2/2) ∧
    (∀ base : K, (∀ e, u e = u base) →
      (∀ e, ∀ᵐ w ∂P, noisePath e false w = noisePath base false w) →
      (∀ e, Z e 0 =ᵐ[P] Z base 0) ∧
      (∀ (e₁ e₂ e : K) (c₁ c₂ : ℝ),
      k e = c₁ • k e₁+c₂ • k e₂ →
      (∀ᵐ w ∂P, noisePath e true w = c₁ • noisePath e₁ true w+c₂ • noisePath e₂ true w) →
      ∀ᵐ w ∂P, score e w = c₁*score e₁ w+c₂*score e₂ w)) := by
  intro I cl P height driftHeight noisePath 𝒢 Wp f φ ψ integrand clock κ centered hMass hInv
    hOccV hOccQ hMean hV₂ hNoiseM hNoiseB hFlow hN hNM J hJm hJc hJ hJM hCommon value
  have hFlow' (e : K) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ∀ᵐ w ∂P, ∀ t,
      Z e θ w t = z₀ w.1+(N e false w+θ • N e true w+corr e false w.1+θ • corr e true w.1) t-
        ∫ s in (0 : ℝ)..t.val,(driftHeight e θ (projIcc 0 d.T hT.le s))^2*V w.1 (projIcc 0 d.T hT.le s)*
          drift (Z e θ w (projIcc 0 d.T hT.le s)) := by
    simpa only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,← add_assoc] using hFlow e θ hθ
  have hfam e := exists_actual_varianceClock_smooth_fixing_cell_paths d hT ν μ ℱ W hW hQ hWg hWc
    n a b hab hAdj hCells q V hqM hVM hq hV (u e) (k e) (N e) (corr e) (hCorr e) (Z e) z₀ hz₀
    (hStart e) hd hL hK₂ hB₀ hC hlo hSign hLip hLip' (fun x => (hDrv x).1) (hu e) (hu₁ e) hDamp
    hMass (hFlow' e) (hN e) (hNM e) (J e) (hJm e) (hJc e) (hJ e) (hJM e)
  choose ξ G F jac χ path hξ hξ₀ hG hInd hLaw hReserve hχ hBand hPath hPathC hTerminal hDecomp
    hJac hmF hCF hFix using hfam
  let e₀ : K := Classical.choice inferInstance
  let R := G e₀
  have hGCommon (e : K) : G e = R := by
    funext w i
    rw [hReserve e w i,show R w i = G e₀ w i from rfl,hReserve e₀ w i,hCommon e e₀ i]
  have hInd' e : IndepFun (ξ e) R P := (hGCommon e) ▸ hInd e
  let E := A × (Bool × Fin (n+1) → C(I,ℝ))
  let pay := fun x : E × (Fin (n+1) → ℝ) => payoff (x.1.1,x.2)
  have hpay : Measurable pay := hPay.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let index := fun j => Fin.ofNat (n+1) j
  have hIndex (i : Fin (n+1)) : index i.val = i := by
    apply Fin.ext
    exact (Fin.coe_ofNat_eq_mod _ _).trans (Nat.mod_eq_of_lt i.isLt)
  let a' := fun (i : Fin (n+1)) => a (index i.val)
  let b' := fun (i : Fin (n+1)) => b (index i.val)
  have hab' (i : Fin (n+1)) : a' i < b' i := hab (index i.val)
  let elapsed := fun (i : Fin (n+1)) => (b' i).val-(a' i).val
  let shift := fun i => varianceClockCellShift (a' i) (b' i)
  let clamp := fun i => projIcc 0 (elapsed i) (sub_nonneg.mpr (hab' i).le)
  let A' := fun i (w : A × Ω) => ∫ s in (0 : ℝ)..elapsed i,q w.1 (shift i (clamp i s))
  have hClock i w : clock (index i.val) w.1 = A' i w :=
    varianceClock_cell_occupation_translate hT.le (a' i) (b' i) (hab' i).le (q w.1)
  have hInv' i : HasAllFiniteMoments P (fun w => (Real.sqrt (A' i w))⁻¹) := by
    simp_rw [← hClock i]
    exact hInv (index i.val)
  let T := ↥(Icc (0 : ℝ) 1)
  let sample := fun e θ w => gaussianTerminalFixings (F e θ (ξ e w)) (n+1) (R w)
  let history := fun (i : Fin (n+1)) (e : K × T) w => (ξ e.1 w,
    fun j : Fin i.val => sample e.1 e.2.val w ⟨j.val,j.isLt.trans i.isLt⟩)
  let start : (j : ℕ) → E × (Fin j → ℝ) → ℝ
    | 0,x => z₀ x.1.1
    | j+1,x => x.2 (Fin.last j)
  let res := fun e j (x : E) i => x.2 (j,i)+corr e j x.1-ContinuousMap.const I (corr e j x.1 (a i))
  let input := fun i (e : K × T) w => ContinuousMap.const _ (start i.val (history i e w))+
    (res e.1 false (ξ e.1 w) (index i.val)).comp (shift i)
  let noise := fun i (e : K × T) w => (res e.1 true (ξ e.1 w) (index i.val)).comp (shift i)
  have hU : 0 ≤ hi+lo/2 := (by positivity : 0 ≤ lo/2).trans ((hBand e₀ 0 (a 0)).1.trans (hBand e₀ 0 (a 0)).2)
  have hHeight (e : K) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (r : I) : |(u e+t • k e) r| ≤ hi+lo/2 := by
    have he : χ e t = t := (hχ e t ht).eq_of_nhds
    have hb := hBand e t r
    rw [he] at hb
    exact (abs_of_nonneg ((by positivity : 0 ≤ lo/2).trans hb.1)).trans_le hb.2
  have hTaylor := abs_varianceClock_fixing_price_taylor_of_reserved_cells P (n+1) ξ R hξ (hG e₀) hInd'
    (hLaw e₀) F jac (fun e t x j seen z => (hJac e t x j seen z).1)
    (fun e t x j seen z => (hJac e t x j seen z).2) hmF hCF hT.le a' b' hab' u k
    (q ∘ Prod.fst) (V ∘ Prod.fst) (hqM.comp measurable_fst) (hVM.comp measurable_fst)
    (fun w t => hq w.1 t) (fun w t => hV w.1 t) χ hχ (fun e => noisePath e true) hNoiseM
    hd (fun x => (hSign x).1) hU hB₀ hL hK₂ hK₃ (by positivity : 0 < lo/2) hC hv hCnoise
    hHeight hLip hDrv hOccV hOccQ hMean hV₂ hpay hPay₀ (fun x => hPayB _) (fun i => ae_of_all _ (fun w => by
      change 0 < A' i w
      rw [← hClock i]
      exact hMass w.1 (index i.val)))
    hInv' (fun i e => hNoiseB (index i.val) e)
    (fun i e => ae_of_all _ (fun w => by
      change lo/2*Real.sqrt (A' i w)/(1+C*A' i w) ≤ jac e.1 e.2.val (ξ e.1 w) i.val (history i e w).2 (R w i)
      have h : lo/2*Real.sqrt (A' i ((ξ e.1 w).1,w.2))/(1+C*A' i ((ξ e.1 w).1,w.2)) ≤
          jac e.1 e.2.val (ξ e.1 w) i.val (history i e w).2 (R w i) :=
        (hTerminal e.1 e.2.val (ξ e.1 w) i.val (history i e w).2 (R w i)).2
      rwa [hξ₀ e.1 w] at h))
    input noise
  let residual := fun (i : Fin (n+1)) e j w => (res e j (ξ e w) (index i.val)).comp (shift i)
  let restrict := fun i (N : C(I,ℝ)) => (N-ContinuousMap.const I (N (a' i))).comp (shift i)
  let loading := fun i w (h : C(I,ℝ)) => (Real.sqrt (A' i w))⁻¹ •
    timePrimitiveContinuousMap (sub_nonneg.mpr (hab' i).le) ((q w.1).comp (shift i)*h.comp (shift i))
  have hRestore (e : K) (j : Bool) : ∀ᵐ w ∂P, ∀ i,
      residual i e j w+R w i • loading i w (height e j) = restrict i (noisePath e j w) := by
    filter_upwards [hDecomp e] with w hw
    intro i
    apply varianceClock_cell_noise_eq_restricted_centered hT.le (a' i) (b' i) (hab' i).le (height e j) (q w.1)
      (noisePath e j w) (res e j (ξ e w) (index i.val)) (R w i)
    intro t ht
    have he := hw j (index i.val) t ht
    have hRes : G e w (index i.val) = R w i := by rw [hGCommon,hIndex]
    rw [hRes] at he
    rw [show noisePath e j w t-noisePath e j w (a' i) =
      N e j w t-N e j w (a' i)+(corr e j w.1 t-corr e j w.1 (a' i)) by
        simp only [noisePath,ContinuousMap.add_apply]; ring]
    exact he
  have hStartCongr (j : ℕ) (x y : E) (p q : Fin j → ℝ) (hxy : x.1 = y.1) (hpq : p = q) :
      start j (x,p) = start j (y,q) := by
    cases j <;> simp only [start,hxy,hpq]
  have hNoise' (i : Fin (n+1)) (e : K × T) : ∀ᵐ w ∂P,
      let impulse := (Real.sqrt (A' i w))⁻¹ • timePrimitiveContinuousMap
        (sub_nonneg.mpr (hab' i).le) (((q w.1).comp (shift i))*((k e.1).comp (shift i)))
      noise i e w+R w i • impulse =
        (centered (index i.val) e.1 w).comp (shift i) :=
    (hRestore e.1 true).mono (fun _ hw => hw i)
  let localPath := fun (i : Fin (n+1)) (e : K × T) w (p : ℝ × ℝ) =>
    path e.1 i.val p.1 (history i e w) p.2
  have hPathEq (i : Fin (n+1)) (e : K × T) (w : A × Ω) :
      ∀ (t z : ℝ) (r : Icc (0 : ℝ) (elapsed i)),
        let height := fun s => (u e.1+χ e.1 t • k e.1) (shift i (clamp i s))
        let factor := fun s => V w.1 (shift i (clamp i s))
        localPath i e w (t,z) r = input i e w r+χ e.1 t*noise i e w r+
          z*((∫ s in (0 : ℝ)..r.val,height s*q w.1 (shift i (clamp i s)))/Real.sqrt (A' i w))-
          ∫ s in (0 : ℝ)..r.val,(height s)^2*factor s*drift (localPath i e w (t,z) (clamp i s)) := by
    intro t z r height factor
    let x := history i e w
    convert hPath e.1 i.val t x z r using 2 <;>
      simp only [localPath,input,noise,ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.comp_apply,
        x,history,res,start,shift,clamp,elapsed,a',b',index,hξ₀,A',I,height,factor]
    rfl
  have hPath' (i : Fin (n+1)) (e : K × T) : ∀ᵐ w ∂P,
      ∃ X : ℝ × ℝ → C(Icc (0 : ℝ) (elapsed i),ℝ), ContDiff ℝ 3 X ∧
      (∀ (t z : ℝ) (r : Icc (0 : ℝ) (elapsed i)),
        let height := fun s => (u e.1+χ e.1 t • k e.1) (shift i (clamp i s))
        let factor := fun s => V w.1 (shift i (clamp i s))
        X (t,z) r = input i e w r+χ e.1 t*noise i e w r+
          z*((∫ s in (0 : ℝ)..r.val,height s*q w.1 (shift i (clamp i s)))/Real.sqrt (A' i w))-
          ∫ s in (0 : ℝ)..r.val,(height s)^2*factor s*drift (X (t,z) (clamp i s))) ∧
      (∀ t z, F e.1 t (ξ e.1 w) i.val (history i e w).2 z =
        X (t,z) ⟨elapsed i,sub_nonneg.mpr (hab' i).le,le_rfl⟩) := by
    exact ae_of_all _ (fun w => ⟨localPath i e w,hPathC e.1 i.val (history i e w),hPathEq i e w,
      fun t z => (hTerminal e.1 t (ξ e.1 w) i.val (history i e w).2 z).1⟩)
  obtain ⟨L₁,hL₁,M₂,hM₂,hBound⟩ := hTaylor hNoise' hPath'
  let score := fun e w => ∑ i,
    let x := history i (e,⟨0,le_rfl,by norm_num⟩) w
    let f := fun z : ℝ × ℝ => F e z.1 x.1 i.val x.2 z.2
    let j := fun z : ℝ × ℝ => jac e z.1 x.1 i.val x.2 z.2
    let pt := ((0 : ℝ),R w i)
    let P := fderiv ℝ f pt ((1 : ℝ),0)
    let J₁ := fderiv ℝ j pt ((0 : ℝ),1)
    let P₁ := fderiv ℝ j pt ((1 : ℝ),0)
    let inv := (j pt)⁻¹
    gaussianIntegrationByPartsWeight (R w i) (P*inv) (P₁*inv-P*J₁*inv^2)
  refine ⟨score,L₁,hL₁,M₂,hM₂,fun e => ?_,?_⟩
  · have hVal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (fun w => pay (ξ e w,sample e t w)) =ᵐ[P] value e t := by
      have h := hFix e t ht
      rw [hGCommon e] at h
      filter_upwards [h] with w hw
      change pay (ξ e w,sample e t w) = payoff (w.1,fun i => Z e t w (b i))
      rw [show sample e t w = (fun i => Z e t w (b i)) from hw.symm]
      change payoff ((ξ e w).1,_) = _
      rw [hξ₀ e w]
    have h1 := hVal 1 (by constructor <;> norm_num)
    have h0 := hVal 0 (by constructor <;> norm_num)
    obtain ⟨hI,hL,hB⟩ := hBound e
    refine ⟨hI,hL,?_⟩
    change |(∫ w,pay (ξ e w,sample e 1 w) ∂P)-(∫ w,pay (ξ e w,sample e 0 w) ∂P)-
      (∫ w,pay (ξ e w,sample e 0 w)*score e w ∂P)| ≤ B*M₂*(κ e)^2/2 at hB
    rwa [integral_congr_ae h1,integral_congr_ae h0,
      integral_congr_ae (h0.mono (fun w hw => congrArg (fun x => x*score e w) hw))] at hB
  · intro base hUbase hBaseNoise
    let zero : T := ⟨0,le_rfl,by norm_num⟩
    have hZero (e : K) : χ e 0 = 0 := (hχ e 0 zero.2).eq_of_nhds
    have hBasePaths (e : K) : ∀ᵐ w ∂P, Z e 0 w = Z base 0 w := by
      filter_upwards [hFlow' e 0 zero.2,hFlow' base 0 zero.2,hBaseNoise e] with w he hb hNBase
      let baseInput := ContinuousMap.const I (z₀ w.1)+noisePath base false w
      have he' (t : I) : Z e 0 w t = baseInput t-
          ∫ s in (0 : ℝ)..t.val,(u base (projIcc 0 d.T hT.le s))^2*V w.1 (projIcc 0 d.T hT.le s)*
            drift (Z e 0 w (projIcc 0 d.T hT.le s)) := by
        have heS (t : I) : N e false w t+corr e false w.1 t = noisePath base false w t :=
          congrArg (fun J : C(I,ℝ) => J t) hNBase
        simpa only [baseInput,ContinuousMap.add_apply,ContinuousMap.const_apply,zero_smul,add_zero,
          driftHeight,hUbase e,ContinuousMap.pow_apply,add_assoc,heS] using he t
      have hb' (t : I) : Z base 0 w t = baseInput t-
          ∫ s in (0 : ℝ)..t.val,(u base (projIcc 0 d.T hT.le s))^2*V w.1 (projIcc 0 d.T hT.le s)*
            drift (Z base 0 w (projIcc 0 d.T hT.le s)) := by
        simpa only [baseInput,noisePath,ContinuousMap.add_apply,ContinuousMap.const_apply,
          zero_smul,add_zero,driftHeight,ContinuousMap.pow_apply,add_assoc] using hb t
      exact eq_dissipative_lamperti_paths hT.le baseInput ((u base)^2*V w.1) _ _
        (fun x => ((hd.differentiable (by norm_num)) x).hasDerivAt) (hd.continuous_deriv (by norm_num))
        (fun x => (hSign x).1) (fun t => mul_nonneg (sq_nonneg _) (hV w.1 t)) he' hb'
    refine ⟨hBasePaths,?_⟩
    intro e₁ e₂ e c₁ c₂ hk hLinearNoise
    have hFixBase (e : K) : ∀ᵐ w ∂P, sample e 0 w = sample base 0 w := by
      have he := hFix e 0 zero.2
      have hb := hFix base 0 zero.2
      rw [hGCommon e] at he
      rw [hGCommon base] at hb
      filter_upwards [he,hb,hBasePaths e] with w hw hwbase hp
      calc
        _ = (fun i => Z e 0 w (b i)) := hw.symm
        _ = (fun i => Z base 0 w (b i)) := congrArg (fun Z : C(I,ℝ) => fun i => Z (b i)) hp
        _ = _ := hwbase
    have hSeed (e : K) : ∀ᵐ w ∂P, ∀ i, input i (e,zero) w = input i (base,zero) w := by
      filter_upwards [hFixBase e,hBaseNoise e,hRestore e false,hRestore base false] with w hS hN hRe hRb
      intro i
      have hRe' := hRe i
      have hRb' := hRb i
      have hh : height e false = height base false := hUbase e
      rw [hh,hN,← hRb'] at hRe'
      have hRes := add_right_cancel hRe'
      have hStart : start i.val (history i (e,zero) w) = start i.val (history i (base,zero) w) := by
        apply hStartCongr
        · exact (hξ₀ e w).trans (hξ₀ base w).symm
        · funext j
          exact congrArg (fun g : Fin (n+1) → ℝ => g ⟨j.val,j.isLt.trans i.isLt⟩) hS
      change ContinuousMap.const _ (start i.val (history i (e,zero) w))+residual i e false w =
        ContinuousMap.const _ (start i.val (history i (base,zero) w))+residual i base false w
      rw [hStart,hRes]
    let baseX := fun i w z => localPath i (base,zero) w (0,z)
    have hBaseEq (i : Fin (n+1)) (w : A × Ω) (z : ℝ) (r : Icc (0 : ℝ) (elapsed i)) :
        baseX i w z r = input i (base,zero) w r+
          z*((∫ s in (0 : ℝ)..r.val,u base (shift i (clamp i s))*q w.1 (shift i (clamp i s)))/Real.sqrt (A' i w))-
          ∫ s in (0 : ℝ)..r.val,(u base (shift i (clamp i s)))^2*V w.1 (shift i (clamp i s))*
            drift (baseX i w z (clamp i s)) := by
      have h := hPathEq i (base,zero) w 0 z r
      simpa only [hZero,zero_smul,zero_mul,add_zero,baseX] using h
    have hComb : ∀ᵐ w ∂P, ∀ i,
        (k e).comp (shift i) = c₁ • (k e₁).comp (shift i)+c₂ • (k e₂).comp (shift i) ∧
        noise i (e,zero) w = c₁ • noise i (e₁,zero) w+c₂ • noise i (e₂,zero) w := by
      filter_upwards [hLinearNoise,hRestore e true,hRestore e₁ true,hRestore e₂ true] with w hN hR hR₁ hR₂
      intro i
      let cMap := (shift i).compCLM ℝ ℝ
      have hk' : (k e).comp (shift i) = c₁ • (k e₁).comp (shift i)+c₂ • (k e₂).comp (shift i) := by
        change cMap (k e) = c₁ • cMap (k e₁)+c₂ • cMap (k e₂)
        rw [hk,map_add,map_smul,map_smul]
      refine ⟨hk',?_⟩
      have hN' : restrict i (noisePath e true w) =
          c₁ • restrict i (noisePath e₁ true w)+c₂ • restrict i (noisePath e₂ true w) := by
        rw [hN]
        exact varianceClock_restricted_centering_linear_combination (a' i) (b' i) _ _ c₁ c₂
      exact varianceClock_residual_cell_noise_linear_combination (sub_nonneg.mpr (hab' i).le)
        ((q w.1).comp (shift i)) (R w i) _ _ _ _ _ _ _ _ _ c₁ c₂ hk' hN' (hR i) (hR₁ i) (hR₂ i)
    exact ae_varianceClock_grid_first_score_linear_combination P elapsed (fun i => sub_nonneg.mpr (hab' i).le)
      (fun i (_ : A × Ω) => (u base).comp (shift i)) (fun i w => (q w.1).comp (shift i))
      (fun i w => (V w.1).comp (shift i)) (fun i w => input i (base,zero) w) baseX (fun i w => R w i)
      (fun i e _ => (k e).comp (shift i)) (fun i e w => noise i (e,zero) w)
      (fun i e w t z => F e t (ξ e w) i.val (history i (e,zero) w).2 z)
      (fun i e w t z => jac e t (ξ e w) i.val (history i (e,zero) w).2 z)
      χ hd (fun z => (hSign z).1) (fun i w t => hV w.1 (shift i t)) hL hB₀ hLip (fun z => (hDrv z).1)
      e₁ e₂ e c₁ c₂ (fun e => hχ e 0 zero.2) (fun i e w t z => (hJac e t (ξ e w) i.val (history i (e,zero) w).2 z).1)
      (ae_of_all _ (fun w i z r => hBaseEq i w z r)) (fun e => by
        filter_upwards [hSeed e] with w hS
        intro i
        refine ⟨localPath i (e,zero) w,hPathC e i.val (history i (e,zero) w),fun t z r => ?_,
          fun t z => (hTerminal e t (ξ e w) i.val (history i (e,zero) w).2 z).1⟩
        have hh := hPathEq i (e,zero) w t z r
        simpa only [hS i,hUbase e,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.comp_apply] using hh)
      hComb

/-- A family of actual affine variance-clock paths has a uniform
quadratic Borel price remainder. All directions use the same Gaussian
reserves from the reference integrals. -/
theorem abs_actual_varianceClock_fixing_price_taylor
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
    (hPay₀ : 0 ≤ B) (hPayB : ∀ y, |payoff y| ≤ B) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let P := ν.prod μ
    let height := fun e (j : Bool) => if j then k e else u e
    let driftHeight := fun e θ => u e+θ • k e
    let noisePath := fun e j (w : A × Ω) => N e j w + corr e j w.1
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
        ∫ s in (0 : ℝ)..t.val,(driftHeight e θ (projIcc 0 d.T hT.le s))^2*V w.1 (projIcc 0 d.T hT.le s)*
          drift (Z e θ w (projIcc 0 d.T hT.le s))) →
    (∀ e j, d.IsFiniteEnergyItoIntegral hT.le P 𝒢 Wp
      (fun s w => f e j (cl s) w.1) (fun t w => N e j w t)) →
    (∀ e j, Martingale (fun t w => N e j w t) 𝒢 P) →
    ∀ J : K → (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A × Ω → ℝ,
    (∀ e i t, Measurable (J e i t)) → (∀ e i, ∀ᵐ w ∂P, Continuous (J e i · w)) →
    (∀ e i, d.IsFiniteEnergyItoIntegral hT.le P 𝒢 Wp (fun s w => integrand e i (cl s) w.1) (J e i)) →
    (∀ e i, Martingale (J e i) 𝒢 P) →
    (∀ e e' i, J e (.inr i) = J e' (.inr i)) →
    let value := fun e θ w => payoff (w.1,fun i => Z e θ w (b i))
    ∃ (score : K → A × Ω → ℝ), ∃ L₁ ≥ 0, ∃ M₂ ≥ 0, ∀ e,
      Integrable (score e) P ∧ (∫ w,|score e w| ∂P) ≤ L₁*κ e ∧
      |(∫ w,value e 1 w ∂P)-(∫ w,value e 0 w ∂P)-(∫ w,value e 0 w*score e w ∂P)|
        ≤ B*M₂*(κ e)^2/2 := by
  intro I cl P height driftHeight noisePath 𝒢 Wp f φ ψ integrand clock κ centered hMass hInv
    hOccV hOccQ hMean hV₂ hNoiseM hNoiseB hFlow hN hNM J hJm hJc hJ hJM hCommon value
  obtain ⟨score,L₁,hL₁,M₂,hM₂,hRem,_⟩ :=
    abs_actual_varianceClock_fixing_price_taylor_and_score_linearity d hT ν μ ℱ W hW hQ hWg hWc
      n a b hab hAdj hCells q V hqM hVM hq hV u k N corr hCorr Z z₀ hz₀ hStart hd
      hL hK₂ hB₀ hC hlo hSign hLip hLip' hDrv hK₃ hv hCnoise hu hu₁ hDamp hPay hPay₀ hPayB
      hMass hInv hOccV hOccQ hMean hV₂ hNoiseM hNoiseB hFlow hN hNM J hJm hJc hJ hJM hCommon
  exact ⟨score,L₁,hL₁,M₂,hM₂,hRem⟩

end DufetelleMath.MathematicalFinance
