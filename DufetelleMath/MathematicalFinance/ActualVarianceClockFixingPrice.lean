import DufetelleMath.MathematicalFinance.ReservedVarianceClockFixingPrice
import DufetelleMath.MathematicalFinance.ActualVarianceClockFixingLine

/-! Uniform Borel price remainders for actual variance-clock fixing families. -/

open Filter LSV MeasureTheory ProbabilityTheory Set DufetelleMath.Probability
open scoped BigOperators ContDiff ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 6200000

namespace DufetelleMath.MathematicalFinance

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
  have hNoise' (i : Fin (n+1)) (e : K × T) : ∀ᵐ w ∂P,
      let impulse := (Real.sqrt (A' i w))⁻¹ • timePrimitiveContinuousMap
        (sub_nonneg.mpr (hab' i).le) (((q w.1).comp (shift i))*((k e.1).comp (shift i)))
      noise i e w+R w i • impulse =
        (centered (index i.val) e.1 w).comp (shift i) := by
    filter_upwards [hDecomp e.1] with w hw
    apply varianceClock_cell_noise_eq_restricted_centered hT.le (a' i) (b' i) (hab' i).le (k e.1) (q w.1)
      (noisePath e.1 true w) (res e.1 true (ξ e.1 w) (index i.val)) (R w i)
    intro t ht
    have he := hw true (index i.val) t ht
    have hRes : G e.1 w (index i.val) = R w i := by rw [hGCommon,hIndex]
    rw [hRes] at he
    rw [show noisePath e.1 true w t-noisePath e.1 true w (a' i) =
      N e.1 true w t-N e.1 true w (a' i)+(corr e.1 true w.1 t-corr e.1 true w.1 (a' i)) by
        simp only [noisePath,ContinuousMap.add_apply]
        ring]
    exact he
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
    refine ae_of_all _ (fun w => ?_)
    let x := history i e w
    let X := fun z : ℝ × ℝ => path e.1 i.val z.1 x z.2
    refine ⟨X,hPathC e.1 i.val x,fun t z r => ?_,fun t z => (hTerminal e.1 t x.1 i.val x.2 z).1⟩
    convert hPath e.1 i.val t x z r using 2 <;>
      simp only [X,input,noise,ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.comp_apply,
        x,history,res,start,shift,clamp,elapsed,a',b',index,hξ₀,A',I]
    rfl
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
  refine ⟨score,L₁,hL₁,M₂,hM₂,fun e => ?_⟩
  have hVal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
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

end DufetelleMath.MathematicalFinance
