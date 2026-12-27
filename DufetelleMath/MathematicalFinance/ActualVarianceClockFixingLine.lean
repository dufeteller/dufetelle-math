/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SmoothGlobalLampertiFixings
import DufetelleMath.MathematicalFinance.VarianceClockSmoothHeightLine
import DufetelleMath.MathematicalFinance.FactorVarianceClockCellReserves

/-! Common reserves and smooth terminal transports for actual affine height lines. -/

open Filter LSV MeasureTheory ProbabilityTheory Set DufetelleMath.Probability
open scoped ContDiff ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace DufetelleMath.MathematicalFinance

/-- The actual smooth conditional fixing paths retain the normalized
reference integrals and both bases of the centered cell noise. -/
theorem exists_actual_varianceClock_smooth_fixing_cell_paths
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t w => (W t w)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ w, Continuous (W · w))
    (n : ℕ) (a b : Fin (n+1) → Icc (0 : ℝ) d.T) (hab : ∀ k, a k < b k)
    (hAdj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q V : A → C(Icc (0 : ℝ) d.T,ℝ))
    (hqM : Measurable q) (hVM : Measurable V) (hq : ∀ e s, 0 ≤ q e s) (hV : ∀ e s, 0 ≤ V e s)
    (u k : C(Icc (0 : ℝ) d.T,ℝ)) (N : Bool → A × Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (corr : Bool → A → C(Icc (0 : ℝ) d.T,ℝ)) (hCorr : ∀ j, Measurable (corr j))
    (Z : ℝ → A × Ω → C(Icc (0 : ℝ) d.T,ℝ)) (z₀ : A → ℝ) (hz₀ : Measurable z₀)
    (hStart : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂ν.prod μ, Z θ w (a 0) = z₀ w.1)
    {drift : ℝ → ℝ} (hd : ContDiff ℝ 3 drift)
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hSign : ∀ z, 0 ≤ deriv drift z ∧ deriv drift z ≤ S)
    (hLip : ∀ x y, |drift x-drift y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |deriv drift x-deriv drift y| ≤ K*|x-y|)
    (hBound : ∀ x, |drift x| ≤ B)
    (hu : ∀ s, lo ≤ u s ∧ u s ≤ hi) (hu₁ : ∀ s, lo ≤ u s+k s ∧ u s+k s ≤ hi)
    (hDamp : ∀ e s, (hi+lo/2)^2*V e s*S ≤ C*q e s) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let height := fun j : Bool => if j then k else u
    let H := fun θ => u+θ • k
    let Apath := fun θ (w : A × Ω) => N false w+θ • N true w+corr false w.1+θ • corr true w.1
    let 𝒢 := revealedFactorFiltration (A := A) ℱ
    let Wp := fun t (w : A × Ω) => W t w.2
    let f := fun j t (e : A) => height j t*Real.sqrt (q e t)
    let φ := fun j t e => (Ioc (a j) (b j)).indicator (fun s => Real.sqrt (q e s)) t
    let ψ := fun j i t e => (Ioc (a i) (b i)).indicator (fun s => f j s e) t
    let F : (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A → ℝ := Sum.elim (fun i => ψ i.1 i.2) φ
    (∀ e i, 0 < ∫ s in Ioc (a i).val (b i).val,q e (cl s)) →
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂ν.prod μ, ∀ t, Z θ w t = z₀ w.1+Apath θ w t-
      ∫ s in (0 : ℝ)..t.val, (H θ (projIcc 0 d.T hT.le s))^2*V w.1 (projIcc 0 d.T hT.le s)*
        drift (Z θ w (projIcc 0 d.T hT.le s))) →
    (∀ j, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s w => f j (cl s) w.1) (fun t w => N j w t)) →
    (∀ j, Martingale (fun t w => N j w t) 𝒢 (ν.prod μ)) →
    ∀ J : (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A × Ω → ℝ,
      (∀ i t, Measurable (J i t)) → (∀ i, ∀ᵐ w ∂ν.prod μ, Continuous (J i · w)) →
      (∀ i, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
        (fun s w => F i (cl s) w.1) (J i)) →
      (∀ i, Martingale (J i) 𝒢 (ν.prod μ)) →
    let E := A × (Bool × Fin (n+1) → C(I,ℝ))
    let index := fun j => Fin.ofNat (n+1) j
    let elapsed := fun j => (b (index j)).val-(a (index j)).val
    let shift := fun j => varianceClockCellShift (a (index j)) (b (index j))
    let cellClamp := fun j => projIcc 0 (elapsed j) (sub_nonneg.mpr (hab (index j)).le)
    let weight := fun (j : ℕ) (θ : ℝ) (e : A) (s : ℝ) =>
      (H θ (shift j (cellClamp j s)))^2*V e (shift j (cellClamp j s))
    let mass := fun (j : ℕ) (e : A) => ∫ s in (0 : ℝ)..elapsed j,q e (shift j (cellClamp j s))
    let clock := fun (e : A) (i : Fin (n+1)) => ∫ s in Ioc (a i).val (b i).val,q e (cl s)
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    let start : (j : ℕ) → E × (Fin j → ℝ) → ℝ
      | 0,x => z₀ x.1.1
      | j+1,x => x.2 (Fin.last j)
    let residual := fun (j : Bool) (x : E) (i : Fin (n+1)) => x.2 (j,i)+corr j x.1-ContinuousMap.const I (corr j x.1 (a i))
    ∃ (ξ : A × Ω → E) (G : A × Ω → Fin (n+1) → ℝ)
      (Terminal : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
      (jac : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
      (χ : ℝ → ℝ) (path : (j : ℕ) → ℝ → E × (Fin j → ℝ) → ℝ → C(Icc (0 : ℝ) (elapsed j),ℝ)),
      Measurable ξ ∧ (∀ w, (ξ w).1 = w.1) ∧ Measurable G ∧ IndepFun ξ G (ν.prod μ) ∧
      (ν.prod μ).map G = Measure.pi (fun _ => gaussianReal 0 1) ∧
      (∀ w i, G w i = J (.inr i) tT w/Real.sqrt (clock w.1 i)) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, χ =ᶠ[𝓝 θ] id) ∧
      (∀ θ s, lo/2 ≤ H (χ θ) s ∧ H (χ θ) s ≤ hi+lo/2) ∧
      (∀ (j : ℕ) θ (x : E × (Fin j → ℝ)) g t, path j θ x g t = start j x + residual false x.1 (index j) (shift j t) +
        χ θ*residual true x.1 (index j) (shift j t) +
        g*((∫ s in (0 : ℝ)..t.val,H (χ θ) (shift j (cellClamp j s))*q x.1.1 (shift j (cellClamp j s)))/
          Real.sqrt (mass j x.1.1)) -
        ∫ s in (0 : ℝ)..t.val,weight j (χ θ) x.1.1 s * drift (path j θ x g (cellClamp j s))) ∧
      (∀ (j : ℕ) (x : E × (Fin j → ℝ)), ContDiff ℝ 3 (fun z : ℝ × ℝ => path j z.1 x z.2)) ∧
      (∀ θ e j x g,
        Terminal θ e j x g = path j θ (e,x) g ⟨elapsed j,sub_nonneg.mpr (hab (index j)).le,le_rfl⟩ ∧
        (lo/2)*Real.sqrt (mass j e.1)/(1+C*mass j e.1) ≤ jac θ e j x g) ∧
      (∀ᵐ w ∂ν.prod μ, ∀ j i t, t ∈ Icc (a i) (b i) →
        N j w t-N j w (a i) + (corr j w.1 t-corr j w.1 (a i)) = residual j (ξ w) i t +
          G w i*((∫ s in Ioc (a i).val (min t.val (b i).val),height j (cl s)*q w.1 (cl s))/
            Real.sqrt (clock w.1 i))) ∧
      (∀ θ e j x g, HasDerivAt (Terminal θ e j x) (jac θ e j x g) g ∧ 0 < jac θ e j x g) ∧
      (∀ j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ => Terminal z.1.1 z.1.2.1 j z.1.2.2 z.2)) ∧
      (∀ e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => Terminal z.1 e j x z.2)) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, (fun w i => Z θ w (b i)) =ᵐ[ν.prod μ]
        fun w => gaussianTerminalFixings (Terminal θ (ξ w)) (n+1) (G w)) := by
  intro I cl height H Apath 𝒢 Wp f φ ψ F hClockPos hFlow hN hNM J hJm hJc hJ hJM E index elapsed shift cellClamp weight mass clock tT start baseResidual
  obtain ⟨χ,hχ,hχId,hχBand⟩ := exists_smooth_varianceClock_height_line u k hlo hu hu₁
  have hχEq (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : χ θ = θ :=
    (hχId θ hθ).eq_of_nhds
  let U := fun θ => H (χ θ)
  have hUC : ContDiff ℝ 3 U := contDiff_const.add ((hχ.of_le (by simp)).smul contDiff_const)
  obtain ⟨G,R,hG,hR,hReserve,hLaw,hInd,hNoise⟩ := exists_actual_varianceClock_cell_noise_family_decomposition_of_positive_clock
    d hT ν μ ℱ W hW hQ hWg hWc a b hCells q hqM hq height N hClockPos hN hNM J hJm hJc hJ hJM
  let ξ := fun w => (w.1,R w)
  let residual := fun θ (e : E) i => e.2 (false,i)+χ θ • e.2 (true,i)+
    corr false e.1+χ θ • corr true e.1-
    ContinuousMap.const I (corr false e.1 (a i)+χ θ*corr true e.1 (a i))
  have hm (i : Fin (n+1)) : Measurable (fun p : ℝ × E => residual p.1 p.2 i) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    let c (j : Bool) (s : I) := fun p : ℝ × E => corr j p.2.1 s
    let r (j : Bool) := fun p : ℝ × E => p.2.2 (j,i) s
    have hc (j : Bool) (s : I) : Measurable (c j s) :=
      (ContinuousMap.measurable_eval s).comp ((hCorr j).comp (measurable_fst.comp measurable_snd))
    have hr (j : Bool) : Measurable (r j) := (ContinuousMap.measurable_eval s).comp
      ((measurable_pi_apply (j,i)).comp (measurable_snd.comp measurable_snd))
    have ht : Measurable (fun p : ℝ × E => χ p.1) := hχ.continuous.measurable.comp measurable_fst
    exact (((hr false).add (ht.mul (hr true))).add (hc false s)).add (ht.mul (hc true s)) |>.sub
      ((hc false (a i)).add (ht.mul (hc true (a i))))
  have hRC (e : E) (i : Fin (n+1)) : ContDiff ℝ 3 (fun θ => residual θ e i) := by
    have hχ₃ : ContDiff ℝ 3 χ := hχ.of_le (by simp)
    have hConst : ContDiff ℝ 3 (fun θ => ContinuousMap.const I
        (corr false e.1 (a i)+χ θ*corr true e.1 (a i))) := by
      let L := (ContinuousLinearMap.const ℝ I : ℝ →L[ℝ] C(I,ℝ))
      change ContDiff ℝ 3 (L ∘ fun θ => corr false e.1 (a i)+χ θ*corr true e.1 (a i))
      exact L.contDiff.comp (contDiff_const.add (hχ₃.mul contDiff_const))
    exact (((contDiff_const.add (hχ₃.smul contDiff_const)).add contDiff_const).add
      (hχ₃.smul contDiff_const)).sub hConst
  have hS : 0 ≤ S := (hSign 0).1.trans (hSign 0).2
  have hDamp' (θ : ℝ) (e : E) (s : I) : (U θ s)^2*V e.1 s*S ≤ C*q e.1 s := by
    have hBand := hχBand θ s
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hV e.1 s)) hS).trans (hDamp e.1 s)
    exact pow_le_pow_left₀ ((by positivity : 0 ≤ lo/2).trans hBand.1) hBand.2 2
  have hFlow' (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ∀ᵐ w ∂ν.prod μ, ∀ t,
      Z θ w t = z₀ (ξ w).1+Apath θ w t-
        ∫ s in (0 : ℝ)..t.val,(U θ (projIcc 0 d.T hT.le s))^2*V (ξ w).1 (projIcc 0 d.T hT.le s)*
          drift (Z θ w (projIcc 0 d.T hT.le s)) := by
    simpa only [U,hχEq θ hθ,ξ] using hFlow θ hθ
  have hClock (e : E) (i : Fin (n+1)) : 0 < ∫ s in Ioc (a i).val (b i).val,q e.1 (cl s) :=
    hClockPos e.1 i
  have hFamily := exists_smooth_global_lamperti_fixing_cell_paths (ν.prod μ) hT.le n ξ G a b hab hAdj
    Z Apath residual hm hRC (z₀ ∘ Prod.fst) (hz₀.comp measurable_fst) hStart
    U (q ∘ Prod.fst) (V ∘ Prod.fst) hUC (hqM.comp measurable_fst) (hVM.comp measurable_fst) hd
    hL hK hB hC (by positivity : 0 < lo/2) (by linarith only [hlo,(hu (a 0)).1,(hu (a 0)).2] : lo/2 ≤ hi+lo/2)
    hSign hLip hLip' hBound hχBand (fun e s => hq e.1 s) (fun e s => hV e.1 s)
    hDamp' hFlow' hClock
  obtain ⟨Terminal,jac,path,hPath,hPathC,hTerminal,hJac,hmF,hCF,hFix⟩ := hFamily (by
    intro θ hθ
    filter_upwards [hNoise] with w hw
    intro i t
    let s := varianceClockCellShift (a i) (b i) t
    have ha' : a i ≤ s := by change (a i).val ≤ (a i).val+t.val; linarith [t.2.1]
    have hb' : s ≤ b i := by change (a i).val+t.val ≤ (b i).val; linarith [t.2.2]
    let σ := volume.restrict (Ioc (a i).val (min s.val (b i).val))
    let M := ∫ r in Ioc (a i).val (b i).val,q w.1 (cl r)
    let f₀ := fun r => u (cl r)*q w.1 (cl r)
    let f₁ := fun r => k (cl r)*q w.1 (cl r)
    have h₀ : Integrable f₀ σ := ((u.continuous.comp cl.continuous).mul ((q w.1).continuous.comp cl.continuous)).integrableOn_Ioc
    have h₁ : Integrable f₁ σ := ((k.continuous.comp cl.continuous).mul ((q w.1).continuous.comp cl.continuous)).integrableOn_Ioc
    have hLoad : (∫ r,U θ (cl r)*q w.1 (cl r) ∂σ) = (∫ r,f₀ r ∂σ)+θ*(∫ r,f₁ r ∂σ) := by
      rw [← integral_const_mul θ f₁,← integral_add h₀ (h₁.const_mul θ)]
      apply integral_congr_ae
      exact ae_of_all _ (fun r => by simp only [U,H,hχEq θ hθ,ContinuousMap.add_apply,
        ContinuousMap.smul_apply,smul_eq_mul,f₀,f₁]; ring)
    have h₀' := hw false i s ⟨ha',hb'⟩
    have h₁' := hw true i s ⟨ha',hb'⟩
    change N false w s-N false w (a i) = R w (false,i) s+G w i*((∫ r,f₀ r ∂σ)/Real.sqrt M) at h₀'
    change N true w s-N true w (a i) = R w (true,i) s+G w i*((∫ r,f₁ r ∂σ)/Real.sqrt M) at h₁'
    change Apath θ w s-Apath θ w (a i) = residual θ (ξ w) i s+G w i*((∫ r,U θ (cl r)*q w.1 (cl r) ∂σ)/Real.sqrt M)
    rw [hLoad]
    simp only [residual,ξ,hχEq θ hθ,Apath,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      smul_eq_mul,ContinuousMap.sub_apply,ContinuousMap.const_apply]
    rw [show N false w s = N false w (a i)+(N false w s-N false w (a i)) by ring,h₀',
      show N true w s = N true w (a i)+(N true w s-N true w (a i)) by ring,h₁']
    ring)
  refine ⟨ξ,G,Terminal,jac,χ,path,measurable_fst.prodMk hR,fun _ => rfl,hG,hInd.symm,hLaw,hReserve,
    hχId,hχBand,?_,hPathC,fun θ e j x g => ⟨(hTerminal θ e j x g).1,(hTerminal θ e j x g).2.1⟩,
    ?_,hJac,hmF,hCF,hFix⟩
  · intro j θ x g t
    have he : residual θ x.1 (index j) (shift j t) =
        baseResidual false x.1 (index j) (shift j t) + χ θ*baseResidual true x.1 (index j) (shift j t) := by
      simp only [residual,baseResidual,ContinuousMap.add_apply,ContinuousMap.smul_apply,
        smul_eq_mul,ContinuousMap.sub_apply,ContinuousMap.const_apply]
      ring
    rw [add_assoc (start j x) (baseResidual false x.1 (index j) (shift j t)),← he]
    exact hPath j θ x g t
  · filter_upwards [hNoise] with w hw
    intro j i t ht
    rw [hw j i t ht]
    simp only [baseResidual,ξ,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply]
    ring

/-- The physical fixing family on an affine height line uses the same
Gaussian reserve vector and the two basis residuals from the actual
Itô integrals. The smooth extension only supplies the terminal maps
outside the physical segment. -/
theorem exists_actual_varianceClock_smooth_fixing_line
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t w => (W t w)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ w, Continuous (W · w))
    (n : ℕ) (a b : Fin (n+1) → Icc (0 : ℝ) d.T) (hab : ∀ k, a k < b k)
    (hAdj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q V : A → C(Icc (0 : ℝ) d.T,ℝ))
    (hqM : Measurable q) (hVM : Measurable V) (hq : ∀ e s, 0 ≤ q e s) (hV : ∀ e s, 0 ≤ V e s)
    (u k : C(Icc (0 : ℝ) d.T,ℝ)) (N : Bool → A × Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (corr : Bool → A → C(Icc (0 : ℝ) d.T,ℝ)) (hCorr : ∀ j, Measurable (corr j))
    (Z : ℝ → A × Ω → C(Icc (0 : ℝ) d.T,ℝ)) (z₀ : A → ℝ) (hz₀ : Measurable z₀)
    (hStart : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂ν.prod μ, Z θ w (a 0) = z₀ w.1)
    {drift : ℝ → ℝ} (hd : ContDiff ℝ 3 drift)
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hSign : ∀ z, 0 ≤ deriv drift z ∧ deriv drift z ≤ S)
    (hLip : ∀ x y, |drift x-drift y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |deriv drift x-deriv drift y| ≤ K*|x-y|)
    (hBound : ∀ x, |drift x| ≤ B)
    (hu : ∀ s, lo ≤ u s ∧ u s ≤ hi) (hu₁ : ∀ s, lo ≤ u s+k s ∧ u s+k s ≤ hi)
    (hDamp : ∀ e s, (hi+lo/2)^2*V e s*S ≤ C*q e s) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let height := fun j : Bool => if j then k else u
    let H := fun θ => u+θ • k
    let Apath := fun θ (w : A × Ω) => N false w+θ • N true w+corr false w.1+θ • corr true w.1
    let 𝒢 := revealedFactorFiltration (A := A) ℱ
    let Wp := fun t (w : A × Ω) => W t w.2
    let f := fun j t (e : A) => height j t*Real.sqrt (q e t)
    let φ := fun j t e => (Ioc (a j) (b j)).indicator (fun s => Real.sqrt (q e s)) t
    let ψ := fun j i t e => (Ioc (a i) (b i)).indicator (fun s => f j s e) t
    let F : (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A → ℝ := Sum.elim (fun i => ψ i.1 i.2) φ
    (∀ e i, 0 < ∫ s in Ioc (a i).val (b i).val,q e (cl s)) →
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂ν.prod μ, ∀ t, Z θ w t = z₀ w.1+Apath θ w t-
      ∫ s in (0 : ℝ)..t.val, (H θ (projIcc 0 d.T hT.le s))^2*V w.1 (projIcc 0 d.T hT.le s)*
        drift (Z θ w (projIcc 0 d.T hT.le s))) →
    (∀ j, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s w => f j (cl s) w.1) (fun t w => N j w t)) →
    (∀ j, Martingale (fun t w => N j w t) 𝒢 (ν.prod μ)) →
    ∀ J : (Bool × Fin (n+1) ⊕ Fin (n+1)) → I → A × Ω → ℝ,
      (∀ i t, Measurable (J i t)) → (∀ i, ∀ᵐ w ∂ν.prod μ, Continuous (J i · w)) →
      (∀ i, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
        (fun s w => F i (cl s) w.1) (J i)) →
      (∀ i, Martingale (J i) 𝒢 (ν.prod μ)) →
    let E := A × (Bool × Fin (n+1) → C(I,ℝ))
    ∃ (ξ : A × Ω → E) (G : A × Ω → Fin (n+1) → ℝ)
      (Terminal : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
      (jac : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ),
      Measurable ξ ∧ (∀ w, (ξ w).1 = w.1) ∧ Measurable G ∧ IndepFun ξ G (ν.prod μ) ∧
      (ν.prod μ).map G = Measure.pi (fun _ => gaussianReal 0 1) ∧
      (∀ θ e j x g, HasDerivAt (Terminal θ e j x) (jac θ e j x g) g ∧ 0 < jac θ e j x g) ∧
      (∀ j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ => Terminal z.1.1 z.1.2.1 j z.1.2.2 z.2)) ∧
      (∀ e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => Terminal z.1 e j x z.2)) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, (fun w i => Z θ w (b i)) =ᵐ[ν.prod μ]
        fun w => gaussianTerminalFixings (Terminal θ (ξ w)) (n+1) (G w)) := by
  intro I cl height H Apath 𝒢 Wp f φ ψ F hClockPos hFlow hN hNM J hJm hJc hJ hJM E
  obtain ⟨ξ,G,Terminal,jac,_,_,hξ,hξBase,hG,hInd,hLaw,_,_,_,_,_,_,_,hJac,hmF,hCF,hFix⟩ :=
    exists_actual_varianceClock_smooth_fixing_cell_paths d hT ν μ ℱ W hW hQ hWg hWc n a b hab hAdj
      hCells q V hqM hVM hq hV u k N corr hCorr Z z₀ hz₀ hStart hd hL hK hB hC hlo hSign hLip
      hLip' hBound hu hu₁ hDamp hClockPos hFlow hN hNM J hJm hJc hJ hJM
  exact ⟨ξ,G,Terminal,jac,hξ,hξBase,hG,hInd,hLaw,hJac,hmF,hCF,hFix⟩

end DufetelleMath.MathematicalFinance
