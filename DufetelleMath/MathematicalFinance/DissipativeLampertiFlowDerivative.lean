/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiLinearVariation

/-! Fréchet derivatives of the deterministic dissipative Lamperti flow. -/

open Set Filter MeasureTheory
open scoped Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- For a bounded smooth dissipative profile, the solution map is
Fréchet differentiable within the set of nonnegative weights. Its
derivative is the causal solution of the linearized equation and
the remainder is bounded quadratically in the input increments. -/
theorem exists_dissipativeLamperti_frechetVariation {T : ℝ} (hT : 0 ≤ T)
    {a a' : ℝ → ℝ} (hD : ∀ x, HasDerivAt a (a' x) x)
    (hCa' : Continuous a') (hSign : ∀ x, 0 ≤ a' x) {L K B : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B) :
    let P := C(Icc (0 : ℝ) T, ℝ)
    let S : Set (P × P) := {p | ∀ t, 0 ≤ p.2 t}
    let c₀ := 2*(1+T*B)
    ∃ flow : P × P → P,
      (∀ p ∈ S, ∀ t, flow p t = p.1 t-∫ r in (0 : ℝ)..(t : ℝ),
        let s := projIcc 0 T hT r
        p.2 s*a (flow p s)) ∧
      (∀ p ∈ S, ∀ q ∈ S, ‖flow q-flow p‖ ≤ c₀*‖q-p‖) ∧
      ∀ p ∈ S, ∃ D : P × P →L[ℝ] P, HasFDerivWithinAt flow D S p ∧
        (∀ k t, D k t = k.1 t-∫ r in (0 : ℝ)..(t : ℝ),
          let s := projIcc 0 T hT r
          p.2 s*a' (flow p s)*D k s+k.2 s*a (flow p s)) ∧
        ‖D‖ ≤ c₀ ∧
        ∀ q ∈ S, ‖flow q-flow p-D (q-p)‖ ≤
          (2*T*(‖p.2‖*K*c₀^2/2+L*c₀))*‖q-p‖^2 := by
  intro P S c₀
  have ha : Continuous a := continuous_iff_continuousAt.mpr (fun z => (hD z).continuousAt)
  obtain ⟨solve,_,heq,hComp,_⟩ :=
    exists_dissipativeLampertiFlow_continuous hT hD hCa' hSign hL hB hLip hBound
  let weight (c : P) : {d : P // ∀ t, 0 ≤ d t} :=
    ⟨⟨fun t => max (c t) 0,c.continuous.max continuous_const⟩,fun t => le_max_right _ _⟩
  let flow : P × P → P := fun p => solve (p.1,weight p.2)
  have hWeight (p : P × P) (hp : p ∈ S) : (weight p.2).1 = p.2 := by
    ext t
    change max (p.2 t) 0 = p.2 t
    exact max_eq_left (hp t)
  have hFlow (p : P × P) (hp : p ∈ S) (t : Icc (0 : ℝ) T) :
      flow p t = p.1 t-∫ r in (0 : ℝ)..(t : ℝ),
        p.2 (projIcc 0 T hT r)*a (flow p (projIcc 0 T hT r)) := by
    exact (heq (p.1,weight p.2) t).trans (by rw [hWeight p hp])
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hCmp (p : P × P) (hp : p ∈ S) (q : P × P) (hq : q ∈ S) :
      ‖flow q-flow p‖ ≤ c₀*‖q-p‖ := by
    have h := hComp (q.1,weight q.2) (p.1,weight p.2)
    change ‖flow q-flow p‖ ≤ 2*(‖q.1-p.1‖+T*B*‖(weight q.2).1-(weight p.2).1‖) at h
    rw [hWeight p hp,hWeight q hq] at h
    refine h.trans ?_
    have h1 : ‖q.1-p.1‖ ≤ ‖q-p‖ := norm_fst_le (q-p)
    have h2 : ‖q.2-p.2‖ ≤ ‖q-p‖ := norm_snd_le (q-p)
    calc
      _ ≤ 2*(‖q-p‖+T*B*‖q-p‖) := by gcongr
      _ = _ := by dsimp only [c₀]; ring
  refine ⟨flow,hFlow,hCmp,fun p hp => ?_⟩
  obtain ⟨D,hEqD,hDNorm⟩ := exists_dissipativeLamperti_linearVariation hT (flow p) p.2
    ha hCa' hSign hp hB hBound
  have hDN : ‖D‖ ≤ c₀ := by
    apply D.opNorm_le_bound hc₀
    intro k
    have h1 : ‖k.1‖ ≤ ‖k‖ := norm_fst_le k
    have h2 : ‖k.2‖ ≤ ‖k‖ := norm_snd_le k
    calc
      _ ≤ 2*(‖k.1‖+T*B*‖k.2‖) := hDNorm k
      _ ≤ 2*(‖k‖+T*B*‖k‖) := by gcongr
      _ = _ := by dsimp only [c₀]; ring
  have hRem (q : P × P) (hq : q ∈ S) : ‖flow q-flow p-D (q-p)‖ ≤
      (2*T*(‖p.2‖*K*c₀^2/2+L*c₀))*‖q-p‖^2 := by
    let i := fun r => projIcc 0 T hT r
    let d := ‖q-p‖
    let M := ‖p.2‖*K*(c₀*d)^2/2+d*L*(c₀*d)
    have hd : 0 ≤ d := norm_nonneg _
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hM_eq : 2*T*M = (2*T*(‖p.2‖*K*c₀^2/2+L*c₀))*‖q-p‖^2 := by dsimp only [M,d]; ring
    rw [← hM_eq]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    let ext := fun (f : P) r => f (i r)
    have hc (f : P) : Continuous (ext f) := f.continuous.comp continuous_projIcc
    have hFlowExt (o : P × P) (ho : o ∈ S) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
        ext (flow o) s = ext o.1 s-∫ r in (0 : ℝ)..s, ext o.2 r*a (ext (flow o) r) := by
      have hh : (i s).val = s := by
        dsimp only [i]
        rw [projIcc_of_mem hT ⟨hs.1,hs.2.trans t.2.2⟩]
      have he := hFlow o ho (i s)
      change ext (flow o) s = ext o.1 s-∫ r in (0 : ℝ)..(i s).val,
        ext o.2 r*a (ext (flow o) r) at he
      rwa [hh] at he
    have hDExt (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
        ext (D (q-p)) s = ext q.1 s-ext p.1 s-∫ r in (0 : ℝ)..s,
          ext p.2 r*a' (ext (flow p) r)*ext (D (q-p)) r+
            (ext q.2 r-ext p.2 r)*a (ext (flow p) r) := by
      have hh : (i s).val = s := by
        dsimp only [i]
        rw [projIcc_of_mem hT ⟨hs.1,hs.2.trans t.2.2⟩]
      change ext (D (q-p)) s = ext (q-p).1 s-∫ r in (0 : ℝ)..s,
        ext p.2 r*a' (ext (flow p) r)*ext (D (q-p)) r+ext (q-p).2 r*a (ext (flow p) r)
      have he := hEqD (q-p) (i s)
      change ext (D (q-p)) s = ext (q-p).1 s-∫ r in (0 : ℝ)..(i s).val,
        ext p.2 r*a' (ext (flow p) r)*ext (D (q-p)) r+ext (q-p).2 r*a (ext (flow p) r) at he
      rwa [hh] at he
    have hW (s : ℝ) (_ : s ∈ Icc 0 (t : ℝ)) : ext p.2 s ≤ ‖p.2‖ ∧ |ext q.2 s-ext p.2 s| ≤ d :=
      ⟨(le_abs_self _).trans (p.2.norm_coe_le_norm _),
        ((q.2-p.2 : P).norm_coe_le_norm _).trans (norm_snd_le (q-p))⟩
    have hP (s : ℝ) (_ : s ∈ Icc 0 (t : ℝ)) : |ext (flow q) s-ext (flow p) s| ≤ c₀*d :=
      ((flow q-flow p).norm_coe_le_norm _).trans (hCmp p hp q hq)
    have h := abs_dissipativeLamperti_firstVariation_error_le hD hCa' hSign
      (hc (flow p)) (hc (flow q)) (hc p.2) (hc q.2) (hc (D (q-p))) (fun s => hp (i s))
      t.2.1 hLip hLip' hW hP (hFlowExt p hp) (hFlowExt q hq) hDExt
    have h0 : |flow q t-flow p t-D (q-p) t| ≤ 2*(t : ℝ)*M := by
      simpa only [ext,i,projIcc_val,M,mul_assoc,d] using h
    exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.2.2 (by norm_num)) hM)
  refine ⟨D,?_,hEqD,hDN,hRem⟩
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let C := 2*T*(‖p.2‖*K*c₀^2/2+L*c₀)
  have hNear : Tendsto (fun q : P × P => C*‖q-p‖) (𝓝[S] p) (𝓝 0) := by
    have hC : Continuous (fun q : P × P => C*‖q-p‖) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm)
    have hc : ContinuousWithinAt (fun q : P × P => C*‖q-p‖) S p := hC.continuousAt.continuousWithinAt
    change Tendsto _ _ (𝓝 (C*‖p-p‖)) at hc
    simpa only [sub_self,norm_zero,mul_zero] using hc
  filter_upwards [eventually_mem_nhdsWithin,hNear.eventually_lt_const hε] with q hq hNear
  change ‖flow q-flow p-D (q-p)‖ ≤ ε*‖q-p‖
  calc
    _ ≤ C*‖q-p‖^2 := hRem q hq
    _ = (C*‖q-p‖)*‖q-p‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hNear.le (norm_nonneg _)

/-- The linear response varies in proportion to the changes in the
base path and its time weight. The inhomogeneity is the difference
of the two damping coefficients plus the change in the control term. -/
theorem abs_dissipativeLamperti_linearVariation_sub_le
    {a a' X Z c w P Q j k : ℝ → ℝ}
    (ha : Continuous a) (ha' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hX : Continuous X) (hZ : Continuous Z) (hc : Continuous c) (hw : Continuous w)
    (hP : Continuous P) (hQ : Continuous Q) (hk : Continuous k) (hc₀ : ∀ r, 0 ≤ c r)
    {t L K L' C δ η B U : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hK : 0 ≤ K) (hL' : 0 ≤ L')
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hABound : ∀ z, |a' z| ≤ L')
    (hWeight : ∀ r ∈ Icc 0 t, c r ≤ C ∧ |w r-c r| ≤ η)
    (hPath : ∀ r ∈ Icc 0 t, |Z r-X r| ≤ δ)
    (hQbound : ∀ r ∈ Icc 0 t, |Q r| ≤ B) (hKbound : ∀ r ∈ Icc 0 t, |k r| ≤ U)
    (hEqP : ∀ s ∈ Icc 0 t, P s = j s-∫ r in (0 : ℝ)..s, c r*a' (X r)*P r+k r*a (X r))
    (hEqQ : ∀ s ∈ Icc 0 t, Q s = j s-∫ r in (0 : ℝ)..s, w r*a' (Z r)*Q r+k r*a (Z r)) :
    |Q t-P t| ≤ 2*t*((C*K*δ+η*L')*B+U*L*δ) := by
  let D := fun s => Q s-P s
  let A := fun s => c s*a' (X s)
  let E := fun s => c s*(a' (Z s)-a' (X s))+(w s-c s)*a' (Z s)
  let F := fun s => E s*Q s+k s*(a (Z s)-a (X s))
  let J := fun s => -(∫ r in (0 : ℝ)..s, F r)
  have hA : Continuous A := hc.mul (ha'.comp hX)
  have hE : Continuous E :=
    (hc.mul ((ha'.comp hZ).sub (ha'.comp hX))).add ((hw.sub hc).mul (ha'.comp hZ))
  have hF : Continuous F := (hE.mul hQ).add (hk.mul ((ha.comp hZ).sub (ha.comp hX)))
  have hD : Continuous D := hQ.sub hP
  have hJ : Continuous J :=
    (intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable a b) 0).neg
  have hC : 0 ≤ C := (hc₀ _).trans (hWeight 0 ⟨le_rfl,ht⟩).1
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hPath 0 ⟨le_rfl,ht⟩)
  have hη : 0 ≤ η := (abs_nonneg _).trans (hWeight 0 ⟨le_rfl,ht⟩).2
  have hB : 0 ≤ B := (abs_nonneg _).trans (hQbound 0 ⟨le_rfl,ht⟩)
  have hU : 0 ≤ U := (abs_nonneg _).trans (hKbound 0 ⟨le_rfl,ht⟩)
  let R := (C*K*δ+η*L')*B+U*L*δ
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hEq (s : ℝ) (hs : s ∈ Icc 0 t) : D s = J s-∫ r in (0 : ℝ)..s, A r*D r := by
    let Pd := fun r => c r*a' (X r)*P r+k r*a (X r)
    let Qd := fun r => w r*a' (Z r)*Q r+k r*a (Z r)
    have hPd : IntervalIntegrable Pd volume 0 s :=
      ((hA.mul hP).add (hk.mul (ha.comp hX))).intervalIntegrable _ _
    have hQd : IntervalIntegrable Qd volume 0 s :=
      (((hw.mul (ha'.comp hZ)).mul hQ).add (hk.mul (ha.comp hZ))).intervalIntegrable _ _
    have hAD : IntervalIntegrable (fun r => A r*D r) volume 0 s := (hA.mul hD).intervalIntegrable _ _
    have he : (∫ r in (0 : ℝ)..s, Qd r) - ∫ r in (0 : ℝ)..s, Pd r =
        (∫ r in (0 : ℝ)..s, F r) + ∫ r in (0 : ℝ)..s, A r*D r := by
      rw [← intervalIntegral.integral_sub hQd hPd,
        ← intervalIntegral.integral_add (hF.intervalIntegrable _ _) hAD]
      exact intervalIntegral.integral_congr (fun r _ => by dsimp [Pd,Qd,F,E,A,D]; ring)
    dsimp only [D,J]
    rw [hEqP s hs,hEqQ s hs]
    linarith only [he]
  have hFBound (r : ℝ) (hr : r ∈ Icc 0 t) : |F r| ≤ R := by
    have hDif := (hLip' (Z r) (X r)).trans (mul_le_mul_of_nonneg_left (hPath r hr) hK)
    have hA' : |E r| ≤ C*K*δ+η*L' := by
      dsimp only [E]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hc₀ r)]
      exact (add_le_add (mul_le_mul (hWeight r hr).1 hDif (abs_nonneg _) hC)
        (mul_le_mul (hWeight r hr).2 (hABound _) (abs_nonneg _) hη)).trans_eq (by ring)
    have haBound := (hLip (Z r) (X r)).trans (mul_le_mul_of_nonneg_left (hPath r hr) hL)
    dsimp only [F]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hA' (hQbound r hr) (abs_nonneg _) (by positivity))
      (mul_le_mul (hKbound r hr) haBound (abs_nonneg _) hU)).trans_eq (by dsimp [R]; ring)
  have hJBound (s : ℝ) (hs : s ∈ Icc 0 t) : |J s| ≤ t*R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (f := F) (C := R)
      (fun r hr => by
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le hs.1] at hr
        exact hFBound r ⟨hr.1.le,hr.2.trans hs.2⟩)
    simp only [J,abs_neg,Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at *
    exact h.trans ((mul_le_mul_of_nonneg_left hs.2 hR).trans_eq (mul_comm _ _))
  have h := Analysis.abs_dampedVolterra_response_le_on hA hJ hD ht hEq
    (fun s _ => mul_nonneg (hc₀ s) (hSign _)) hJBound
  simpa only [D,R,mul_assoc] using h

/-- The derivative of the deterministic dissipative Lamperti flow is
locally Lipschitz in operator norm on nonnegative time weights.
The Lipschitz coefficient is uniform when the base weights are
bounded in the supremum norm. -/
theorem exists_dissipativeLamperti_lipschitz_frechetVariation {T : ℝ} (hT : 0 ≤ T)
    {a a' : ℝ → ℝ} (hDa : ∀ x, HasDerivAt a (a' x) x)
    (hCa' : Continuous a') (hSign : ∀ x, 0 ≤ a' x) {L K L' B : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hL' : 0 ≤ L') (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B) (hDerivBound : ∀ x, |a' x| ≤ L') :
    let P := C(Icc (0 : ℝ) T, ℝ)
    let S : Set (P × P) := {p | ∀ t, 0 ≤ p.2 t}
    let c₀ := 2*(1+T*B)
    ∃ (flow : P × P → P) (D : S → (P × P →L[ℝ] P)),
      (∀ p : S, (∀ t, flow p t = p.1.1 t-∫ r in (0 : ℝ)..(t : ℝ),
        let s := projIcc 0 T hT r
        p.1.2 s*a (flow p s)) ∧ HasFDerivWithinAt flow (D p) S p) ∧
      ∀ p q : S, ‖D q-D p‖ ≤
        (2*T*((‖p.1.2‖*K*c₀+L')*c₀+L*c₀))*‖q.1-p.1‖ := by
  classical
  intro P S c₀
  have ha : Continuous a := continuous_iff_continuousAt.mpr (fun z => (hDa z).continuousAt)
  obtain ⟨flow,hFlow,hCmp,hEx⟩ :=
    exists_dissipativeLamperti_frechetVariation hT hDa hCa' hSign hL hK hB hLip hLip' hBound
  have hEx' (p : S) := hEx p.1 p.2
  choose D hDer hEq hNorm _ using hEx'
  refine ⟨flow,D,fun p => ⟨hFlow p.1 p.2,hDer p⟩,fun p q => ?_⟩
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  let d := ‖q.1-p.1‖
  let C := 2*T*((‖p.1.2‖*K*c₀+L')*c₀+L*c₀)
  have hd : 0 ≤ d := norm_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ‖D q-D p‖ ≤ C*d
  apply (D q-D p).opNorm_le_bound (mul_nonneg hC hd)
  intro k
  change ‖(D q-D p) k‖ ≤ C*d*‖k‖
  have hM₀ : 0 ≤ ((‖p.1.2‖*K*(c₀*d)+d*L')*(c₀*‖k‖)+‖k‖*L*(c₀*d)) := by positivity
  let M := (‖p.1.2‖*K*(c₀*d)+d*L')*(c₀*‖k‖)+‖k‖*L*(c₀*d)
  have hM : 2*T*M = C*d*‖k‖ := by dsimp only [C,M]; ring
  rw [← hM]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let i := fun r => projIcc 0 T hT r
  let ext := fun (f : P) r => f (i r)
  have hc (f : P) : Continuous (ext f) := f.continuous.comp continuous_projIcc
  have hLE (o : S) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      ext (D o k) s = ext k.1 s-∫ r in (0 : ℝ)..s,
        ext o.1.2 r*a' (ext (flow o) r)*ext (D o k) r+ext k.2 r*a (ext (flow o) r) := by
    have hh : (i s).val = s := by
      dsimp only [i]
      rw [projIcc_of_mem hT ⟨hs.1,hs.2.trans t.2.2⟩]
    have he := hEq o k (i s)
    change ext (D o k) s = ext k.1 s-∫ r in (0 : ℝ)..(i s).val,
      ext o.1.2 r*a' (ext (flow o) r)*ext (D o k) r+ext k.2 r*a (ext (flow o) r) at he
    rwa [hh] at he
  have hW (s : ℝ) (_ : s ∈ Icc 0 (t : ℝ)) :
      ext p.1.2 s ≤ ‖p.1.2‖ ∧ |ext q.1.2 s-ext p.1.2 s| ≤ d :=
    ⟨(le_abs_self _).trans (p.1.2.norm_coe_le_norm _),
      ((q.1.2-p.1.2 : P).norm_coe_le_norm _).trans (norm_snd_le (q.1-p.1))⟩
  have hPath (s : ℝ) (_ : s ∈ Icc 0 (t : ℝ)) : |ext (flow q) s-ext (flow p) s| ≤ c₀*d :=
    ((flow q-flow p).norm_coe_le_norm _).trans (hCmp p.1 p.2 q.1 q.2)
  have hQ (s : ℝ) (_ : s ∈ Icc 0 (t : ℝ)) : |ext (D q k) s| ≤ c₀*‖k‖ :=
    ((D q k).norm_coe_le_norm _).trans (((D q).le_opNorm k).trans
      (mul_le_mul_of_nonneg_right (hNorm q) (norm_nonneg _)))
  have hKbd (s : ℝ) (_ : s ∈ Icc 0 (t : ℝ)) : |ext k.2 s| ≤ ‖k‖ :=
    (k.2.norm_coe_le_norm _).trans (norm_snd_le k)
  have h := abs_dissipativeLamperti_linearVariation_sub_le ha hCa' hSign
    (hc (flow p)) (hc (flow q)) (hc p.1.2) (hc q.1.2) (hc (D p k)) (hc (D q k)) (hc k.2)
    (fun s => p.2 (i s)) t.2.1 hL hK hL' hLip hLip' hDerivBound hW hPath hQ hKbd (hLE p) (hLE q)
  have ht : |D q k t-D p k t| ≤ 2*(t : ℝ)*M := by
    simpa only [ext,i,projIcc_val,M,mul_assoc] using h
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.2.2 (by norm_num)) hM₀)

end DufetelleMath.MathematicalFinance
