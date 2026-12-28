/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiFlow

/-! Linear responses and their quadratic residual for dissipative Lamperti paths. -/

open Set MeasureTheory
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem abs_sub_firstOrder_le {a a' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt a (a' x) x) (hC : Continuous a')
    {K : ℝ} (hLip : ∀ x y, |a' x-a' y| ≤ K*|x-y|) (x y : ℝ) :
    |a y-a x-a' x*(y-x)| ≤ K*|y-x|^2/2 := by
  let d := y-x
  let f := fun r : ℝ => a (x+d*r)-a x-a' x*d*r
  let g := fun r : ℝ => (a' (x+d*r)-a' x)*d
  have hG : Continuous g := ((hC.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
    continuous_const).mul continuous_const
  have hF (r : ℝ) : HasDerivAt f (g r) r := by
    have hR : HasDerivAt (fun v : ℝ => x+d*v) d r :=
      by simpa only [mul_one,id_eq] using ((hasDerivAt_id r).const_mul d).const_add x
    have H := (((hD (x+d*r)).comp r hR).sub_const (a x)).sub ((hasDerivAt_id r).const_mul (a' x*d))
    change HasDerivAt f ((a' (x+d*r))*d-a' x*d*1) r at H
    convert H using 1
    dsimp only [g]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hF r) (hG.intervalIntegrable 0 1)
  have hDiff : f 1-f 0 = a y-a x-a' x*(y-x) := by
    dsimp only [f,d]
    simp only [mul_one,mul_zero,add_zero,sub_zero,add_sub_cancel,sub_self]
  rw [← hDiff,← hFTC]
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |g r| ≤ K*|d|^2*r := by
    have ha := hLip (x+d*r) x
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hr.1] at ha
    dsimp only [g]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg d)).trans_eq (by ring)
  calc
    _ ≤ ∫ r in (0 : ℝ)..1, |g r| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ r in (0 : ℝ)..1, K*|d|^2*r := intervalIntegral.integral_mono_on zero_le_one
      (hG.abs.intervalIntegrable _ _) ((continuous_const.mul continuous_id).intervalIntegrable _ _) hb
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id]; simp [d,div_eq_mul_inv]

/-- The first variation of two dissipative Lamperti paths has a
quadratic residual in the joint perturbation of their path and
time weight. The constants use the time integrals of the weight
and its change. -/
theorem abs_dissipativeLamperti_firstVariation_error_integrated_le
    {a a' X Z J I c w P : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hX : Continuous X) (hZ : Continuous Z) (hc : Continuous c) (hw : Continuous w)
    (hP : Continuous P) (hc₀ : ∀ s, 0 ≤ c s)
    {L K δ t : ℝ} (ht : 0 ≤ t)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hPath : ∀ s ∈ Icc 0 t, |Z s-X s| ≤ δ)
    (hEqX : ∀ s ∈ Icc 0 t, X s = J s-∫ r in (0 : ℝ)..s, c r*a (X r))
    (hEqZ : ∀ s ∈ Icc 0 t, Z s = I s-∫ r in (0 : ℝ)..s, w r*a (Z r))
    (hEqP : ∀ s ∈ Icc 0 t, P s = I s-J s-∫ r in (0 : ℝ)..s,
      c r*a' (X r)*P r+(w r-c r)*a (X r)) :
    |Z t-X t-P t| ≤ 2*((K*δ^2/2)*(∫ r in (0 : ℝ)..t,c r)+(L*δ)*(∫ r in (0 : ℝ)..t,|w r-c r|)) := by
  let D := fun s => Z s-X s-P s
  let A := fun s => c s*a' (X s)
  let F := fun s => c s*(a (Z s)-a (X s)-a' (X s)*(Z s-X s))+
    (w s-c s)*(a (Z s)-a (X s))
  let Jerr := fun s => -(∫ r in (0 : ℝ)..s, F r)
  have ha : Continuous a := continuous_iff_continuousAt.mpr (fun s => (hDa s).continuousAt)
  have hA : Continuous A := hc.mul (hCa'.comp hX)
  have hF : Continuous F :=
    (hc.mul (((ha.comp hZ).sub (ha.comp hX)).sub ((hCa'.comp hX).mul (hZ.sub hX)))).add
      ((hw.sub hc).mul ((ha.comp hZ).sub (ha.comp hX)))
  have hJ : Continuous Jerr :=
    (intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable a b) 0).neg
  have hL₀ : 0 ≤ L := by simpa using (abs_nonneg _).trans (hLip 1 0)
  have hK₀ : 0 ≤ K := by simpa using (abs_nonneg _).trans (hLip' 1 0)
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hPath 0 ⟨le_rfl,ht⟩)
  have hD : Continuous D := (hZ.sub hX).sub hP
  have hE (s : ℝ) (hs : s ∈ Icc 0 t) :
      D s = Jerr s-∫ r in (0 : ℝ)..s, A r*D r := by
    let Xd := fun r => c r*a (X r)
    let Zd := fun r => w r*a (Z r)
    let Pd := fun r => c r*a' (X r)*P r+(w r-c r)*a (X r)
    have hXd : IntervalIntegrable Xd volume 0 s := (hc.mul (ha.comp hX)).intervalIntegrable _ _
    have hZd : IntervalIntegrable Zd volume 0 s := (hw.mul (ha.comp hZ)).intervalIntegrable _ _
    have hPd : IntervalIntegrable Pd volume 0 s :=
      ((hA.mul hP).add ((hw.sub hc).mul (ha.comp hX))).intervalIntegrable _ _
    have hAD : IntervalIntegrable (fun r => A r*D r) volume 0 s := (hA.mul hD).intervalIntegrable _ _
    have he : (∫ r in (0 : ℝ)..s, Zd r) -(∫ r in (0 : ℝ)..s, Xd r)-
        (∫ r in (0 : ℝ)..s, Pd r) = (∫ r in (0 : ℝ)..s, F r)+(∫ r in (0 : ℝ)..s, A r*D r) := by
      rw [← intervalIntegral.integral_sub hZd hXd,
        ← intervalIntegral.integral_sub (hZd.sub hXd) hPd,
        ← intervalIntegral.integral_add (hF.intervalIntegrable _ _) hAD]
      exact intervalIntegral.integral_congr (fun r _ => by dsimp [Xd,Zd,Pd,F,A,D]; ring)
    dsimp only [D,Jerr]
    rw [hEqX s hs,hEqZ s hs,hEqP s hs]
    linarith only [he]
  let g := fun s => (K*δ^2/2)*c s+(L*δ)*|w s-c s|
  have hg : Continuous g := (continuous_const.mul hc).add
    (continuous_const.mul (hw.sub hc).abs)
  have hg₀ (s : ℝ) : 0 ≤ g s :=
    add_nonneg (mul_nonneg (by positivity) (hc₀ s)) (mul_nonneg (by positivity) (abs_nonneg _))
  have hFbound (s : ℝ) (hs : s ∈ Icc 0 t) : |F s| ≤ g s := by
    have hE₁ : |a (Z s)-a (X s)-a' (X s)*(Z s-X s)| ≤ K*δ^2/2 := by
      exact (abs_sub_firstOrder_le hDa hCa' hLip' (X s) (Z s)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hPath s hs) _) hK₀) (by norm_num))
    have hE₂ := (hLip (Z s) (X s)).trans (mul_le_mul_of_nonneg_left (hPath s hs) hL₀)
    change |c s*(a (Z s)-a (X s)-a' (X s)*(Z s-X s))+(w s-c s)*(a (Z s)-a (X s))| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hc₀ s)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hE₁ (hc₀ s))
      (mul_le_mul_of_nonneg_left hE₂ (abs_nonneg _))).trans_eq (by dsimp only [g]; ring)
  have hJbound (s : ℝ) (hs : s ∈ Icc 0 t) :
      |Jerr s| ≤ ∫ r in (0 : ℝ)..t, g r := by
    simp only [Jerr,abs_neg]
    calc
      _ ≤ ∫ r in (0 : ℝ)..s, |F r| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ r in (0 : ℝ)..s, g r := intervalIntegral.integral_mono_on hs.1
        (hF.abs.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun r hr =>
          hFbound r ⟨hr.1,hr.2.trans hs.2⟩)
      _ ≤ _ := by
        have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg.intervalIntegrable 0 s) (hg.intervalIntegrable s t)
        have h₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hs.2 hg₀
        linarith only [h,h₀]
  have he := Analysis.abs_dampedVolterra_response_le_on hA hJ hD ht hE
    (fun s _ => mul_nonneg (hc₀ _) (hSign _)) hJbound
  have hInt : (∫ r in (0 : ℝ)..t,g r) =
      (K*δ^2/2)*(∫ r in (0 : ℝ)..t,c r)+(L*δ)*(∫ r in (0 : ℝ)..t,|w r-c r|) := by
    dsimp only [g]
    have h₁ : IntervalIntegrable (fun r => (K*δ^2/2)*c r) volume 0 t :=
      (continuous_const.mul hc).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun r => (L*δ)*|w r-c r|) volume 0 t :=
      (continuous_const.mul (hw.sub hc).abs).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simpa only [D,hInt] using he

/-- The first variation of two dissipative Lamperti paths has a
quadratic residual in the joint perturbation of their path and
time weight. This estimate holds on every finite time band. -/
theorem abs_dissipativeLamperti_firstVariation_error_le
    {a a' X Z J I c w P : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hX : Continuous X) (hZ : Continuous Z) (hc : Continuous c) (hw : Continuous w)
    (hP : Continuous P) (hc₀ : ∀ s, 0 ≤ c s)
    {L K C δ η t : ℝ} (ht : 0 ≤ t)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hWeight : ∀ s ∈ Icc 0 t, c s ≤ C ∧ |w s-c s| ≤ η)
    (hPath : ∀ s ∈ Icc 0 t, |Z s-X s| ≤ δ)
    (hEqX : ∀ s ∈ Icc 0 t, X s = J s-∫ r in (0 : ℝ)..s, c r*a (X r))
    (hEqZ : ∀ s ∈ Icc 0 t, Z s = I s-∫ r in (0 : ℝ)..s, w r*a (Z r))
    (hEqP : ∀ s ∈ Icc 0 t, P s = I s-J s-∫ r in (0 : ℝ)..s,
      c r*a' (X r)*P r+(w r-c r)*a (X r)) :
    |Z t-X t-P t| ≤ 2*t*(C*K*δ^2/2+η*L*δ) := by
  have hC₀ : 0 ≤ C := (hc₀ _).trans (hWeight 0 ⟨le_rfl,ht⟩).1
  have hK₀ : 0 ≤ K := by simpa using (abs_nonneg _).trans (hLip' 1 0)
  have hL₀ : 0 ≤ L := by simpa using (abs_nonneg _).trans (hLip 1 0)
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hPath 0 ⟨le_rfl,ht⟩)
  have h := abs_dissipativeLamperti_firstVariation_error_integrated_le hDa hCa' hSign
    hX hZ hc hw hP hc₀ ht hLip hLip' hPath hEqX hEqZ hEqP
  have hC : (∫ r in (0 : ℝ)..t,c r) ≤ C*t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht (hc.intervalIntegrable 0 t)
      ((continuous_const (y := C)).intervalIntegrable 0 t) (fun r hr => (hWeight r hr).1)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm,Pi.sub_apply] using h
  have hη : (∫ r in (0 : ℝ)..t,|w r-c r|) ≤ η*t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht ((hw.sub hc).abs.intervalIntegrable 0 t)
      ((continuous_const (y := η)).intervalIntegrable 0 t) (fun r hr => (hWeight r hr).2)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm,Pi.sub_apply] using h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hC (by positivity))
      (mul_le_mul_of_nonneg_left hη (by positivity))) (by norm_num)).trans_eq ?_)
  ring

/-- The linearized dissipative equation has a bounded solution operator
in the additive input and time weight directions. Its norm bound is
independent of the size of the nonnegative damping. -/
theorem exists_dissipativeLamperti_linearVariation {T : ℝ} (hT : 0 ≤ T)
    (X c : C(Icc (0 : ℝ) T, ℝ)) {a a' : ℝ → ℝ}
    (ha : Continuous a) (ha' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hc : ∀ t, 0 ≤ c t) {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ z, |a z| ≤ B) :
    let P := C(Icc (0 : ℝ) T, ℝ)
    ∃ D : P × P →L[ℝ] P,
      (∀ p t, D p t = p.1 t-∫ r in (0 : ℝ)..(t : ℝ),
        let s := projIcc 0 T hT r
        c s*a' (X s)*D p s+p.2 s*a (X s)) ∧
      ∀ p, ‖D p‖ ≤ 2*(‖p.1‖+T*B*‖p.2‖) := by
  intro P
  let i := fun r => projIcc 0 T hT r
  let A : P := ⟨fun s => c s*a' (X s),c.continuous.mul (ha'.comp X.continuous)⟩
  let drift : ℝ → ℝ → ℝ := fun r z => -(A (i r)*z)
  have hA : Continuous (fun r => A (i r)) := A.continuous.comp continuous_projIcc
  have hC : Continuous (Function.uncurry drift) := ((hA.comp continuous_fst).mul continuous_snd).neg
  have hLip (r : ℝ) (_ : r ∈ Icc 0 T) (x y : ℝ) :
      |drift r x-drift r y| ≤ ‖A‖*|x-y| := by
    rw [show drift r x-drift r y = -(A (i r)*(x-y)) by dsimp only [drift]; ring,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) (abs_nonneg _)
  let sourceTerm := fun (k : P) r => k (i r)*a (X (i r))
  have hSource (k : P) : Continuous (sourceTerm k) :=
    (k.continuous.comp continuous_projIcc).mul (ha.comp (X.continuous.comp continuous_projIcc))
  let src (p : P × P) : P :=
    ⟨fun t => p.1 t-∫ r in (0 : ℝ)..(t : ℝ),sourceTerm p.2 r,
      p.1.continuous.sub ((intervalIntegral.continuous_primitive
        (fun a b => (hSource p.2).intervalIntegrable a b) 0).comp continuous_subtype_val)⟩
  have hExist (p : P × P) :=
    existsUnique_continuous_lampertiIntegralFlow hT (norm_nonneg A) (src p) drift hC hLip
  choose D hD hUnique using hExist
  have hEq (p : P × P) (t : Icc (0 : ℝ) T) :
      D p t = p.1 t-∫ r in (0 : ℝ)..(t : ℝ), A (i r)*D p (i r)+sourceTerm p.2 r := by
    rw [hD p t]
    change p.1 t-(∫ r in (0 : ℝ)..(t : ℝ),sourceTerm p.2 r)+
      (∫ r in (0 : ℝ)..(t : ℝ),-(A (i r)*D p (i r))) = _
    have h : IntervalIntegrable (fun r => A (i r)*D p (i r)) volume 0 t.val :=
      (hA.mul ((D p).continuous.comp continuous_projIcc)).intervalIntegrable _ _
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_add h
      ((hSource p.2).intervalIntegrable _ _)]
    ring
  have hi (p : P × P) (t : Icc (0 : ℝ) T) :
      IntervalIntegrable (fun r => A (i r)*D p (i r)+sourceTerm p.2 r) volume 0 t.1 :=
    ((hA.mul ((D p).continuous.comp continuous_projIcc)).add (hSource p.2)).intervalIntegrable _ _
  have hD_of (p : P × P) (z : P) (hz : ∀ t : Icc (0 : ℝ) T,
      z t = p.1 t-∫ r in (0 : ℝ)..(t : ℝ), A (i r)*z (i r)+sourceTerm p.2 r) : z = D p := by
    apply hUnique p z
    intro t
    have h : IntervalIntegrable (fun r => A (i r)*z (i r)) volume 0 t.val :=
      (hA.mul (z.continuous.comp continuous_projIcc)).intervalIntegrable _ _
    rw [hz t,intervalIntegral.integral_add h ((hSource p.2).intervalIntegrable _ _)]
    change _ = p.1 t-(∫ r in (0 : ℝ)..(t : ℝ),sourceTerm p.2 r) +
      ∫ r in (0 : ℝ)..(t : ℝ),-(A (i r)*z (i r))
    rw [intervalIntegral.integral_neg]
    ring
  let Dlin : P × P →ₗ[ℝ] P :=
    { toFun := D
      map_add' := fun p q => (hD_of (p+q) (D p+D q) (fun t => by
        have hI : (∫ r in (0 : ℝ)..(t : ℝ), A (i r)*(D p+D q) (i r)+sourceTerm (p+q).2 r) =
            (∫ r in (0 : ℝ)..(t : ℝ), A (i r)*D p (i r)+sourceTerm p.2 r) +
            ∫ r in (0 : ℝ)..(t : ℝ), A (i r)*D q (i r)+sourceTerm q.2 r := by
          rw [← intervalIntegral.integral_add (hi p t) (hi q t)]
          exact intervalIntegral.integral_congr (fun r _ => by
            change A (i r)*(D p (i r)+D q (i r))+(p.2 (i r)+q.2 (i r))*a (X (i r)) = _
            dsimp only [sourceTerm]
            ring)
        rw [hI]
        change D p t+D q t = p.1 t+q.1 t-_
        rw [hEq p t,hEq q t]
        ring)).symm
      map_smul' := fun α p => (hD_of (α • p) (α • D p) (fun t => by
        have hI : (∫ r in (0 : ℝ)..(t : ℝ), A (i r)*(α • D p) (i r)+sourceTerm (α • p).2 r) =
            α*(∫ r in (0 : ℝ)..(t : ℝ), A (i r)*D p (i r)+sourceTerm p.2 r) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr (fun r _ => by
            change A (i r)*(α*D p (i r))+(α*p.2 (i r))*a (X (i r)) = _
            dsimp only [sourceTerm]
            ring)
        rw [hI]
        change α*D p t = α*p.1 t-_
        rw [hEq p t]
        ring)).symm }
  have hDnorm (p : P × P) : ‖D p‖ ≤ 2*(‖p.1‖+T*B*‖p.2‖) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    have hz (s : ℝ) (hs : s ∈ Icc 0 t.val) :
        D p (i s) = src p (i s)-∫ r in (0 : ℝ)..s, A (i r)*D p (i r) := by
      have hr : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
      have he := hD p (i s)
      change D p (i s) = src p (i s)+∫ r in (0 : ℝ)..(i s).val, -(A (i r)*D p (i r)) at he
      rw [intervalIntegral.integral_neg] at he
      rw [sub_eq_add_neg]
      simpa only [i,projIcc_of_mem hT hr] using he
    have hSrc (s : ℝ) (hs : s ∈ Icc 0 t.val) : |src p (i s)| ≤ ‖p.1‖+T*B*‖p.2‖ := by
      have hi : (i s).val = s := by
        dsimp only [i]
        rw [projIcc_of_mem hT ⟨hs.1,hs.2.trans t.2.2⟩]
      change |p.1 (i s)-∫ r in (0 : ℝ)..(i s).val,sourceTerm p.2 r| ≤ _
      rw [hi]
      apply (abs_sub _ _).trans
      refine add_le_add (p.1.norm_coe_le_norm _) ?_
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const (f := sourceTerm p.2)
        (a := (0 : ℝ)) (b := s) (C := B*‖p.2‖) (fun r _ => by
          change ‖p.2 (i r)*a (X (i r))‖ ≤ B*‖p.2‖
          rw [Real.norm_eq_abs,abs_mul,mul_comm B]
          exact mul_le_mul (p.2.norm_coe_le_norm _) (hBound _) (abs_nonneg _) (norm_nonneg _))
      simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at hI
      exact hI.trans ((mul_le_mul_of_nonneg_left (hs.2.trans t.2.2) (by positivity)).trans_eq (by ring))
    have h := Analysis.abs_dampedVolterra_response_le_on hA ((src p).continuous.comp continuous_projIcc)
      ((D p).continuous.comp continuous_projIcc) t.2.1 hz
      (fun s _ => mul_nonneg (hc (i s)) (hSign _)) hSrc
    simpa only [i,Function.comp_apply,projIcc_val,Real.norm_eq_abs] using h
  let Dcl := Dlin.mkContinuous (2*(1+T*B)) (fun p => by
    change ‖D p‖ ≤ _
    refine (hDnorm p).trans ?_
    have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    calc
      _ ≤ 2*(‖p‖+T*B*‖p‖) := by gcongr
      _ = _ := by ring)
  exact ⟨Dcl,hEq,hDnorm⟩

end DufetelleMath.MathematicalFinance
