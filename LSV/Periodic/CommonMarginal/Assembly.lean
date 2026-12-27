/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Bridge
import LSV.StrongExistence.Proposition157Marginal

/-! The original nonlinear forward equation and its initial law in divergence form. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace
noncomputable section
namespace LSV.CommonMarginal

def priceDensityCurrent (Ly : ℝ) (a v : ℝ × ℝ → ℝ)
    (p G : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  a (w.1,w.2.1)*calibratedPriceDerivative Ly v (fun z => priceMarginalDensity Ly G z.1 z.2) p G w.1 w.2 +
    (partialY a (w.1,w.2.1)+a (w.1,w.2.1))*calibratedDensityFlux Ly v p w.1 w.2

def factorDensityCurrent (s b : ℝ × ℝ → ℝ) (p Y : ℝ × (ℝ × ℝ) → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  s (w.1,w.2.2)*Y w+(partialY s (w.1,w.2.2)-2*b (w.1,w.2.2))*p w

structure PeriodicDensitySolution (T Lx Ly : ℝ) (a s b v : ℝ × ℝ → ℝ) where
  p : ℝ × (ℝ × ℝ) → ℝ
  x : ℝ × (ℝ × ℝ) → ℝ
  y : ℝ × (ℝ × ℝ) → ℝ
  law : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))
  p_L2 : MemLp p 2 (activeRectMeasure T Lx Ly)
  x_L2 : MemLp x 2 (activeRectMeasure T Lx Ly)
  y_L2 : MemLp y 2 (activeRectMeasure T Lx Ly)
  dx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p x (1,0)
  dy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p y (0,1)
  nonnegative : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ p w
  narrow : ContinuousOn law (Icc 0 T)
  occupation : ∀ᵐ t ∂activeTimeMeasure T,
    (law t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
      (fun z => ENNReal.ofReal (p (t,z)))).map (normalizedTorusPoint Lx Ly)
  forward : TestsForwardDensity T Lx Ly a s b v p

private theorem current_weight {T Lx Ly : ℝ} (f : ℝ × (ℝ × ℝ) → ℝ)
    (hf : Continuous f) : MemLp f ∞ (activeRectMeasure T Lx Ly) := by
  obtain ⟨B,_,hB⟩ := continuous_active_rect_bound T Lx Ly f hf
  exact memLp_top_of_bound hf.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs] using hB)

theorem density_currents_memLp {T Lx Ly : ℝ} (a s b v : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hs : ContDiff ℝ ∞ s) (hb : Continuous b)
    (p X Y : ℝ × (ℝ × ℝ) → ℝ)
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly)) (hy : MemLp Y 2 (activeRectMeasure T Lx Ly))
    (hF : MemLp (fun w : ℝ × (ℝ × ℝ) => calibratedDensityFlux Ly v p w.1 w.2) 2 (activeRectMeasure T Lx Ly))
    (hD : MemLp (fun w : ℝ × (ℝ × ℝ) => calibratedPriceDerivative Ly v
      (fun w => priceMarginalDensity Ly X w.1 w.2) p X w.1 w.2) 2 (activeRectMeasure T Lx Ly)) :
    MemLp (priceDensityCurrent Ly a v p X) 2 (activeRectMeasure T Lx Ly) ∧
      MemLp (factorDensityCurrent s b p Y) 2 (activeRectMeasure T Lx Ly) := by
  have hx : Continuous (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hy' : Continuous (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have a0 := current_weight (T := T) (Lx := Lx) (Ly := Ly) (fun w => a (w.1,w.2.1)) (ha.continuous.comp hx)
  have a1 := current_weight (T := T) (Lx := Lx) (Ly := Ly) (fun w => partialY a (w.1,w.2.1)+a (w.1,w.2.1))
    (((smooth_partialY a ha).add ha).continuous.comp hx)
  have s0 := current_weight (T := T) (Lx := Lx) (Ly := Ly) (fun w => s (w.1,w.2.2)) (hs.continuous.comp hy')
  have s1 := current_weight (T := T) (Lx := Lx) (Ly := Ly) (fun w => partialY s (w.1,w.2.2)-2*b (w.1,w.2.2))
    (((smooth_partialY s hs).continuous.sub (continuous_const.mul hb)).comp hy')
  exact ⟨(a0.mul (r := 2) hD).add (a1.mul hF), (s0.mul (r := 2) hy).add (s1.mul hp)⟩

private theorem weighted_test_integrable {T Lx Ly : ℝ}
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Integrable f (activeRectMeasure T Lx Ly))
    (ψ : ℝ × ℝ → ℝ) (hψ : Continuous ψ) (β : ℝ → ℝ) (hβ : Continuous β) :
    Integrable (fun t => β t * physicalPair Lx Ly (fun z => f (t,z)) ψ) (activeTimeMeasure T) := by
  have hi := periodicTimeTest_product_integrable _ _ _ f hf _ (hψ.comp continuous_snd)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hβ.continuousOn
  exact hi.integral_prod_left.bdd_mul hβ.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hB t ⟨ht.1.le,ht.2⟩))

private theorem physical_pair_sub {Lx Ly : ℝ} (u v ψ : ℝ × ℝ → ℝ)
    (hu : Integrable u (rectangleMeasure Lx Ly)) (hv : Integrable v (rectangleMeasure Lx Ly))
    (hψ : Continuous ψ) :
    physicalPair Lx Ly (u-v) ψ = physicalPair Lx Ly u ψ - physicalPair Lx Ly v ψ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) hψ.continuousOn
  have h := (rectangleMeasure_ae_mem Lx Ly).mono hB
  simp only [physicalPair,Pi.sub_apply,sub_mul]
  exact integral_sub (hu.mul_bdd hψ.aestronglyMeasurable h) (hv.mul_bdd hψ.aestronglyMeasurable h)

/-- The first-order equation (15.25) before testing by the density difference.
The continuous time moment is obtained directly from the two laws and vanishes
at zero by their common initial law. -/
theorem forward_difference_zero_trace {T Lx Ly δ q₀ : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (hδ : δ < 1) (hq₀ : 0 < q₀) (a s b v : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hs : ContDiff ℝ ∞ s) (hb : Continuous b)
    (hpa : ∀ t, Function.Periodic (fun x => a (t,x)) Lx)
    (hps : ∀ t, Function.Periodic (fun y => s (t,y)) Ly)
    (hv : Measurable v) (hv' : ∀ᵐ t ∂activeTimeMeasure T,
      ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (P₁ P₂ : PeriodicDensitySolution T Lx Ly a s b v)
    (h₀ : P₁.law 0 = P₂.law 0)
    (hmin : ∀ P ∈ ({P₁,P₂} : Set (PeriodicDensitySolution T Lx Ly a s b v)),
      ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx), q₀ ≤ priceMarginalDensity Ly P.p t x)
    (hj : ∀ P ∈ ({P₁,P₂} : Set (PeriodicDensitySolution T Lx Ly a s b v)),
      Integrable (priceDensityCurrent Ly a v P.p P.x) (activeRectMeasure T Lx Ly))
    (hk : ∀ P ∈ ({P₁,P₂} : Set (PeriodicDensitySolution T Lx Ly a s b v)),
      Integrable (factorDensityCurrent s b P.p P.y) (activeRectMeasure T Lx Ly)) :
    TestsRealDivergence T Lx Ly (P₁.p-P₂.p)
      (priceDensityCurrent Ly a v P₁.p P₁.x-priceDensityCurrent Ly a v P₂.p P₂.x)
      (factorDensityCurrent s b P₁.p P₁.y-factorDensityCurrent s b P₂.p P₂.y) := by
  intro ψ hψ hper
  obtain ⟨f,hf⟩ := periodic_test_descends Lx Ly hx hy ψ hψ.continuous hper
  let m := fun P : PeriodicDensitySolution T Lx Ly a s b v => fun t =>
    ∫ z, f z ∂(P.law t : Measure _)
  let μ := activeTimeMeasure T
  have hm (P : PeriodicDensitySolution T Lx Ly a s b v) :
      ∀ᵐ t ∂μ, m P t = physicalPair Lx Ly (fun z => P.p (t,z)) ψ := by
    filter_upwards [P.occupation,P.p_L2.aestronglyMeasurable.prodMk_left,
      Measure.ae_ae_of_ae_prod P.nonnegative] with t hl hp hn
    exact torus_density_moment _ hp.aemeasurable hn _ hl ψ f hf
  have hc : ∀ P : PeriodicDensitySolution T Lx Ly a s b v, ContinuousOn (m P) (Icc 0 T) :=
    fun P => (ProbabilityMeasure.continuous_integral_continuousMap f).comp_continuousOn P.narrow
  refine ⟨m P₁-m P₂,(hc P₁).sub (hc P₂),by change m P₁ 0-m P₂ 0 = 0; simp [m,h₀],?_,?_⟩
  · filter_upwards [hm P₁,hm P₂,P₁.dx.1.prod_right_ae,P₂.dx.1.prod_right_ae] with t h₁ h₂ hp₁ hp₂
    exact (congrArg₂ (· - ·) h₁ h₂).trans (physical_pair_sub _ _ ψ hp₁ hp₂ hψ.continuous).symm
  intro β hβ
  let j := fun P : PeriodicDensitySolution T Lx Ly a s b v => priceDensityCurrent Ly a v P.p P.x
  let k := fun P : PeriodicDensitySolution T Lx Ly a s b v => factorDensityCurrent s b P.p P.y
  let J := fun P t => physicalPair Lx Ly (fun z => j P (t,z)) (partialX ψ)
  let K := fun P t => physicalPair Lx Ly (fun z => k P (t,z)) (partialY ψ)
  let d := fun P t => -(J P t+K P t)/2
  have pd (P) (hP : P ∈ ({P₁,P₂} : Set (PeriodicDensitySolution T Lx Ly a s b v))) :
      -(∫ t, m P t*deriv (β : ℝ → ℝ) t ∂μ) = ∫ t, d P t*β t ∂μ := by
    have coeff : ∀ᵐ t ∂μ,
        ContDiff ℝ ∞ (fun x => a (t,x)) ∧ ContDiff ℝ ∞ (fun y => s (t,y)) ∧
        Continuous (fun y => b (t,y)) ∧ a (t,Lx) = a (t,0) ∧ s (t,Ly) = s (t,0) :=
      ae_of_all _ (fun t => ⟨ha.comp (contDiff_const.prodMk contDiff_id),
        hs.comp (contDiff_const.prodMk contDiff_id),hb.comp (continuous_const.prodMk continuous_id),
        by simpa using hpa t 0, by simpa using hps t 0⟩)
    have h := forward_density_in_divergence_form hx hy hδ hq₀ a s b v P.p P.x P.y hv hv' coeff
      P.dx P.dy P.nonnegative (hmin P hP) P.forward ψ hψ hper β hβ
    have da (t x : ℝ) : deriv (fun z => a (t,z)) x = partialY a (t,x) :=
      (smooth_slice_derivative_y a ha t x).deriv
    have ds (t y : ℝ) : deriv (fun z => s (t,z)) y = partialY s (t,y) :=
      (smooth_slice_derivative_y s hs t y).deriv
    simp_rw [da,ds] at h
    have ij := (weighted_test_integrable _ (hj P hP) _ (smooth_partialX _ hψ).continuous _
      β.property.1.continuous).div_const 2
    have ik := (weighted_test_integrable _ (hk P hP) _ (smooth_partialY _ hψ).continuous _
      β.property.1.continuous).div_const 2
    have im := weighted_test_integrable _ P.dx.1 ψ hψ.continuous _
      (β.property.1.continuous_deriv (by simp))
    have ea : (fun t => deriv (β : ℝ → ℝ) t * physicalPair Lx Ly (fun z => P.p (t,z)) ψ -
        (β t*J P t/2 + β t*K P t/2)) =ᵐ[μ] fun t =>
        deriv (β : ℝ → ℝ) t*(∫ z, P.p (t,z)*ψ z ∂rectangleMeasure Lx Ly) -
        β t/2*(∫ z, j P (t,z)*partialX ψ z+k P (t,z)*partialY ψ z ∂rectangleMeasure Lx Ly) := by
      have jInt := periodicTimeTest_product_integrable _ _ _ _ (hj P hP) _
        ((smooth_partialX _ hψ).continuous.comp continuous_snd)
      have kInt := periodicTimeTest_product_integrable _ _ _ _ (hk P hP) _
        ((smooth_partialY _ hψ).continuous.comp continuous_snd)
      filter_upwards [jInt.prod_right_ae,kInt.prod_right_ae] with t ij ik
      change Integrable (fun z => j P (t,z)*partialX ψ z) (rectangleMeasure Lx Ly) at ij
      change Integrable (fun z => k P (t,z)*partialY ψ z) (rectangleMeasure Lx Ly) at ik
      rw [integral_add ij ik]
      unfold J K physicalPair
      ring
    change (∫ t, _ - β t/2*(∫ z, j P (t,z)*partialX ψ z+k P (t,z)*partialY ψ z ∂rectangleMeasure Lx Ly) ∂μ) = 0 at h
    have eq := (integral_congr_ae ea).trans h
    have ijk : Integrable (fun t => β t*J P t/2 + β t*K P t/2) μ := ij.add ik
    rw [integral_sub im ijk] at eq
    have hl : (∫ t, m P t*deriv (β : ℝ → ℝ) t ∂μ) =
        ∫ t, deriv (β : ℝ → ℝ) t*physicalPair Lx Ly (fun z => P.p (t,z)) ψ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm P] with t ht
      rw [ht,mul_comm]
    have hd : (fun t => d P t*β t) = fun t => -(β t*J P t/2 + β t*K P t/2) := by
      funext t; dsimp [d]; ring
    rw [hl,hd,integral_neg]
    linarith
  have s₁ : P₁ ∈ ({P₁,P₂} : Set _) := by simp
  have s₂ : P₂ ∈ ({P₁,P₂} : Set _) := by simp
  have im (P) : Integrable (fun t => m P t*deriv (β : ℝ → ℝ) t) μ :=
    ((((hc P).mul (β.property.1.continuous_deriv (by simp)).continuousOn).integrableOn_compact
      isCompact_Icc)).mono_set Ioc_subset_Icc_self
  have id' (P) (hP : P ∈ ({P₁,P₂} : Set _)) : Integrable (fun t => d P t*β t) μ := by
    have ij := weighted_test_integrable _ (hj P hP) _ (smooth_partialX _ hψ).continuous _
      β.property.1.continuous
    have ik := weighted_test_integrable _ (hk P hP) _ (smooth_partialY _ hψ).continuous _
      β.property.1.continuous
    apply ((ij.add ik).neg.div_const 2).congr
    exact ae_of_all _ (fun t => by dsimp [d,J,K]; ring)
  have eR : ∀ᵐ t ∂μ, (-(physicalPair Lx Ly (fun z => (j P₁-j P₂) (t,z)) (partialX ψ) +
        physicalPair Lx Ly (fun z => (k P₁-k P₂) (t,z)) (partialY ψ))/2)*β t =
        d P₁ t*β t-d P₂ t*β t := by
    filter_upwards [(hj P₁ s₁).prod_right_ae,(hj P₂ s₂).prod_right_ae,
      (hk P₁ s₁).prod_right_ae,(hk P₂ s₂).prod_right_ae] with t i₁ i₂ k₁ k₂
    have ej := physical_pair_sub _ _ _ i₁ i₂ (smooth_partialX _ hψ).continuous
    have ek := physical_pair_sub _ _ _ k₁ k₂ (smooth_partialY _ hψ).continuous
    change physicalPair _ _ (fun z => (j P₁-j P₂) (t,z)) (partialX ψ) = J P₁ t - J P₂ t at ej
    change physicalPair _ _ (fun z => (k P₁-k P₂) (t,z)) (partialY ψ) = K P₁ t - K P₂ t at ek
    rw [ej,ek]
    dsimp [d]; ring
  rw [integral_congr_ae eR,integral_sub (id' _ s₁) (id' _ s₂)]
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (im P₁) (im P₂)]
  linarith only [pd P₁ s₁,pd P₂ s₂]

/-- The Hilbert-fibre price current of (15.25) is the difference of the
two ordinary weak-divergence currents. -/
theorem priceCurrent_eq_sub {Ly : ℝ} (v : Shape Ly) (q Q a a₁ : ℝ)
    (π₁ π₂ G₁ G₂ : Fibre Ly) :
    priceCurrent v q Q a a₁ π₁ π₂ (G₁-G₂) G₂ =
      (a • (tangent v π₁ G₁+(Q/q) • flux v q (q • π₁)) + a₁ • flux v q (q • π₁)) -
      (a • (tangent v π₂ G₂+(Q/q) • flux v q (q • π₂)) + a₁ • flux v q (q • π₂)) := by
  simp only [priceCurrent,sub_apply,map_sub,smul_add,smul_sub]
  abel

theorem fibre_flux_value {Ly : ℝ} (v : Shape Ly) (q : ℝ) (hq : q ≠ 0) (π : Fibre Ly) :
    flux v q (q • π) =ᵐ[fibreMeasure Ly] fun y => v y*(q*π y)/moment v π := by
  have hmul : varianceMul v π =ᵐ[fibreMeasure Ly] fun y => v y*π y :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder v π
  rw [flux, map_smul, map_smul,smul_smul]
  filter_upwards [Lp.coeFn_smul ((q / (q • moment v π))*q) (varianceMul v π),
    hmul] with y hy hm
  rw [hy,Pi.smul_apply,smul_eq_mul,hm,smul_eq_mul,div_eq_mul_inv]
  change ((q / (q * moment v π))*q)*(v y*π y) = _
  rw [div_mul_eq_mul_div (a := q),mul_div_mul_left _ _ hq]
  ring

theorem fibre_tangent_value {Ly : ℝ} (v : Shape Ly) (π G : Fibre Ly) :
    tangent v π G =ᵐ[fibreMeasure Ly] fun y =>
      (v y*G y - moment v G * (v y*π y/moment v π))/moment v π := by
  have hp : varianceMul v π =ᵐ[fibreMeasure Ly] fun y => v y*π y :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder v π
  have hg : varianceMul v G =ᵐ[fibreMeasure Ly] fun y => v y*G y :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder v G
  simp only [tangent,smul_apply,sub_apply,
    ContinuousLinearMap.smulRight_apply]
  filter_upwards [Lp.coeFn_smul (moment v π)⁻¹
      (varianceMul v G - moment v G • ((moment v π)⁻¹ • varianceMul v π)),
    Lp.coeFn_sub (varianceMul v G) (moment v G • ((moment v π)⁻¹ • varianceMul v π)),
    Lp.coeFn_smul (moment v G) ((moment v π)⁻¹ • varianceMul v π),
    Lp.coeFn_smul (moment v π)⁻¹ (varianceMul v π),
    hp,hg]
    with y e₁ e₂ e₃ e₄ eπ eG
  simp only [e₁,e₂,e₃,e₄,eπ,eG,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
  ring

def realFibre (Ly : ℝ) (f : ℝ → ℝ) : Fibre Ly :=
  by classical exact if h : MemLp f 2 (fibreMeasure Ly) then h.toLp f else 0

theorem realFibre_rep {Ly : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (fibreMeasure Ly)) :
    realFibre Ly f =ᵐ[fibreMeasure Ly] f := by
  classical
  simpa only [realFibre,dite_eq_left hf] using hf.coeFn_toLp

theorem realFibre_aesec {T Lx Ly : ℝ} (f : ℝ × (ℝ × ℝ) → ℝ)
    (hf : MemLp f 2 (activeRectMeasure T Lx Ly)) :
    ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
      MemLp (fun y => f (t,(x,y))) 2 (fibreMeasure Ly) := by
  have e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hi := hf.comp_measurePreserving e
  have h : ∀ᵐ z ∂activePriceMeasure T Lx, MemLp (fun y => f (z.1,(z.2,y))) 2 (fibreMeasure Ly) := by
    filter_upwards [hi.integrable_sq.prod_right_ae,hi.aestronglyMeasurable.prodMk_left] with z h m
    rw [fibreMeasure,restrict_Ioc_eq_restrict_Icc]
    exact (memLp_two_iff_integrable_sq m).2 h
  exact Measure.ae_ae_of_ae_prod h

theorem conditional_realFibre {Ly : ℝ} {p : ℝ → ℝ} {q : ℝ}
    (hp : MemLp p 2 (fibreMeasure Ly)) (hn : ∀ᵐ y ∂fibreMeasure Ly, 0 ≤ p y)
    (hq : 0 < q) (hm : ∫ y, p y ∂fibreMeasure Ly = q) :
    let π := realFibre Ly (fun y => p y/q)
    IsDensity π ∧ (∀ᵐ y ∂fibreMeasure Ly, π y = p y/q) ∧
      ‖π‖^2 = ∫ y, (p y/q)^2 ∂fibreMeasure Ly := by
  intro π
  have h := realFibre_rep (by simpa only [div_eq_mul_inv, mul_comm] using hp.const_mul q⁻¹ :
    MemLp (fun y => p y/q) 2 (fibreMeasure Ly))
  refine ⟨⟨?_,?_⟩,h,?_⟩
  · filter_upwards [h,hn] with y h hn
    change 0 ≤ π y
    rw [h]; exact div_nonneg hn hq.le
  · rw [integral_congr_ae h,integral_div,hm,div_self hq.ne']
  · rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h] with y hy
    change π y = p y/q at hy
    simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hy]

theorem one_price_current_agrees {Ly : ℝ} (a v : ℝ × ℝ → ℝ)
    (p G : ℝ × (ℝ × ℝ) → ℝ) (t x q Q : ℝ) (hq : 0 < q)
    (hv : Shape Ly) (π Gf : Fibre Ly)
    (ev : ∀ᵐ y ∂fibreMeasure Ly, hv y = v (t,y))
    (eπ : ∀ᵐ y ∂fibreMeasure Ly, π y = p (t,(x,y))/q)
    (eG : ∀ᵐ y ∂fibreMeasure Ly, Gf y = G (t,(x,y)))
    (eq : priceMarginalDensity Ly p t x = q) (eQ : priceMarginalDensity Ly G t x = Q) :
    (a (t,x) • (tangent hv π Gf + (Q/q) • flux hv q (q • π)) +
      (partialY a (t,x)+a (t,x)) • flux hv q (q • π) : Fibre Ly) =ᵐ[fibreMeasure Ly]
      fun y => priceDensityCurrent Ly a v p G (t,(x,y)) := by
  let F := flux hv q (q • π)
  let A := tangent hv π Gf
  have em : moment hv π = (∫ y in Icc 0 Ly, v (t,y)*p (t,(x,y)))/q := by
    rw [moment_eq_integral,integral_Icc_eq_integral_Ioc,← integral_div]
    apply integral_congr_ae
    filter_upwards [ev,eπ] with y ev eπ
    rw [ev,eπ]
    ring
  have eB : moment hv Gf = ∫ y in Icc 0 Ly, v (t,y)*G (t,(x,y)) := by
    rw [moment_eq_integral,integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae ((ev.and eG).mono (fun y h => by simp only [h.1,h.2]))
  filter_upwards [Lp.coeFn_add (a (t,x) • (A+(Q/q) • F)) ((partialY a (t,x)+a (t,x)) • F),
    Lp.coeFn_smul (a (t,x)) (A+(Q/q) • F), Lp.coeFn_add A ((Q/q) • F),
    Lp.coeFn_smul (Q/q) F,Lp.coeFn_smul (partialY a (t,x)+a (t,x)) F,
    fibre_flux_value hv q hq.ne' π,fibre_tangent_value hv π Gf,ev,eπ,eG] with
    y e₁ e₂ e₃ e₄ e₅ eF eA ev eπ eG
  change (a (t,x) • (A+(Q/q) • F)+(partialY a (t,x)+a (t,x)) • F : Fibre Ly) y =
    priceDensityCurrent Ly a v p G (t,(x,y))
  change F y = _ at eF
  change A y = _ at eA
  simp only [e₁,e₂,e₃,e₄,e₅,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eF,eA,ev,eπ,eG,em,eB,
    priceDensityCurrent,calibratedPriceDerivative,calibratedDensityFlux,eq,eQ,
    mul_div_cancel₀ _ hq.ne']

theorem periodic_weak_derivative_sub {T Lx Ly : ℝ} {e : ℝ × ℝ}
    (p r X Z : ℝ × (ℝ × ℝ) → ℝ) (hp : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p X e)
    (hr : HasPeriodicSpaceTimeWeakDerivative T Lx Ly r Z e) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p-r) (X-Z) e := by
  refine ⟨hp.1.sub hr.1,hp.2.1.sub hr.2.1,?_⟩
  intro φ
  have iX := periodicTimeTest_product_integrable _ _ _ X hp.2.1 _ φ.property.1.continuous
  have iZ := periodicTimeTest_product_integrable _ _ _ Z hr.2.1 _ φ.property.1.continuous
  have iP := periodicTimeTest_product_integrable _ _ _ p hp.1 _ (periodicTimeTest_derivative_continuous φ e)
  have iR := periodicTimeTest_product_integrable _ _ _ r hr.1 _ (periodicTimeTest_derivative_continuous φ e)
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub iX iZ,integral_sub iP iR,hp.2.2 φ,hr.2.2 φ]
  ring

end LSV.CommonMarginal
