import DufetelleMath.MathematicalFinance.PeriodicDampedHeat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Zero-trace energy solutions for periodic diffusion with constant drift. -/

open MeasureTheory Set LSV LSV.CommonMarginal intervalIntegral
open scoped InnerProductSpace Topology ContDiff

namespace DufetelleMath.MathematicalFinance

private theorem exp_mul_integral_primitive (a : ℝ) (F : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t) :
    Real.exp (a * t) * (∫ s in 0..t, F s) =
      ∫ s in 0..t, Real.exp (a * s) * (F s + a * ∫ q in 0..s, F q) := by
  let e (s : ℝ) := Real.exp (a * s)
  let G (s : ℝ) := ∫ q in 0..s, F q
  have ce : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have acG := hF.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have ac : AbsolutelyContinuousOnInterval (fun s => e s * G s) 0 t :=
    ce.contDiffOn.absolutelyContinuousOnInterval.fun_mul acG
  have hd (s : ℝ) : HasDerivAt e (e s * a) s := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul a).exp
  have d0 : e 0 * G 0 = 0 := by simp [G]
  calc
    e t * G t = ∫ s in 0..t, deriv (fun v => e v * G v) s := by
      rw [ac.integral_deriv_eq_sub]
      rw [d0,sub_zero]
    _ = _ := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht]
      filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) t) hF.ae_hasDerivAt_integral,
        ae_restrict_mem (μ := volume) measurableSet_Ioc] with s h hs
      have hs' : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hs
      have H : HasDerivAt (fun v => e v * G v) (e s * a * G s + e s * F s) s :=
        (hd s).mul (h hs' 0 left_mem_uIcc)
      rw [H.deriv]
      change e s * a * G s + e s * F s = e s * (F s + a * G s)
      ring

private theorem memLp_exp_smul_on_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (a : ℝ) {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun s => Real.exp (a * s) • f s) 2 (volume.restrict (Ioc 0 T)) := by
  have ce : Continuous (fun s => Real.exp (a * s)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (ce.continuousOn (s := Icc 0 T))
  refine (hf.norm.const_mul B).mono' (ce.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB s (Ioc_subset_Icc_self hs)) (norm_nonneg _)

/-- The nonnegative Dirichlet form of the periodic Laplacian as a bounded
map from the graph H¹ into its continuous dual. -/
noncomputable def periodicHeatForm (Lx Ly : ℝ) :
    periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly :=
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let tail := (ContinuousLinearMap.snd ℝ E (E × E)).comp H.subtypeL
  let x := (ContinuousLinearMap.fst ℝ E E).comp tail
  let y := (ContinuousLinearMap.snd ℝ E E).comp tail
  let P (a : H →L[ℝ] E) := ((ContinuousLinearMap.compL ℝ H E ℝ).flip a).comp ((innerSL ℝ).comp a)
  P x + P y

/-- The periodic heat form pairs the two Sobolev derivatives. -/
theorem periodicHeatForm_apply {Lx Ly : ℝ} (g v : periodicSobolevH1 Lx Ly) :
    periodicHeatForm Lx Ly g v = ⟪g.val.2.1,v.val.2.1⟫_ℝ + ⟪g.val.2.2,v.val.2.2⟫_ℝ := rfl

private theorem periodicConstantDiffusionForm_unit (Lx Ly : ℝ) :
    periodicConstantDiffusionForm Lx Ly 1 0 0 = periodicHeatForm Lx Ly := by
  ext g v
  simp only [periodicConstantDiffusionForm_apply, periodicHeatForm_apply, one_mul, zero_mul,
    zero_add, add_zero]

set_option maxHeartbeats 4000000 in
/-- Zero-trace energy existence for uₜ − κ Δu − β ∂ₓu = f with constant
κ > 0 and β. The forcing and time derivative are Bochner L² in H⁻¹, and
the integrated weak equation uses every real periodic H¹ test. -/
theorem exists_periodic_diffusion_energy {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (κ β : ℝ) (hκ : 0 < κ)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let E := PeriodicRectangleL2 Lx Ly
    ∃ (u : ℝ → E) (g : ℝ → periodicSobolevH1 Lx Ly),
      ContinuousOn u (Icc 0 T) ∧ u 0 = 0 ∧ MemLp g 2 μ ∧
      (∀ᵐ s ∂μ, (g s).val.1 = u s) ∧ MemLp (fun s => f s - periodicConstantDiffusionForm Lx Ly κ β 0 (g s)) 2 μ ∧
      ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
        ⟪v.val.1,u t⟫_ℝ = ∫ s in 0..t, (f s - periodicConstantDiffusionForm Lx Ly κ β 0 (g s)) v := by
  intro μ E
  let H := periodicSobolevH1 Lx Ly
  let V := periodicSobolevHminusOne Lx Ly
  let _ : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (H →L[ℝ] ℝ))
  let _ : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (H →L[ℝ] ℝ))
  let e (s : ℝ) := Real.exp s
  let fd (s : ℝ) := Real.exp (-s) • f s
  have ifd : MemLp fd 2 μ := by
    simpa only [neg_one_mul] using memLp_exp_smul_on_interval (-1) hf
  obtain ⟨v,g,cv,hv₀,ig,eg,idv,ew⟩ := exists_periodic_damped_diffusion_energy hx hy hT κ β hκ fd ifd
  let u := fun s => e s • v s
  let G := fun s => e s • g s
  have ce : Continuous e := Real.continuous_exp
  have iG : MemLp G 2 μ := by simpa only [one_mul] using memLp_exp_smul_on_interval 1 ig
  have iAG : MemLp (periodicConstantDiffusionForm Lx Ly κ β 0 ∘ G) 2 μ :=
    ContinuousLinearMap.comp_memLp' (𝕜 := ℝ) (𝕜' := ℝ) (F := V) (σ := RingHom.id ℝ)
      (periodicConstantDiffusionForm Lx Ly κ β 0) iG
  refine ⟨u,G,ce.continuousOn.smul cv,?_,iG,?_,hf.sub iAG,?_⟩
  · change e 0 • v 0 = 0
    rw [hv₀,smul_zero]
  · filter_upwards [eg] with s hs
    change e s • (g s).val.1 = e s • v s
    rw [hs]
  intro t ht ψ
  let F (s : ℝ) := (fd s - periodicConstantDiffusionForm Lx Ly κ β 1 (g s)) ψ
  let ev : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ψ
  have iF : IntegrableOn F (Ioc 0 T) volume :=
    (ev.comp_memLp' idv).integrable (by norm_num)
  have it : IntervalIntegrable F volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (iF.mono_set (Ioc_subset_Ioc_right ht.2))
  calc
    ⟪ψ.val.1,u t⟫_ℝ = e t * (∫ s in 0..t, F s) := by
      change ⟪ψ.val.1,e t • v t⟫_ℝ = _
      rw [real_inner_smul_right, ew t ht ψ]
    _ = ∫ s in 0..t, e s * (F s + ∫ q in 0..s, F q) := by
      simpa only [one_mul] using exp_mul_integral_primitive 1 F ht.1 it
    _ = _ := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      have h := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) eg
      filter_upwards [h,ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with s hs hst
      have hsT : s ∈ Icc 0 T := ⟨hst.1.le,hst.2.trans ht.2⟩
      have hp : (∫ q in 0..s, F q) = ⟪ψ.val.1,v s⟫_ℝ := (ew s hsT ψ).symm
      rw [hp, ← hs, real_inner_comm (g s).val.1 ψ.val.1]
      have he : e s * Real.exp (-s) = 1 := by
        dsimp only [e]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hval : e s * ((Real.exp (-s) : ℝ) * f s ψ) = f s ψ := by rw [← mul_assoc,he,one_mul]
      have e₀ : (G s).val.1 = e s • (g s).val.1 := rfl
      have ex : (G s).val.2.1 = e s • (g s).val.2.1 := rfl
      have ey : (G s).val.2.2 = e s • (g s).val.2.2 := rfl
      rw [sub_apply, periodicConstantDiffusionForm_apply]
      simp only [F, fd, sub_apply, periodicConstantDiffusionForm_apply, real_inner_smul_left,
        smul_apply, smul_eq_mul, e₀, ex, ey]
      rw [mul_add,mul_sub,hval]
      ring

set_option maxHeartbeats 4000000 in
/-- The periodic equation uₜ − Δu = f has a zero-trace energy solution for
any Bochner L² source in H⁻¹. The integrated equation holds on every initial
interval and against every real periodic H¹ test. -/
theorem exists_periodic_heat_energy {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let E := PeriodicRectangleL2 Lx Ly
    ∃ (u : ℝ → E) (g : ℝ → periodicSobolevH1 Lx Ly),
      ContinuousOn u (Icc 0 T) ∧ u 0 = 0 ∧ MemLp g 2 μ ∧
      (∀ᵐ s ∂μ, (g s).val.1 = u s) ∧ MemLp (fun s => f s - periodicHeatForm Lx Ly (g s)) 2 μ ∧
      ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
        ⟪v.val.1,u t⟫_ℝ = ∫ s in 0..t, (f s - periodicHeatForm Lx Ly (g s)) v := by
  rw [← periodicConstantDiffusionForm_unit]
  exact exists_periodic_diffusion_energy hx hy hT 1 0 zero_lt_one f hf

/-- Constant price advection contributes zero to the real periodic energy.
Integration by parts first gives the identity on smooth tests, then continuity
of the value and gradient coordinates extends it to the whole Sobolev space. -/
theorem periodicSobolevH1_inner_partialX_self {Lx Ly : ℝ} (hx : 0 ≤ Lx)
    (v : periodicSobolevH1 Lx Ly) : ⟪v.val.1,v.val.2.1⟫_ℝ = 0 := by
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let p := (ContinuousLinearMap.fst ℝ E (E × E)).comp H.subtypeL
  let x := (ContinuousLinearMap.fst ℝ E E).comp ((ContinuousLinearMap.snd ℝ E (E × E)).comp H.subtypeL)
  let j := smoothPeriodicSobolevLinearJet Lx Ly
  have closed : IsClosed {w : H | ⟪p w,x w⟫_ℝ = 0} :=
    isClosed_eq (p.continuous.inner x.continuous) continuous_const
  have range_zero : range j ⊆ {w : H | ⟪p w,x w⟫_ℝ = 0} := by
    rintro _ ⟨w,rfl⟩
    let P := w.val
    let X := partialX P
    have cP : Continuous P := w.property.1.continuous
    have cX : Continuous X := (smooth_partialX P w.property.1).continuous
    have mP : MemLp P 2 ν := continuous_memLp_periodicRectangle Lx Ly cP
    have mX : MemLp X 2 ν := continuous_memLp_periodicRectangle Lx Ly cX
    change ⟪mP.toLp P,mX.toLp X⟫_ℝ = 0
    rw [L2.inner_def]
    have e : (∫ z, ⟪(mP.toLp P) z,(mX.toLp X) z⟫_ℝ ∂ν) = ∫ z, P z * X z ∂ν := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp mP,MemLp.coeFn_toLp mX] with z hP hX
      rw [hP,hX,Real.inner_apply,mul_comm]
    rw [e]
    let F (a b : ℝ) := P (a,b)
    let G (a b : ℝ) := X (a,b)
    have cF : Continuous (Function.uncurry F) := cP
    have cG : Continuous (Function.uncurry G) := cX
    have h := rectangle_ibp_x F G F G Lx Ly hx cF cG cF cG w.property.2.1 w.property.2.1
      (smooth_slice_derivative_x P w.property.1) (smooth_slice_derivative_x P w.property.1)
    simp only [mul_comm (G _ _) (F _ _)] at h
    have h0 : rectIntegral Lx Ly (fun a b => F a b * G a b) = 0 := by linarith
    change (∫ z, P z * X z ∂(cellMeasure Lx).prod (cellMeasure Ly)) = 0
    rw [normalized_rectangle_measure, MeasureTheory.integral_smul_measure]
    change _ • (∫ z, P z * X z ∂rectangleMeasure Lx Ly) = 0
    have hprod : (∫ z, P z * X z ∂rectangleMeasure Lx Ly) =
        rectIntegral Lx Ly (fun a b => F a b * G a b) :=
      (rectIntegral_eq_product_integral Lx Ly (fun z => P z * X z) (cP.mul cX)).symm
    rw [hprod, h0, smul_zero]
  have all := closure_minimal range_zero closed
  rw [(denseRange_smoothPeriodicSobolevLinearJet Lx Ly).closure_range] at all
  exact all (mem_univ v)


set_option maxHeartbeats 1500000 in
/-- The time primitive proves homogeneous energy uniqueness for a fixed
nonnegative form whose null directions cannot have zero value coordinate. -/
private theorem periodic_heat_energy_zero_of_form {Lx Ly T : ℝ} (hT : 0 ≤ T)
    (A : periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly)
    (hA : ∀ w, 0 ≤ A w w)
    (hAk : ∀ (w : periodicSobolevH1 Lx Ly), w.val.1 = 0 → A w w = 0 → w = 0)
    (u : ℝ → PeriodicRectangleL2 Lx Ly) (g : ℝ → periodicSobolevH1 Lx Ly)
    (cu : ContinuousOn u (Icc 0 T)) (hu₀ : u 0 = 0)
    (ig : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (egu : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g s).val.1 = u s)
    (hw : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u t⟫_ℝ = -(∫ s in 0..t, A (g s) v)) :
    (∀ t ∈ Icc 0 T, u t = 0) ∧ g =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let P := (ContinuousLinearMap.fst ℝ E (E × E)).comp H.subtypeL
  let clamp (s : ℝ) := max 0 (min s T)
  let U := u ∘ clamp
  let D (t : ℝ) := ∫ s in 0..t, U s
  let G (t : ℝ) := ∫ s in 0..t, g s
  let _ : CompleteSpace H :=
    (Submodule.isClosed_topologicalClosure (R := ℝ) (M := E × E × E) _).completeSpace_coe
  have contClamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have clampMem (t : ℝ) : clamp t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩
  have eU {t : ℝ} (ht : t ∈ Icc 0 T) : U t = u t := by
    change u (max 0 (min t T)) = u t
    rw [min_eq_left ht.2,max_eq_right ht.1]
  have cU : Continuous U := cu.comp_continuous contClamp clampMem
  have iG : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (ig.integrable (by norm_num))
  have subTime {t : ℝ} (ht : t ∈ Icc 0 T) : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have gt {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable g volume 0 t := iG.mono_set (subTime ht)
  have eDG (t : ℝ) (ht : t ∈ Icc 0 T) : P (G t) = D t := by
    change P (∫ s in 0..t, g s) = ∫ s in 0..t, U s
    rw [← P.intervalIntegral_comp_comm (gt ht)]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    have he := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) egu
    filter_upwards [he,ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with s hg hs
    exact hg.trans (eU ⟨hs.1.le,hs.2.trans ht.2⟩).symm
  have weakG (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪D t,u t⟫_ℝ = -A (G t) (G t) := by
    rw [← eDG t ht]
    have H := hw t ht (G t)
    let L : periodicSobolevH1 Lx Ly →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (G t)).comp A
    have H' : (∫ s in 0..t, A (g s) (G t)) = A (G t) (G t) :=
      L.intervalIntegral_comp_comm (gt ht)
    rwa [H'] at H
  have dD (t : ℝ) : HasDerivAt D (U t) t :=
    intervalIntegral.integral_hasDerivAt_right (cU.intervalIntegrable _ _)
      cU.aestronglyMeasurable.stronglyMeasurableAtFilter cU.continuousAt
  have cD : Continuous D := Differentiable.continuous (fun t => (dD t).differentiableAt)
  have nonpos (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪D t,U t⟫_ℝ ≤ 0 := by
    rw [eU ht, weakG t ht]
    exact neg_nonpos.mpr (hA (G t))
  have ant : AntitoneOn (fun t => ‖D t‖ ^ 2) (Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (cD.norm.pow 2).continuousOn ?_ ?_
    · exact fun t _ => (dD t).norm_sq.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(dD t).norm_sq.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (nonpos t ⟨ht.1.le,ht.2.le⟩)
  have d0 (t : ℝ) (ht : t ∈ Icc 0 T) : D t = 0 := by
    have h := ant ⟨le_rfl,hT⟩ ht ht.1
    change ‖D t‖ ^ 2 ≤ ‖D 0‖ ^ 2 at h
    have dzero : D 0 = 0 := intervalIntegral.integral_same
    rw [dzero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact norm_eq_zero.mp (by nlinarith only [h, norm_nonneg (D t)])
  have intZero (t : ℝ) (ht : t ∈ Ioo 0 T) : u t = 0 := by
    have he : D =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact d0 s (Ioo_subset_Icc_self hs)
    have hd := (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq he
    exact (eU (Ioo_subset_Icc_self ht)).symm.trans ((dD t).unique hd)
  have uZero : ∀ t ∈ Icc 0 T, u t = 0 := by
    rcases hT.eq_or_lt with rfl | hT'
    · simp [hu₀]
    · have eq : EqOn U (fun _ => 0) (Ioo 0 T) := fun s hs =>
        (eU (Ioo_subset_Icc_self hs)).trans (intZero s hs)
      have H := eq.closure cU continuous_const
      rw [closure_Ioo hT'.ne] at H
      exact fun t ht => (eU ht).symm.trans (H ht)
  have gprimZero (t : ℝ) (ht : t ∈ Icc 0 T) : G t = 0 := by
    have H := weakG t ht
    rw [uZero t ht,inner_zero_right,zero_eq_neg] at H
    exact hAk (G t) ((eDG t ht).trans (d0 t ht)) H
  refine ⟨uZero,?_⟩
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) T) measurableSet_Ioo,
    ae_restrict_of_ae (s := Ioo (0 : ℝ) T) iG.ae_hasDerivAt_integral] with t ht hd
  have he : G =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact gprimZero s (Ioo_subset_Icc_self hs)
  have ht' : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT]
    exact Ioo_subset_Icc_self ht
  exact (hd ht' 0 left_mem_uIcc).unique ((hasDerivAt_const t (0 : H)).congr_of_eventuallyEq he)

/-- The homogeneous periodic heat equation with zero trace has only the
zero state and the zero Sobolev class. -/
theorem periodic_heat_energy_zero {Lx Ly T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → PeriodicRectangleL2 Lx Ly) (g : ℝ → periodicSobolevH1 Lx Ly)
    (cu : ContinuousOn u (Icc 0 T)) (hu₀ : u 0 = 0)
    (ig : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (egu : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g s).val.1 = u s)
    (hw : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u t⟫_ℝ = -(∫ s in 0..t, periodicHeatForm Lx Ly (g s) v)) :
    (∀ t ∈ Icc 0 T, u t = 0) ∧ g =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  refine periodic_heat_energy_zero_of_form hT (periodicHeatForm Lx Ly) ?_ ?_ u g cu hu₀ ig egu hw
  · intro w
    rw [periodicHeatForm_apply]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  · intro w h₀ hA
    rw [periodicHeatForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hA
    have hx : ‖w.val.2.1‖ = 0 := by nlinarith [norm_nonneg w.val.2.1, sq_nonneg ‖w.val.2.2‖]
    have hy : ‖w.val.2.2‖ = 0 := by nlinarith [norm_nonneg w.val.2.2, sq_nonneg ‖w.val.2.1‖]
    exact Subtype.ext (Prod.ext h₀ (Prod.ext (norm_eq_zero.mp hx) (norm_eq_zero.mp hy)))

set_option maxHeartbeats 1500000 in
private theorem periodic_heat_energy_unique_of_form {Lx Ly T : ℝ} (hT : 0 ≤ T)
    (A : periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly)
    (hA : ∀ w, 0 ≤ A w w)
    (hAk : ∀ (w : periodicSobolevH1 Lx Ly), w.val.1 = 0 → A w w = 0 → w = 0)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (u₁ u₂ : ℝ → PeriodicRectangleL2 Lx Ly) (g₁ g₂ : ℝ → periodicSobolevH1 Lx Ly)
    (c₁ : ContinuousOn u₁ (Icc 0 T)) (c₂ : ContinuousOn u₂ (Icc 0 T)) (h₁ : u₁ 0 = 0) (h₂ : u₂ 0 = 0)
    (i₁ : MemLp g₁ 2 (volume.restrict (Ioc 0 T))) (i₂ : MemLp g₂ 2 (volume.restrict (Ioc 0 T)))
    (e₁ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g₁ s).val.1 = u₁ s)
    (e₂ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g₂ s).val.1 = u₂ s)
    (w₁ : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u₁ t⟫_ℝ = ∫ s in 0..t, (f s - A (g₁ s)) v)
    (w₂ : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u₂ t⟫_ℝ = ∫ s in 0..t, (f s - A (g₂ s)) v) :
    EqOn u₁ u₂ (Icc 0 T) ∧ g₁ =ᵐ[volume.restrict (Ioc 0 T)] g₂ := by
  let H := periodicSobolevH1 Lx Ly
  let V := periodicSobolevHminusOne Lx Ly
  let _ : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (H →L[ℝ] ℝ))
  let _ : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (H →L[ℝ] ℝ))
  have ew : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ((g₁ - g₂) s).val.1 = (u₁ - u₂) s := by
    filter_upwards [e₁,e₂] with s h₁' h₂'
    change (g₁ s).val.1 - (g₂ s).val.1 = u₁ s - u₂ s
    rw [h₁',h₂']
  have weak : ∀ t ∈ Icc 0 T, ∀ v : H,
      ⟪v.val.1,(u₁ - u₂) t⟫_ℝ = -(∫ s in 0..t, A ((g₁ - g₂) s) v) := by
    intro t ht v
    let F (g : ℝ → H) := fun s => (f s - A (g s)) v
    have int (g : ℝ → H) (ig : MemLp g 2 (volume.restrict (Ioc 0 T))) :
        IntervalIntegrable (F g) volume 0 t := by
      let ev : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have iA : MemLp (A ∘ g) 2 (volume.restrict (Ioc 0 T)) :=
        ContinuousLinearMap.comp_memLp' (𝕜 := ℝ) (𝕜' := ℝ) (F := V) (σ := RingHom.id ℝ) A ig
      have iF : IntegrableOn (F g) (Ioc 0 T) volume := (ev.comp_memLp' (hf.sub iA)).integrable (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (iF.mono_set (Ioc_subset_Ioc_right ht.2))
    rw [Pi.sub_apply,inner_sub_right,w₁ t ht v,w₂ t ht v]
    change (∫ s in 0..t, F g₁ s) - (∫ s in 0..t, F g₂ s) = -(∫ s in 0..t, A ((g₁ - g₂) s) v)
    rw [← intervalIntegral.integral_sub (int g₁ i₁) (int g₂ i₂), ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [F,Pi.sub_apply,map_sub,sub_apply]
    ring
  obtain ⟨hu,hg⟩ := periodic_heat_energy_zero_of_form hT A hA hAk (u₁ - u₂) (g₁ - g₂) (c₁.sub c₂)
    (by rw [Pi.sub_apply,h₁,h₂,sub_zero]) (i₁.sub i₂) ew weak
  exact ⟨fun t ht => sub_eq_zero.mp (hu t ht), hg.mono (fun _ hs => sub_eq_zero.mp hs)⟩

set_option maxHeartbeats 1500000 in
/-- Uniqueness in the zero-trace energy class for periodic diffusion with
positive constant diffusivity and constant drift. -/
theorem periodic_diffusion_energy_unique {Lx Ly T : ℝ} (hx : 0 < Lx) (hT : 0 ≤ T)
    (κ β : ℝ) (hκ : 0 < κ)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (u₁ u₂ : ℝ → PeriodicRectangleL2 Lx Ly) (g₁ g₂ : ℝ → periodicSobolevH1 Lx Ly)
    (c₁ : ContinuousOn u₁ (Icc 0 T)) (c₂ : ContinuousOn u₂ (Icc 0 T)) (h₁ : u₁ 0 = 0) (h₂ : u₂ 0 = 0)
    (i₁ : MemLp g₁ 2 (volume.restrict (Ioc 0 T))) (i₂ : MemLp g₂ 2 (volume.restrict (Ioc 0 T)))
    (e₁ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g₁ s).val.1 = u₁ s)
    (e₂ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g₂ s).val.1 = u₂ s)
    (w₁ : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u₁ t⟫_ℝ = ∫ s in 0..t, (f s - periodicConstantDiffusionForm Lx Ly κ β 0 (g₁ s)) v)
    (w₂ : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u₂ t⟫_ℝ = ∫ s in 0..t, (f s - periodicConstantDiffusionForm Lx Ly κ β 0 (g₂ s)) v) :
    EqOn u₁ u₂ (Icc 0 T) ∧ g₁ =ᵐ[volume.restrict (Ioc 0 T)] g₂ := by
  let A := periodicConstantDiffusionForm Lx Ly κ β 0
  have eA (w : periodicSobolevH1 Lx Ly) : A w w = κ * (‖w.val.2.1‖ ^ 2 + ‖w.val.2.2‖ ^ 2) := by
    simp only [A, periodicConstantDiffusionForm_apply, periodicSobolevH1_inner_partialX_self hx.le,
      zero_mul, zero_add, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  refine periodic_heat_energy_unique_of_form hT A (fun w => ?_) (fun w h₀ hw => ?_)
    f hf u₁ u₂ g₁ g₂ c₁ c₂ h₁ h₂ i₁ i₂ e₁ e₂ w₁ w₂
  · rw [eA]
    exact mul_nonneg hκ.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [eA] at hw
    have hz := (mul_eq_zero.mp hw).resolve_left hκ.ne'
    have hX : ‖w.val.2.1‖ = 0 := by nlinarith [norm_nonneg w.val.2.1, sq_nonneg ‖w.val.2.2‖]
    have hY : ‖w.val.2.2‖ = 0 := by nlinarith [norm_nonneg w.val.2.2, sq_nonneg ‖w.val.2.1‖]
    exact Subtype.ext (Prod.ext h₀ (Prod.ext (norm_eq_zero.mp hX) (norm_eq_zero.mp hY)))

set_option maxHeartbeats 1500000 in
/-- The integrated weak heat equation with any given Bochner L² source
uniquely determines the zero-trace energy solution. -/
theorem periodic_heat_energy_unique {Lx Ly T : ℝ} (hT : 0 ≤ T)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (u₁ u₂ : ℝ → PeriodicRectangleL2 Lx Ly) (g₁ g₂ : ℝ → periodicSobolevH1 Lx Ly)
    (c₁ : ContinuousOn u₁ (Icc 0 T)) (c₂ : ContinuousOn u₂ (Icc 0 T)) (h₁ : u₁ 0 = 0) (h₂ : u₂ 0 = 0)
    (i₁ : MemLp g₁ 2 (volume.restrict (Ioc 0 T))) (i₂ : MemLp g₂ 2 (volume.restrict (Ioc 0 T)))
    (e₁ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g₁ s).val.1 = u₁ s)
    (e₂ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g₂ s).val.1 = u₂ s)
    (w₁ : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u₁ t⟫_ℝ = ∫ s in 0..t, (f s - periodicHeatForm Lx Ly (g₁ s)) v)
    (w₂ : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u₂ t⟫_ℝ = ∫ s in 0..t, (f s - periodicHeatForm Lx Ly (g₂ s)) v) :
    EqOn u₁ u₂ (Icc 0 T) ∧ g₁ =ᵐ[volume.restrict (Ioc 0 T)] g₂ := by
  exact periodic_heat_energy_unique_of_form hT (periodicHeatForm Lx Ly)
    (fun w => by rw [periodicHeatForm_apply]; exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
    (fun w h₀ hA => by
      rw [periodicHeatForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hA
      have hx : ‖w.val.2.1‖ = 0 := by nlinarith [norm_nonneg w.val.2.1, sq_nonneg ‖w.val.2.2‖]
      have hy : ‖w.val.2.2‖ = 0 := by nlinarith [norm_nonneg w.val.2.2, sq_nonneg ‖w.val.2.1‖]
      exact Subtype.ext (Prod.ext h₀ (Prod.ext (norm_eq_zero.mp hx) (norm_eq_zero.mp hy))))
    f hf u₁ u₂ g₁ g₂ c₁ c₂ h₁ h₂ i₁ i₂ e₁ e₂ w₁ w₂

end DufetelleMath.MathematicalFinance
