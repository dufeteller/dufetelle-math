/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeFibreIdentities
import LSV.StrongExistence.EntropyInitialGronwall
import Mathlib.Topology.Order.Compact

/-! Continuity and comparison properties of the spatial supremum bound
in (15.32). -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- A spatial supremum over a fixed compact set is continuous in time
when its integrand is jointly continuous on the closed cylinder. -/
theorem continuousOn_spatial_sup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Set X} {K : Set Y} (hK : IsCompact K) (F : X × Y → ℝ)
    (hF : ContinuousOn F (I ×ˢ K)) :
    ContinuousOn (fun t => sSup ((fun y => F (t,y)) '' K)) I := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G := fun (t : I) (y : K) => F ((t:X),(y:Y))
  have cG : Continuous (Function.uncurry G) :=
    hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun w => ⟨w.1.2,w.2.2⟩)
  have hc := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup (f := G) cG
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hc.congr
  intro t
  symm
  change sSup ((fun y => F ((t:X),y)) '' K) = sSup (G t '' univ)
  congr 1
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,mem_univ _,rfl⟩
  · rintro ⟨y,_,rfl⟩
    exact ⟨y,y.2,rfl⟩

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The time-dependent comparison coefficient in (15.32), with
spatial supremum norms over one period. -/
def relativeComparisonBound (t : ℝ) : ℝ :=
  let Z := Icc (0:ℝ) Lx ×ˢ Icc 0 Ly
  let P := fun z => p.density (t,z)
  let D := d t
  1+sSup ((fun z => |partialX P z/P z|) '' Z)+
    sSup ((fun z => |partialX D.V z/D.V z|) '' Z)+
    sSup ((fun x => |deriv D.a x/D.a x|) '' Icc 0 Lx)+
    sSup ((fun z => |partialY D.classicalMixedKernel z+D.classicalMixedKernel z*(partialY P z/P z)|) '' Z)

/-- The book's comparison bound is continuous and controls all four
of the classical quantities that enter the fibre estimates. -/
theorem relativeComparisonBound_regular (hT : 0 < T) (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly) :
    ContinuousOn p.relativeComparisonBound (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      1 ≤ p.relativeComparisonBound t ∧
      (∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |partialX (fun w => p.density (t,w)) z/p.density (t,z)| ≤
        p.relativeComparisonBound t) ∧
      (∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |partialX (d t).V z/(d t).V z| ≤ p.relativeComparisonBound t) ∧
      (∀ x ∈ Icc 0 Lx, |deriv (d t).a x/(d t).a x| ≤ p.relativeComparisonBound t) ∧
      (∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |partialY (d t).classicalMixedKernel z+(d t).classicalMixedKernel z*
        (partialY (fun w => p.density (t,w)) z/p.density (t,z))| ≤ p.relativeComparisonBound t) := by
  let Z := Icc (0:ℝ) Lx ×ˢ Icc 0 Ly
  let A := Icc (0:ℝ) Lx
  let R := Icc (0:ℝ) T ×ˢ Z
  let PA := Icc (0:ℝ) T ×ˢ A
  let F := fun w : ℝ × (ℝ × ℝ) => |partialX (fun z => p.density (w.1,z)) w.2/p.density w|
  let L := fun w : ℝ × (ℝ × ℝ) => |partialX (d w.1).V w.2/(d w.1).V w.2|
  let D := fun w : ℝ × ℝ => |deriv (d w.1).a w.2/(d w.1).a w.2|
  let J := fun w : ℝ × (ℝ × ℝ) => |partialY (d w.1).classicalMixedKernel w.2+
    (d w.1).classicalMixedKernel w.2*(partialY (fun z => p.density (w.1,z)) w.2/p.density w)|
  have hs : R ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have ha : PA ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have hP : ∀ w ∈ R, p.density w ≠ 0 := fun w hw => (p.positive w.1 hw.1 w.2).ne'
  have cf : ContinuousOn F R := (hj.partialX.div p.continuous_density hP).abs
  have cg := hj.partialY.div p.continuous_density hP
  have cvx := (continuousOn_spatial_fderiv hT (hd.variance.of_le (by simp)) (1,0)).mono hs
  have cv := hd.variance.continuousOn.mono hs
  have cl : ContinuousOn L R := (cvx.div cv (fun w _ => ((d w.1).pV w.2).ne')).abs
  have cax := (continuousOn_spatial_fderiv hT (hd.price.of_le (by simp)) 1).mono ha
  have ca := hd.price.continuousOn.mono ha
  have cd : ContinuousOn D PA := (cax.div ca (fun w _ => ((d w.1).pa w.2).ne')).abs
  have cKy := (continuousOn_spatial_fderiv hT (hd.mixedKernel.of_le (by simp)) (0,1)).mono hs
  have cK := hd.mixedKernel.continuousOn.mono hs
  have cj : ContinuousOn J R := (cKy.add (cK.mul cg)).abs
  have nZ : Z.Nonempty := ⟨(0,0),⟨le_rfl,hx⟩,⟨le_rfl,hy⟩⟩
  have nA : A.Nonempty := ⟨0,le_rfl,hx⟩
  have kZ : IsCompact Z := isCompact_Icc.prod isCompact_Icc
  have kA : IsCompact A := isCompact_Icc
  refine ⟨((((continuousOn_const.add (continuousOn_spatial_sup kZ F cf)).add
    (continuousOn_spatial_sup kZ L cl)).add (continuousOn_spatial_sup kA D cd)).add
    (continuousOn_spatial_sup kZ J cj)),?_⟩
  intro t ht
  have b (X : Type) [TopologicalSpace X] (K : Set X) (kK : IsCompact K) (nK : K.Nonempty)
      (G : ℝ × X → ℝ) (cG : ContinuousOn G (Icc 0 T ×ˢ K)) (nn : ∀ x, 0 ≤ G (t,x)) :
      0 ≤ sSup ((fun x => G (t,x)) '' K) ∧
      ∀ x ∈ K, G (t,x) ≤ sSup ((fun x => G (t,x)) '' K) := by
    have hc : ContinuousOn (fun x => G (t,x)) K :=
      cG.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx' => ⟨ht,hx'⟩)
    obtain ⟨x,hx',he,hxmax⟩ := kK.exists_sSup_image_eq_and_ge nK hc
    exact ⟨he ▸ nn x,fun y hy' => he ▸ hxmax y hy'⟩
  have fn (x : ℝ × ℝ) : 0 ≤ F (t,x) := abs_nonneg _
  have ln (x : ℝ × ℝ) : 0 ≤ L (t,x) := abs_nonneg _
  have dn (x : ℝ) : 0 ≤ D (t,x) := abs_nonneg _
  have jn (x : ℝ × ℝ) : 0 ≤ J (t,x) := abs_nonneg _
  obtain ⟨f₀,fbd⟩ := b (ℝ × ℝ) Z kZ nZ F cf fn
  obtain ⟨l₀,lbd⟩ := b (ℝ × ℝ) Z kZ nZ L cl ln
  obtain ⟨d₀,dbd⟩ := b ℝ A kA nA D cd dn
  obtain ⟨j₀,jbd⟩ := b (ℝ × ℝ) Z kZ nZ J cj jn
  have he : p.relativeComparisonBound t=
      1+sSup ((fun x => F (t,x)) '' Z)+sSup ((fun x => L (t,x)) '' Z)+
        sSup ((fun x => D (t,x)) '' A)+sSup ((fun x => J (t,x)) '' Z) := rfl
  refine ⟨by linarith only [he,f₀,l₀,d₀,j₀],?_,?_,?_,?_⟩
  · intro z hz
    exact (fbd z hz).trans (by linarith only [he,l₀,d₀,j₀])
  · intro z hz
    exact (lbd z hz).trans (by linarith only [he,f₀,d₀,j₀])
  · intro x hx'
    exact (dbd x hx').trans (by linarith only [he,f₀,l₀,j₀])
  · intro z hz
    exact (jbd z hz).trans (by linarith only [he,f₀,l₀,d₀])

/-- The relative entropy rate with the initial trace gives (15.37) with
the exact spatial supremum function from (15.32). -/
theorem weak_relative_entropy_of_initial_rate (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
    (p₁ : PeriodicFisherDensity T Lx Ly) (p₀ : ℝ × ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) :
    let R := fun t => ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p.density (t,z)) ∂rectangleMeasure Lx Ly
    let R₀ := ∫ z, p₀ z*Real.log (p₀ z/p.density (0,z)) ∂rectangleMeasure Lx Ly
    (∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Iio T → (∀ t, 0 ≤ β t) →
      -(∫ t, R t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)-R₀*β 0 ≤
        ∫ t, (C*(p.relativeComparisonBound t)^2*R t)*β t ∂activeTimeMeasure T) →
    ∀ᵐ t ∂activeTimeMeasure T, R t ≤ R₀*Real.exp (C*(∫ s in 0..t, (p.relativeComparisonBound s)^2)) := by
  intro R R₀ h
  let k := fun t => C*(p.relativeComparisonBound t)^2
  have hc := (p.relativeComparisonBound_regular hT hx.le hy.le hd hj).1
  have ck : ContinuousOn k (Icc 0 T) := (hc.pow 2).const_mul C
  have iR : Integrable R (activeTimeMeasure T) :=
    (p.weak_relative_entropy_integrable p₁ hT.le hx.le hy).2.integral_prod_left
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ck
  have ht : ∀ᵐ t ∂activeTimeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hw => Ioc_subset_Icc_self hw)
  have hk : AEStronglyMeasurable k (activeTimeMeasure T) :=
    (ck.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have ik : Integrable k (activeTimeMeasure T) :=
    (integrable_const B).mono' hk (ht.mono hB)
  have hi := entropy_gronwall_initial_trace hT R k R₀ iR ik (iR.bdd_mul hk (ht.mono hB))
    (ae_of_all _ (fun t => mul_nonneg hC (sq_nonneg _))) h
  exact hi.mono (fun t ht => by simpa only [k,intervalIntegral.integral_const_mul] using ht)

end ClassicalCalibratedPeriodicSolution
end LSV
