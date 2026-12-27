/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Generator

/-!
# The vector field of the corrected moments

A common realization is only used for the scalar marginal. The initial
factor can have any joint law with the initial price. The evolution uses
no hypothesized solution of a two-dimensional equation.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}

structure Coupling (d : Data) (μ : ProbabilityMeasure (ℝ × ℝ))
    (Ω : Type*) [MeasurableSpace Ω] where
  ν : ProbabilityMeasure Ω
  w : Ω → ℝ × ℝ
  mw : Measurable w
  joint : (ν : Measure Ω).map w = (μ : Measure (ℝ × ℝ))
  Q : ℝ → ProbabilityMeasure ℝ
  X : ℝ → Ω → ℝ
  borel : Measurable (Function.uncurry X)
  continuous : ∀ o, Continuous (fun t => X t o)
  initial : ∀ᵐ o ∂(ν : Measure Ω), X 0 o = (w o).1
  price : ∀ t, (ν : Measure Ω).map (X t) = (Q t : Measure ℝ)

abbrev State (d : Data) (ι : Type) := Ioc (0:ℝ) d.T × (ι → ℝ)

namespace Coupling
variable (Z : Coupling d μ Ω)

theorem measurable (t : ℝ) : Measurable (Z.X t) :=
  Z.borel.comp (measurable_const.prodMk measurable_id)

def integrate (f : Inputs d ι → ℝ) (s : State d ι) :=
  ∫ x, f (s.1,s.2,x) ∂(Z.Q s.1 : Measure ℝ)

theorem integrate_measurable {f : Inputs d ι → ℝ} (hf : Regular f) :
    Measurable (Z.integrate f) := by
  let g (w : State d ι × Ω) := f (w.1.1,w.1.2,Z.X w.1.1 w.2)
  have he (s : State d ι) : Z.integrate f s = ∫ o, g (s,o) ∂(Z.ν : Measure Ω) := by
    have hm : Measurable (fun x => f (s.1,s.2,x)) :=
      hf.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [integrate,← Z.price,integral_map (Z.measurable _).aemeasurable hm.aestronglyMeasurable]
  have hg : Measurable g := hf.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (Z.borel.comp
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))))
  rw [funext he]
  exact (hg.stronglyMeasurable.integral_prod_right').measurable

theorem integrate_continuous {f : Inputs d ι → ℝ} (hf : Regular f) (t : Ioc (0:ℝ) d.T) :
    Continuous (fun v => Z.integrate f (t,v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  obtain ⟨C,_,hb⟩ := hf.bounded (‖v‖+1)
  have hm (a : ι → ℝ) : Measurable (fun x => f (t,a,x)) :=
    hf.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine continuousAt_of_dominated (F := fun a x => f (t,a,x))
    (.of_forall fun a => (hm a).aestronglyMeasurable) ?_
    (integrable_const C) (ae_of_all _ fun x => (hf.continuous _ x).continuousAt)
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖v‖ < ‖v‖+1 by linarith))] with a ha
  exact ae_of_all _ fun x => hb (t,a,x) ha.le

theorem integrate_bounded {f : Inputs d ι → ℝ} (hf : Regular f) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : State d ι, ‖s.2‖ ≤ M → ‖Z.integrate f s‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.bounded M
  refine ⟨C,hC,fun s hs => ?_⟩
  have he := norm_integral_le_of_norm_le_const (μ := (Z.Q s.1 : Measure ℝ))
    (f := fun x => f (s.1,s.2,x)) (ae_of_all _ fun x => h (s.1,s.2,x) hs)
  simpa only [integrate,probReal_univ,mul_one] using he

end Coupling

namespace Stage
variable (A : Stage P ι) (Z : Coupling d μ Ω)

def system (t : Ioc (0:ℝ) d.T) := (A.atTime t).problem (Z.Q t)

structure Projection (A : Stage P ι) (Z : Coupling d μ Ω) (ε : ℝ) where
  θ : State d ι → ι → ℝ
  continuous : Continuous θ
  corrected : ∀ s, Interval.corrected (A.system Z s.1).raw ε (θ s) = s.2
  bound : ∀ s, ε * ‖θ s‖ ≤ ‖s.2‖ + ‖fun i => ‖A.test i‖‖
  value : ∀ s, (A.system Z s.1).dual ε s.2 (θ s) =
    (A.system Z s.1).free ((A.system Z s.1).density (θ s)) + ε/2 * ∑ i, (θ s i)^2
  maximum : ∀ s a, (A.system Z s.1).dual ε s.2 a ≤ (A.system Z s.1).dual ε s.2 (θ s)

variable (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {ε : ℝ} (hε : 0 < ε)
include hL hε in
theorem projection : Nonempty (Projection A Z ε) := by
  choose a ha hb _ _ _ hv hm _ using fun s : State d ι =>
    (A.atTime s.1).optimality (Z.Q s.1) hL hε s.2
  refine ⟨⟨a,?_,ha,hb,hv,fun s b => (hm s b).1⟩⟩
  apply Problem.continuous_optimizer (fun s : State d ι => A.system Z s.1) hε
    (fun s => (A.atTime s.1).admissible (Z.Q s.1) hL) _ continuous_snd ha
  intro b
  exact A.moving_raw (Z.ν : Measure Ω) (fun s : State d ι => Z.Q s.1)
    (fun s => Z.X s.1) continuous_fst (fun _ => Z.measurable _)
    (fun o => (Z.continuous o).comp (continuous_subtype_val.comp continuous_fst))
    (fun _ => Z.price _) b

namespace Projection
variable {A Z} (J : Projection A Z ε) (φ : ι → smoothCompactTests)
  (B : Bounds P D) (H : Target d)

def field (s : State d ι) (i : ι) := Z.integrate (A.generator (φ i)) (s.1,J.θ s)

include hL B H in
theorem measurable : Measurable (J.field φ) := by
  apply Measurable.of_eval
  intro i
  exact (Z.integrate_measurable (A.generator_regular hL B H (φ i))).comp
    (measurable_fst.prodMk J.continuous.measurable)

include hL B H in
theorem continuous_at (t : Ioc (0:ℝ) d.T) : Continuous (fun v => J.field φ (t,v)) := by
  apply continuous_pi
  intro i
  exact (Z.integrate_continuous (A.generator_regular hL B H (φ i)) t).comp
    (J.continuous.comp (continuous_const.prodMk continuous_id))

include hL hε B H in
theorem bounded (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : State d ι, ‖s.2‖ ≤ R → ‖J.field φ s‖ ≤ C := by
  let M := (R + ‖fun i => ‖A.test i‖‖)/ε
  choose c _ hc using fun i => Z.integrate_bounded (A.generator_regular hL B H (φ i)) M
  refine ⟨‖c‖,norm_nonneg _,fun s hs => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  intro i
  have h : ‖J.θ s‖ ≤ M := (le_div_iff₀' hε).mpr
    ((J.bound s).trans (add_le_add hs le_rfl))
  exact (hc i (s.1,J.θ s) h).trans ((le_abs_self _).trans (norm_le_pi_norm c i))

end Projection
end Stage
end
end LSV.Calibration.V5
