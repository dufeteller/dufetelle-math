/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR
import LSV.Calibration.V5.CallPrices
import LSV.Calibration.V5.Logarithmic

/-! Audit all declarations in the new modules and exercise the public API. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let modules := env.allImportedModuleNames
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut modCount : Nat := 0
  for h : i in [:modules.size] do
    if (`LSV.Calibration.CIR).isPrefixOf modules[i] then
      modCount := modCount + 1
      for info in env.header.moduleData[i]!.constants do
        count := count + 1
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          thms := thms + 1
        for dependency in ← collectAxioms info.name do
          unless allowed.contains dependency do
            throwError "{info.name} uses an unexpected axiom {dependency}"
  if thms == 0 then throwError "No CIR proofs loaded"
  logInfo m!"Audited {count} declarations including {thms} theorems in {modCount} CIR modules"

open MeasureTheory LSV LSV.Calibration.CIR
set_option autoImplicit false

#print axioms LSV.Calibration.CIR.Sequence.Limit.Energy.loss_limit
#print axioms LSV.Calibration.CIR.Sequence.Limit.Fibre.loss_bounds
#print axioms LSV.Calibration.CIR.Sequence.limit_exists
#print axioms LSV.Calibration.CIR.Sequence.Limit.generator_fluxes
#print axioms LSV.Calibration.CIR.Sequence.Limit.balance
#print axioms LSV.Calibration.CIR.FactorEquation.transition
#print axioms LSV.Calibration.CIR.FactorEquation.inverse_moment
#print axioms LSV.Calibration.CIR.FactorEquation.small_ball
#print axioms LSV.Calibration.CIR.FactorEquation.occupation
#print axioms LSV.Calibration.CIR.FactorEquation.trace
#print axioms LSV.Calibration.CIR.Profile.score_mean
#print axioms LSV.Calibration.CIR.Profile.inverse_mean_bound
#print axioms LSV.Calibration.CIR.Profile.compensation
#print axioms LSV.Calibration.CIR.Profile.integrated_error

namespace CIRClient

def critical : Parameters := ⟨1,2,2,by norm_num,by norm_num,by norm_num⟩
def accessible : Parameters := ⟨1,1,2,by norm_num,by norm_num,by norm_num⟩

example {T t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
    (h : FactorEquation critical T Q) (ht : t ∈ Set.Ioc 0 T) :
    ¬ Integrable (fun y => y⁻¹) (Q t : Measure ℝ) := by
  rw [(h.transition ht).inverse_first]
  norm_num [Parameters.ν,critical]

example {T t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
    (h : FactorEquation accessible T Q) (ht : t ∈ Set.Ioc 0 T) :
    Integrable (fun y => y^(-(1/4:ℝ))) (Q t : Measure ℝ) ∧
      ¬ Integrable (fun y => y^(-(1/2:ℝ))) (Q t : Measure ℝ) := by
  rw [h.inverse_moment ht (by norm_num : (0:ℝ) ≤ 1/4),
    h.inverse_moment ht (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num [Parameters.ν,accessible]

example (P : Profile (1/2)) {r : ℝ} (hr : 0 < r) :
    P.loss r ≤ 8*r * P.edge r := by
  refine (P.compensated_approx hr).trans_eq ?_
  ring

end CIRClient

#print axioms LSV.Calibration.CIR.Potential.choose_exponents
#print axioms LSV.Calibration.CIR.Slice.root
#print axioms LSV.Calibration.CIR.Slice.optimality
#print axioms LSV.Calibration.CIR.Variation.psi
#print axioms LSV.Calibration.CIR.Stage.corrected_unique
#print axioms LSV.Calibration.CIR.Stage.maximum
#print axioms LSV.Calibration.CIR.Stage.moving_optimizer

namespace CIRClient

/-- A rank-one family with a redundant zero test, shape 1/2 and b = 4.
The weight vanishes at zero and the partition lies strictly above its threshold. -/
noncomputable def weighted : Stage (Fin 1) :=
  ⟨accessible,Potential.weighted (α := 2/5) (b := 4) (by norm_num) (by norm_num)
    (by norm_num),fun _ => 0⟩

example (z : Inputs (Fin 1)) :
    (weighted.slice z).F 0 < (weighted.slice z).psi ∧
      (∫ y, (weighted.slice z).u y ∂ray) = 1 :=
  ⟨(weighted.slice z).admissible rfl,(weighted.slice z).probability⟩

example (Q : ProbabilityMeasure ℝ) (t : Set.Ioi (0:ℝ)) (m : Fin 1 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃! v, Interval.corrected (weighted.raw Q t) ε v = m :=
  weighted.corrected_unique Q t m hε

end CIRClient

#print axioms LSV.Calibration.CIR.Stage.generator_eq
#print axioms LSV.Calibration.CIR.Stage.optimized_energy
#print axioms LSV.Calibration.CIR.Stage.entry
#print axioms LSV.Calibration.CIR.finite_rank_local
#print axioms LSV.Calibration.CIR.finite_rank_global

namespace CIRClient

noncomputable def atZero : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨Measure.dirac (0,0), by infer_instance⟩

theorem zero_initial (U : Potential) : U.Initial atZero := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  rw [Potential.Initial,he]
  exact ⟨by simp,integrable_dirac (by simp)⟩

set_option maxHeartbeats 850000 in
example (D : Market) (φ : Fin 3 → smoothCompactTests) :
    ∃ Z : Calibration.V5.Coupling (D.data accessible) atZero
        (Calibration.V5.PriceSpace (D.data accessible)),
      Calibration.V5.PriceEquation D.a D.T Z.Q ∧
      let A : Stage (Fin 3) := ⟨accessible,weighted.U,φ⟩
      let J : Scheme (Fin 3) _ atZero := ⟨A,D,2,by norm_num,1/3,by norm_num,Z⟩
      ∃ u : ℝ → Fin 3 → ℝ, Continuous u ∧ u 0 = A.initial atZero ∧ J.Solves u D.T := by
  obtain ⟨Z,hZ,h⟩ := finite_rank_global D accessible atZero
  have hi := zero_initial weighted.U
  obtain ⟨u,hu,h₀,he,_⟩ := h (Fin 3) φ weighted.U hi 2 (by norm_num) (1/3) (by norm_num)
  exact ⟨Z,hZ,u,hu,h₀,he⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Weighted.derivatives
#print axioms LSV.Calibration.CIR.Weighted.lyapunov
#print axioms LSV.Calibration.CIR.weighted_potential
#print axioms LSV.Calibration.CIR.plain_potential

namespace CIRClient

example (μ : ProbabilityMeasure (ℝ × ℝ))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ U : Potential, U.mode = Mode.plain ∧ U.Initial μ ∧
      (∫ w, U.U w.2 ∂(μ : Measure (ℝ × ℝ))) ≤ 2 + ∫ w, w.2 ∂(μ : Measure (ℝ × ℝ)) := by
  obtain ⟨S,hS,hb,_⟩ := plain_potential hy hi
  exact ⟨S.potential,rfl,hS,hb⟩

example : ∃ C c : ℝ, 0 < c ∧ ∀ y > 0,
    accessible.generator y (Weighted.first (2/5) 4 y) (Weighted.second (2/5) 4 y) ≤
      C - c*Weighted.R (2/5) 4 y :=
  Weighted.lyapunov accessible (by norm_num) (by norm_num [Parameters.ν,accessible])
    (by norm_num)

end CIRClient

#print axioms LSV.Calibration.CIR.Score.derivative
#print axioms LSV.Calibration.CIR.Score.moments
#print axioms LSV.Calibration.CIR.Center.identities
#print axioms LSV.Calibration.CIR.Center.price_bound
#print axioms LSV.Calibration.CIR.Slice.ratio_power
#print axioms LSV.Calibration.CIR.Score.weighted_source

namespace CIRClient

example (w : Inputs (Fin 1)) :
    (weighted.slice w).ratio^(11/10:ℝ) ≤
      ((2:ℝ)^(4:ℝ)*2)^((11/10:ℝ)/4) *
        (weighted.slice w).total (2/5) 4^((11/10:ℝ)*(1+1/(2/5))/4) := by
  apply Slice.ratio_power _ rfl (by norm_num) (by norm_num) _ (by norm_num)
  exact ((weighted.slice w).radial
    (by norm_num [Stage.slice,weighted,Parameters.ν,accessible]) (by norm_num)).1

end CIRClient

#print axioms LSV.Calibration.CIR.Variation.inverse_envelope
#print axioms LSV.Calibration.CIR.Stage.psi_hessian
#print axioms LSV.Calibration.CIR.Stage.thermal_diff
#print axioms LSV.Calibration.CIR.Stage.regularity
#print axioms LSV.Calibration.CIR.Curve.log_biased_diff
#print axioms LSV.Calibration.CIR.Curve.root_energy

namespace CIRClient

example (t : Set.Ioi (0:ℝ)) (v : Fin 1 → ℝ) (x : ℝ) :
    let C := weighted.horizontal t v
    let F := C.center x (by rfl)
    F.X = ∫ y, 4*(C.S x).mode.w y * (deriv (fun z => C.root z y) x)^2 ∂ray ∧
      Center.biased (C.S x) (fun y => F.H y*(F.H y-F.d)) = F.X + F.Z := by
  intro C F
  exact ⟨C.root_energy x rfl,F.identities.2.2⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Price.equation
#print axioms LSV.Calibration.CIR.Stage.test_dyy
#print axioms LSV.Calibration.CIR.Stage.average_production
#print axioms LSV.Calibration.CIR.Weighted.barrier
#print axioms LSV.Calibration.CIR.Plain.Scales.barrier
#print axioms LSV.Calibration.CIR.Scheme.energy_identity

namespace CIRClient

noncomputable def boundaryBarrier : Barrier weighted.P weighted.U :=
  Weighted.barrier accessible (α := 2/5) (b := 4) (by norm_num)
    (by norm_num [accessible,Parameters.ν]) (by norm_num)

example (D : Market) (Ω : Type) [MeasurableSpace Ω]
    (Z : Calibration.V5.Coupling (D.data accessible) atZero Ω)
    (hq : Calibration.V5.PriceEquation D.a D.T Z.Q) :
    let J : Scheme (Fin 1) Ω atZero := ⟨weighted,D,2,by decide,1,one_pos,Z⟩
    ∃ u, Continuous u ∧ J.Solves u D.T ∧ ∀ s t : D.Time, s.val ≤ t.val →
      J.energy u t - J.energy u s =
        ∫ r in Set.Ioc s.val t.val, J.extend (J.dissipationRate boundaryBarrier u) r := by
  intro J
  obtain ⟨u,hu,_,he⟩ := J.global_evolution
  exact ⟨u,hu,he,fun s t h => (J.energy_increment boundaryBarrier u hq hu he s t h).2⟩

example (S : Plain.Scales) (z : ℝ) (hz : 0 < z) :
    HasDerivAt S.first ((S.barrier critical).curvature z) z :=
  (S.barrier critical).second _ hz

end CIRClient

#print axioms LSV.Calibration.CIR.Score.weighted_price
#print axioms LSV.Calibration.CIR.Score.plain_price
#print axioms LSV.Calibration.CIR.Score.TimeScore.flux_derivative
#print axioms LSV.Calibration.CIR.Score.TimeScore.price

namespace CIRClient

example (D : Market) (μ : ProbabilityMeasure (ℝ × ℝ)) (B : ℝ × ℝ → ℝ)
    (h : Score.TimeScore D.T ((D.target accessible).prices μ) B)
    (S : Plain.Scales) (φ : Fin 3 → smoothCompactTests) :
    let Q := (D.target accessible).prices μ
    let A : Stage (Fin 3) := ⟨accessible,S.potential,φ⟩
    ∀ᵐ s ∂volume.restrict (Set.Ioc 0 D.T), ∀ (t : Set.Ioi (0:ℝ)) (v : Fin 3 → ℝ),
      (∫ x, A.pricePart t v (D.a (s,x)) x ∂(Q s : Measure ℝ)) =
        -(∫ x, D.a (s,x)*(A.horizontal t v).X x ∂(Q s : Measure ℝ))/2 +
          ∫ x, B (s,x)*A.logMean t v x ∂(Q s : Measure ℝ) := by
  intro Q A
  obtain ⟨_,q,hQ⟩ := (D.target accessible).scalar_proposition μ
  filter_upwards [h.price (D.target accessible) hQ.equation] with s hs t v
  exact (hs _ A rfl t v).2.2

end CIRClient

#print axioms LSV.Calibration.CIR.Variation.polynomial_envelope
#print axioms LSV.Calibration.CIR.Stage.vertical_parts
#print axioms LSV.Calibration.CIR.Stage.factor_formula
#print axioms LSV.Calibration.CIR.Stage.weighted_production
#print axioms LSV.Calibration.CIR.Stage.plain_production
#print axioms LSV.Calibration.CIR.Stage.absorb_cross
#print axioms LSV.Calibration.CIR.Stage.absorb_edge
#print axioms LSV.Calibration.CIR.Stage.time_score_cost

namespace CIRClient

example (w : Inputs (Fin 1)) :
    weighted.cross w boundaryBarrier ^ 2 ≤
      weighted.M w * weighted.X w * weighted.I w boundaryBarrier :=
  weighted.cross_bound w boundaryBarrier
    (Weighted.polynomial accessible (α := 2/5) (b := 4) (by norm_num)
      (by norm_num [accessible,Parameters.ν]) (by norm_num))

example (S : Plain.Scales) (φ : Fin 3 → smoothCompactTests) (w : Inputs (Fin 3)) :
    let A : Stage (Fin 3) := ⟨accessible,S.potential,φ⟩
    (A.M w)⁻¹ ≤ 4*A.I w (S.barrier accessible) := by
  intro A
  have he := A.inverse_cost w (S.barrier accessible) (S.polynomial accessible) rfl
  have hh : A.P.ν = 1/2 := by norm_num [A,accessible,Parameters.ν]
  rw [hh] at he
  exact he.trans_eq (by ring)

end CIRClient

#print axioms LSV.Calibration.CIR.Stage.fractional_moment
#print axioms LSV.Calibration.CIR.Stage.weighted_young
#print axioms LSV.Calibration.CIR.Stage.plain_young
#print axioms LSV.Calibration.CIR.Stage.weighted_budget
#print axioms LSV.Calibration.CIR.Stage.absorb_source
#print axioms LSV.Calibration.CIR.Scheme.initial_discount
#print axioms LSV.Calibration.CIR.weighted_uniform

namespace CIRClient

/- All ranks for a factor starting from zero with shape one half. -/
set_option maxHeartbeats 850000 in
example (D : Market) :
    ∃ (α : ℝ) (hα : 0 < α) (ha : α < min accessible.ν 1) (K : ℝ),
      let U := Potential.weighted hα (lt_min_iff.mp ha).2 (by norm_num : (2:ℝ) ≤ 4)
      let B := Weighted.barrier accessible hα ha (by norm_num : (2:ℝ) ≤ 4)
      ∀ (n : ℕ) (φ : Fin n → smoothCompactTests),
        ∃ (Z : Calibration.V5.Coupling (D.data accessible) atZero
          (Calibration.V5.PriceSpace (D.data accessible))) (u : ℝ → Fin n → ℝ),
          let A : Stage (Fin n) := ⟨accessible,U,φ⟩
          let J : Scheme (Fin n) _ atZero := ⟨A,D,2,by decide,1/(n+1),by positivity,Z⟩
          J.Solves u D.T ∧ ∀ t : D.Time, J.stock u t +
            (∫ s in Set.Ioc 0 D.T, J.weightedDrain u B α 4 s) ≤ K := by
  obtain ⟨Z,α,hα,ha,_,K,_,_,_,_,h⟩ := weighted_uniform D accessible (μ := atZero) (b := 4)
    (by norm_num [accessible,Parameters.ν]) (zero_initial weighted.U).1
    (by change Integrable _ (Measure.dirac ((0,0) : ℝ × ℝ)); exact integrable_dirac (by simp))
  refine ⟨α,hα,ha,K,fun n φ => ?_⟩
  obtain ⟨u,_,_,hs,_,hb⟩ := h (Fin n) φ (1/(n+1)) (by positivity)
  exact ⟨Z,u,hs,hb⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Stage.mixed_integral
#print axioms LSV.Calibration.CIR.Stage.spatial_reaction
#print axioms LSV.Calibration.CIR.Stage.signed_budget
#print axioms LSV.Calibration.CIR.Stage.temporal_budget
#print axioms LSV.Calibration.CIR.Scheme.plain_horizon
#print axioms LSV.Calibration.CIR.plain_uniform

namespace CIRClient

open scoped NNReal
set_option maxHeartbeats 850000 in
example (D : Market) {K : ℝ≥0} (hr : D.Spatial K) {β : ℝ × ℝ → ℝ}
    (hβ : Score.TimeScore D.T ((D.target accessible).prices atZero) β) :
    ∃ (Z : Calibration.V5.Coupling (D.data accessible) atZero
          (Calibration.V5.PriceSpace (D.data accessible))) (S : Plain.Scales) (L : ℝ),
      ∀ (n : ℕ) (φ : Fin n → smoothCompactTests),
        let A : Stage (Fin n) := ⟨accessible,S.potential,φ⟩
        let J : Scheme (Fin n) _ atZero := ⟨A,D,2,by decide,1/(n+1),by positivity,Z⟩
        ∃ u : ℝ → Fin n → ℝ, J.Solves u D.T ∧ ∀ t : D.Time, J.stock u t +
          (∫ s in Set.Ioc 0 D.T, J.plainDrain u (S.barrier accessible) s) ≤ L := by
  obtain ⟨Z,S,_,_,_,_,h⟩ := plain_uniform D accessible hr (zero_initial weighted.U).1
    (by change Integrable _ (Measure.dirac ((0,0) : ℝ × ℝ)); exact integrable_dirac (by simp)) hβ
  obtain ⟨L,_,hh⟩ := h 2 le_rfl
  refine ⟨Z,S,L,fun n φ => ?_⟩
  obtain ⟨u,_,_,hs,_,hb⟩ := hh (Fin n) φ (1/(n+1)) (by positivity)
  exact ⟨u,hs,hb⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Stage.joint_fst
#print axioms LSV.Calibration.CIR.Stage.joint_potential
#print axioms LSV.Calibration.CIR.Sequence.weighted_exists
#print axioms LSV.Calibration.CIR.Sequence.plain_exists
#print axioms LSV.Calibration.CIR.Sequence.first_tail
#print axioms LSV.Calibration.CIR.Sequence.narrow_limit
#print axioms LSV.Calibration.CIR.Sequence.strip_budget
#print axioms LSV.Calibration.CIR.Sequence.lowMass_strip

namespace CIRClient

open scoped Topology
open Filter
set_option maxHeartbeats 850000 in
example (D : Market) :
    ∃ (φ : ℕ → smoothCompactTests) (F : Calibration.CIR.Sequence D accessible atZero φ)
      (σ : ℕ → ℕ) (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)), StrictMono σ ∧
      ContinuousOn ν (Set.Icc 0 D.T) ∧ ν 0 = atZero ∧
      (∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t))) ∧
      ∀ n : ℕ, ∀ r > 0, (∫ s in Set.Icc (D.T/2) D.T, F.lowMass n r s) ≤
        r^F.α * F.stripCap (D.T/2) := by
  obtain ⟨φ,hφ⟩ := Calibration.V5.Tests.exists_core
  obtain ⟨F,_,_,_⟩ := Calibration.CIR.Sequence.weighted_exists D accessible φ (b := 4)
    (by norm_num [accessible,Parameters.ν]) (zero_initial weighted.U).1
    (by change Integrable _ (Measure.dirac ((0,0) : ℝ × ℝ)); exact integrable_dirac (by simp))
  obtain ⟨σ,hσ,ν,hc,h₀,_,_,hn⟩ := F.narrow_limit hφ
  exact ⟨φ,F,σ,ν,hσ,hc,h₀,hn,fun n _ hr =>
    (F.lowMass_strip n (τ := D.T/2) ⟨half_pos D.pos,by linarith [D.pos]⟩ hr).2⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Slice.recovery
#print axioms LSV.Calibration.CIR.Stage.root_translation
#print axioms LSV.Calibration.CIR.Sequence.strip_translation
#print axioms LSV.Calibration.CIR.Sequence.price_shift_small

namespace CIRClient

open Filter
open scoped Topology
example (D : Market) {φ : ℕ → smoothCompactTests}
    (F : Calibration.CIR.Sequence D accessible atZero φ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ n : ℕ,
      (∫ s in Set.Icc (D.T/2) D.T, F.window n 2 d s) < ε := by
  filter_upwards [F.price_shift_small (τ := D.T/2) (R := 2)
    ⟨half_pos D.pos,by linarith [D.pos]⟩ (by norm_num) he] with d hd n
  exact (hd n).2

end CIRClient

#print axioms LSV.Calibration.CIR.Sequence.Limit.comparison
#print axioms LSV.Calibration.CIR.Sequence.Limit.approximation_strong
#print axioms LSV.Calibration.CIR.Sequence.Limit.Approximation.strip_charge
#print axioms LSV.Calibration.CIR.factor_unique
#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSDE.price_first
#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSDE.factor_first
#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSolution.realization
#print axioms LSV.Calibration.CIR.weak_existence
#print axioms LSV.Calibration.CIR.weak_time_score
#print axioms LSV.Calibration.CIR.Probe.smooth
#print axioms LSV.Calibration.CIR.weak_weighted
#print axioms LSV.Calibration.CIR.weak_plain

namespace CIRClient

example (D : Market) :
    ∃ (φ : ℕ → smoothCompactTests) (F : Calibration.CIR.Sequence D accessible atZero φ)
      (h : F.Limit), ∃ L, h.WeakSolution L ∧
      RootEnergy D accessible F.q.q h.p 2 .weighted F.K := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  obtain ⟨φ,_,F,_,_,_,h,L,hL⟩ := weak_existence D accessible (μ := atZero) (b := 4)
    (by norm_num [accessible,Parameters.ν])
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp))
  exact ⟨φ,F,h,L,hL⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Sequence.Limit.cut_contraction
#print axioms LSV.Calibration.CIR.Sequence.Limit.Energy.slope_decay
#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSolution.strong_compensated
#print axioms LSV.Calibration.CIR.strong_time_score

namespace CIRClient

open scoped NNReal
example (D : Market) {K : ℝ≥0} (hr : D.Spatial K) {β : ℝ × ℝ → ℝ}
    (hβ : Score.TimeScore D.T ((D.target accessible).prices atZero) β) :
    ∃ (φ : ℕ → smoothCompactTests) (F : Calibration.CIR.Sequence D accessible atZero φ)
      (h : F.Limit), ∃ Q, h.WeakSolution Q ∧
        Calibration.CIR.Sequence.Limit.Unique.{0} h Q .factor ∧
        Calibration.CIR.Sequence.Limit.StronglyRealizable.{0} h Q .factor := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  obtain ⟨φ,_,F,_,_,h,Q,hs,_,_,hc⟩ := strong_time_score.{0} D accessible hr
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp)) hβ (m := 2) le_rfl
  exact ⟨φ,F,h,Q,hs,hc .factor⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSolution.strong_weighted
#print axioms LSV.Calibration.CIR.Sequence.Limit.Energy.critical_decay

namespace CIRClient

open scoped NNReal
open Calibration.CIR.Sequence.Limit
example (D : Market) {K : ℝ≥0} (hr : D.Spatial K) {φ : ℕ → smoothCompactTests}
    (F : Calibration.CIR.Sequence D accessible atZero φ) (h : F.Limit) {Q}
    (hs : h.WeakSolution Q) (he : RootEnergy D accessible F.q.q h.p 2 .weighted F.K)
    (hd : ∀ S : Strip D, ∃ C ≥ 0, ∀ᵐ z ∂S.area, ∀ s ∈ Set.Ioo (0:ℝ) 1,
      h.smallMass z s ≤ C*s^((2:ℝ)/3)) :
    Calibration.CIR.Sequence.Limit.Unique.{0} h Q .factor ∧ StronglyRealizable.{0} h Q .factor := by
  refine hs.strong_weighted hr he.strip ?_ .factor
  intro S
  obtain ⟨C,hc,h⟩ := hd S
  exact Or.inr ⟨C,2/3,hc,le_rfl,h⟩

end CIRClient
#print axioms LSV.Calibration.CIR.Sequence.Limit.BoundaryProfile.compensation
#print axioms LSV.Calibration.CIR.Fisher.uniform

#print axioms LSV.Calibration.CIR.strong_second

namespace CIRClient
open scoped NNReal
example (D : Market) {K : ℝ≥0} (hr : D.Spatial K)
    (ha : Fisher.SpatialSecond D.T D.a) :
    ∃ (φ : ℕ → smoothCompactTests) (F : Calibration.CIR.Sequence D accessible atZero φ)
      (h : F.Limit), ∃ Q, h.WeakSolution Q ∧
        Calibration.CIR.Sequence.Limit.Unique.{0} h Q .factor ∧
        Calibration.CIR.Sequence.Limit.StronglyRealizable.{0} h Q .factor := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  obtain ⟨φ,_,F,_,_,h,Q,hs,_,_,hc⟩ := strong_second.{0} D accessible hr
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp)) ha (m := 2) le_rfl
  exact ⟨φ,F,h,Q,hs,hc .factor⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Fisher.lemma_three
#print axioms LSV.Calibration.CIR.strong_regular

namespace CIRClient

open Calibration.V5.Logarithmic (a scalar)

noncomputable def corner : Market where
  T := 1
  pos := one_pos
  a z := a z.2
  H := ⟨1,2,1,one_pos,by unfold a; fun_prop,fun _ _ x => (scalar x x).1,by
    intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (scalar x y).2⟩
  ρ _ := 0
  measurable := measurable_const
  cap := 0
  strict := zero_lt_one
  bound := by simp

example :
    ∃ (φ : ℕ → smoothCompactTests) (F : Calibration.CIR.Sequence corner accessible atZero φ)
      (h : F.Limit), ∃ Q, h.WeakSolution Q ∧
        Calibration.CIR.Sequence.Limit.StronglyRealizable.{0} h Q .factor := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  have hr : corner.Spatial 0 := fun _ _ => LipschitzWith.const _
  obtain ⟨φ,_,F,_,_,h,Q,hs,_,_,hc⟩ := strong_regular.{0} corner accessible hr
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp))
    (Or.inl (Fisher.stationary 1 a)) (m := 2) le_rfl
  exact ⟨φ,F,h,Q,hs,(hc .factor).2⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Flux.lemma_four
#print axioms LSV.Calibration.CIR.strong_flux

namespace CIRClient

open scoped NNReal
example (D : Market) {K : ℝ≥0} (hr : D.Spatial K) {m : ℕ} (hm : 2 ≤ m)
    (hg : Flux.Criterion D accessible atZero m) :
    ∃ (φ : ℕ → smoothCompactTests) (F : Calibration.CIR.Sequence D accessible atZero φ)
      (h : F.Limit), ∃ Q, h.WeakSolution Q ∧
        StripEnergy D accessible F.q.q h.p .plain ∧
        Calibration.CIR.Sequence.Limit.StronglyRealizable.{0} h Q .factor := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  obtain ⟨φ,_,F,_,_,h,Q,hs,_,hd,hc⟩ := strong_flux.{0} D accessible hr
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp)) hm hg
  exact ⟨φ,F,h,Q,hs,hd,(hc .factor).2⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Morrey.approximation
#print axioms LSV.Calibration.CIR.strong_holder

namespace CIRClient

open scoped NNReal
example (D : Market) {K : ℝ≥0} (hr : D.Spatial K) {s : ℝ}
    (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (ha : Morrey.SpatialHolder D.T D.a s) :
    ∃ (φ : ℕ → smoothCompactTests) (F : Calibration.CIR.Sequence D accessible atZero φ)
      (h : F.Limit), ∃ Q, h.WeakSolution Q ∧
        StripEnergy D accessible F.q.q h.p .plain ∧
        Calibration.CIR.Sequence.Limit.StronglyRealizable.{0} h Q .factor := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  obtain ⟨_,_,_,φ,_,F,_,_,h,Q,hq,_,hd,hc⟩ := strong_holder.{0} D accessible hr
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp)) hs ha
  exact ⟨φ,F,h,Q,hq,hd,(hc .factor).2⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Wave.proposition_two

namespace CIRClient

example :
    ∃ (a q : ℝ × ℝ → ℝ) (Q : ℝ → ProbabilityMeasure ℝ),
      Nonempty (Calibration.V5.Elliptic a 1) ∧ Morrey.SpatialHolder 1 a (3/4) ∧
      Calibration.V5.PriceEquation a 1 Q ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, Calibration.V5.SliceLaw (Q t) (fun x => q (t,x))) ∧
      ¬ Wave.MeasureDerivative q := by
  obtain ⟨a,q,Q,h,h₁,h₂,h₃,_,_,h₄⟩ :=
    Wave.proposition_two (s := (3/4:ℝ)) (by norm_num)
  exact ⟨a,q,Q,h,h₁,h₂,h₃,h₄⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Wave.proposition_three

namespace CIRClient
open Filter

example :
    ∃ (a q : ℝ × ℝ → ℝ) (B : ℝ) (U : ℕ → ℝ × ℝ → ℝ → ℝ),
      (∀ n, Wave.Controlled (1/2) B (U n)) ∧
      (∀ n, ∀ t ∈ Set.Icc (0:ℝ) 1, Wave.JointLaw q (U n) t) ∧
      Tendsto (fun n => Wave.priceTerm a q (U n) 2) atTop atTop := by
  obtain ⟨a,q,_,B,U,_,_,_,hu,hp,hd⟩ :=
    Wave.proposition_three (ν := (1/2:ℝ)) (by constructor <;> norm_num)
  exact ⟨a,q,B,U,hu,hp,hd 2 (by norm_num)⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Coupling.proposition_four

namespace CIRClient

example : ¬ Coupling.Compensation 1 ∧ ¬ Coupling.MassBound 1 ∧
    ¬ Coupling.Approximable 1 ∧ ¬ Coupling.ContinuousMoments 1 := by
  have h := Coupling.proposition_four (ν := 1) ⟨one_pos,le_rfl⟩
  exact ⟨h.compensated,h.boundary,h.price,h.evolution⟩

end CIRClient

#print axioms LSV.Calibration.CIR.Dynamic.Tuning.uniform_of_estimates
#print axioms LSV.Calibration.CIR.Dynamic.dispersion

namespace CIRClient

example {ξ p : ℝ} (hξ : 0 < ξ) (hp : 2 < p) :
    Nonempty (Dynamic.Tuning p 1 ξ) :=
  Dynamic.tuning (by norm_num) (by linarith) hξ

example {ξ p : ℝ} (hξ : 0 < ξ) (hp : 1 < p) :
    Nonempty (Dynamic.Tuning p (1/2) ξ) :=
  Dynamic.tuning le_rfl (by linarith) hξ

end CIRClient

#print axioms LSV.Calibration.CIR.Chain.lemma_six

namespace CIRClient

open LSV.Calibration.CIR.Chain

example {a b : ℝ} (ha : 0 < a) :
    ∃ M, Shape a b M (fun z => z * Real.log z) (fun z => Real.log z + 1) (fun z => -z) := by
  have he : Chain.first id = fun z => Real.log z + 1 := by funext z; simp [Chain.first]
  have hh : Chain.second id = fun z => -z := by funext z; simp [Chain.second]
  rw [← he, ← hh]
  exact (Chain.log_shape ha contDiff_id b).1

end CIRClient

#print axioms LSV.Calibration.CIR.LogApprox.lemma_seven
#print axioms LSV.Calibration.CIR.LogApprox.dynamic_split

namespace CIRClient

open LSV.Calibration.CIR.LogApprox

example {K : ℝ} (hk : 0 ≤ K) :
    ∃ B ≥ (2:ℝ), ∀ {I : Set ℝ} {Q G E : ℝ × ℝ → ℝ} {τ : MeasureTheory.Measure ℝ}
      [MeasureTheory.SFinite τ], LogApprox.Flow I 12 Q G E → (∀ᵐ t ∂τ, t ∈ I) →
      Dynamic.Budget (LogApprox.plane τ) E K → ∀ l ∈ Set.Ioc (0:ℝ) 1,
      Resolved (law τ Q) (slab I) 3 0 B l (LogApprox.Flow.target Q) (canonical 12 Q l) :=
  lemma_seven (by norm_num) le_rfl (by norm_num) hk

end CIRClient

#print axioms LSV.Calibration.CIR.LogApprox.uniform
#print axioms LSV.Calibration.CIR.LogApprox.uniform_split
#print axioms LSV.Calibration.CIR.Sequence.Limit.signed_extraction
#print axioms LSV.Calibration.CIR.Sequence.Limit.signed_energy
#print axioms LSV.Calibration.CIR.Sequence.signed_balance
#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSolution.factor_transition
#print axioms LSV.Calibration.CIR.Transition.second
#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSolution.cylinder_second
#print axioms LSV.Calibration.CIR.Market.initial_inequality
#print axioms LSV.Calibration.CIR.Quadratic.uniform
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_two
#print axioms LSV.Calibration.CIR.Quadratic.Construction.section_derivative
#print axioms LSV.Calibration.CIR.Quadratic.Construction.log_parts
#print axioms LSV.Calibration.CIR.Quadratic.Construction.uniform_regular
#print axioms LSV.Calibration.CIR.SmoothCut.identity
#print axioms LSV.Calibration.CIR.SmoothCut.estimate_four
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_three
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_four
#print axioms LSV.Calibration.CIR.Quadratic.Construction.log_ratio
#print axioms LSV.Calibration.CIR.Quadratic.Construction.H_square
#print axioms LSV.Calibration.CIR.Quadratic.Construction.telescope
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_ten
#print axioms LSV.Calibration.CIR.Quadratic.Construction.boundary_budget
#print axioms LSV.Calibration.CIR.Bin.partition
#print axioms LSV.Calibration.CIR.Quadratic.Construction.double_telescope
#print axioms LSV.Calibration.CIR.Quadratic.Construction.scale_budget
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_eleven
#print axioms LSV.Calibration.CIR.Quadratic.Construction.flow_six
#print axioms LSV.Calibration.CIR.Quadratic.Construction.reaction_six
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_twelve
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_thirteen
#print axioms LSV.Calibration.CIR.Quadratic.Construction.uniform_estimates
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_eight
#print axioms LSV.Calibration.CIR.Quadratic.Construction.data
#print axioms LSV.Calibration.CIR.Quadratic.Construction.chain_budget
#print axioms LSV.Calibration.CIR.Tensor.temporal
#print axioms LSV.Calibration.CIR.Quadratic.Construction.balance_five
#print axioms LSV.Calibration.CIR.Quadratic.Construction.equations
#print axioms LSV.Calibration.CIR.Quadratic.Construction.chain_seven
#print axioms LSV.Calibration.CIR.Quadratic.Construction.localized_action
#print axioms LSV.Calibration.CIR.Quadratic.Construction.adjacent_balance
#print axioms LSV.Calibration.CIR.Quadratic.Construction.transferred
#print axioms LSV.Calibration.CIR.Quadratic.Construction.layer_data
#print axioms LSV.Calibration.CIR.Quadratic.Construction.uniform_signed
#print axioms LSV.Calibration.CIR.Quadratic.Construction.uniform_energy
#print axioms LSV.Calibration.CIR.Quadratic.Construction.conditional_energy
#print axioms LSV.Calibration.CIR.InteriorFlow.WeakTime.derivative
#print axioms LSV.Calibration.CIR.Quadratic.Construction.smooth_equation
#print axioms LSV.Calibration.CIR.Quadratic.Construction.smooth_budget
#print axioms LSV.Calibration.CIR.Quadratic.Construction.price_uniform
#print axioms LSV.Calibration.CIR.Quadratic.Construction.loss_small
#print axioms LSV.Calibration.CIR.Quadratic.Construction.local_transfer
#print axioms LSV.Calibration.CIR.Quadratic.Construction.uniform_resolutions
#print axioms LSV.Calibration.CIR.Quadratic.Construction.weak_uniform_signed
#print axioms LSV.Calibration.CIR.Quadratic.Construction.energy_under_M
#print axioms LSV.Calibration.CIR.Regularization.second
#print axioms LSV.Calibration.CIR.Regularization.select
#print axioms LSV.Calibration.CIR.Regularization.Family.strips
#print axioms LSV.Calibration.CIR.Regularization.Family.compact_laws
#print axioms LSV.Calibration.CIR.Regularization.Family.extract
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.price_equation
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.projected
#print axioms LSV.Calibration.CIR.Regularization.Family.gap_small
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.joint
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.generator_fluxes
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.equation
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.price_subsequence
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.root_energy
#print axioms LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.strip_energy
#print axioms LSV.Calibration.CIR.Reference.Curve.weak_solution
#print axioms LSV.Calibration.CIR.Reference.Curve.WeakSolution.strong_plain
#print axioms LSV.Calibration.CIR.Regularization.Family.realize
#print axioms LSV.Calibration.CIR.Regularization.theorem_four
#print axioms LSV.Calibration.CIR.Quadratic.Construction.dispersion_control
#print axioms LSV.Calibration.CIR.Quadratic.Construction.dispersion_burden
#print axioms LSV.Calibration.CIR.Quadratic.Construction.dispersion_twelve
#print axioms LSV.Calibration.CIR.Quadratic.Construction.dispersion_energy
#print axioms LSV.Calibration.CIR.Regularization.theorem_four_dispersion
#print axioms LSV.Calibration.CIR.Reference.Curve.SharedBudget.compare
#print axioms LSV.Calibration.CIR.Reference.Curve.SolutionMap.joint_law
#print axioms LSV.Calibration.CIR.Reference.Curve.lemma_six
#print axioms LSV.Calibration.CIR.Reference.Curve.proposition_four
#print axioms LSV.Calibration.CIR.Extension.theorem_two_i
#print axioms LSV.Calibration.CIR.Extension.corollary_one
#print axioms LSV.Calibration.CIR.Transition.marginal_unique
#print axioms LSV.Calibration.CIR.Transition.first_exact
#print axioms LSV.Calibration.CIR.Sequence.Limit.WeakSolution.exact_first
#print axioms LSV.Calibration.CIR.Quadratic.uniform_linear
#print axioms LSV.Calibration.CIR.Quadratic.Construction.common_bound
#print axioms LSV.Calibration.CIR.Regularization.select_linear
#print axioms LSV.Calibration.CIR.Regularization.Family.absorb
#print axioms LSV.Calibration.CIR.Regularization.Family.strong

namespace CIRClient

open scoped NNReal
def indexFour : Parameters := ⟨1,2,1,by norm_num,by norm_num,by norm_num⟩

example (D : Market) {K : ℝ≥0} (hr : D.Spatial K) :
    Extension.StrongCalibration.{0} D indexFour atZero := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  exact Extension.corollary_two D indexFour hr (b := 3/2)
    (by norm_num [Parameters.ν,indexFour]) (by norm_num)
    (by norm_num [Parameters.ν,indexFour])
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp))

end CIRClient
#print axioms LSV.Calibration.CIR.Transition.mellin_upper
#print axioms LSV.Calibration.CIR.Quadratic.Construction.conditional_inverse
#print axioms LSV.Calibration.CIR.Quadratic.Construction.uniform_positive
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_eighty_two
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_eighty_three
#print axioms LSV.Calibration.CIR.Quadratic.Construction.signed_square
#print axioms LSV.Calibration.CIR.Extension.corollary_two

namespace CIRLoadingClient
open MeasureTheory LSV.Calibration LSV.Calibration.CIR
open V5.CIRLoading (data index)

example {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {O : V5.CIRLoading.Orders F}
    {B : V5.Bounds O.potential (V5.CIRLoading.directions F)} {μ : ProbabilityMeasure (ℝ × ℝ)}
    {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {y : ℝ} (hg : 0 < F.g₂)
    (hy : 0 < y) (hs : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), z.2 = y) (hν : index F ≤ 3) :
    ¬Integrable (Loading.energy F) (S.law : Measure (LSV.Interval.Clock.Paths (data F).T)) :=
  fun hi => hν.not_gt ((Loading.expected_energy S hg hy hs).mp hi)

end CIRLoadingClient
#print axioms LSV.Calibration.CIR.Loading.factor_transition
#print axioms LSV.Calibration.CIR.Loading.finite
#print axioms LSV.Calibration.CIR.Loading.initial_iff
#print axioms LSV.Calibration.CIR.Loading.conditional
#print axioms LSV.Calibration.CIR.Loading.first_bound
#print axioms LSV.Calibration.CIR.Loading.sharp
#print axioms LSV.Calibration.CIR.Loading.uniform
#print axioms LSV.Calibration.CIR.Loading.finite_path
#print axioms LSV.Calibration.CIR.Loading.expected_energy
#print axioms LSV.Calibration.CIR.Morrey.lemma_three
#print axioms LSV.Calibration.CIR.Regularization.Family.smooth_flux
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventeen
#print axioms LSV.Calibration.CIR.Quadratic.Construction.flux_parts
#print axioms LSV.Calibration.CIR.Gain.choose

example : ∃ m : ℕ, Nonempty (LSV.Calibration.CIR.Gain.Choice (1/2) (9/20) m) :=
  LSV.Calibration.CIR.Gain.choose (by norm_num) (by norm_num [Set.mem_Ioo])

namespace CIRClient

open scoped NNReal
example (D : Market) {K : ℝ≥0} (hr : D.Spatial K)
    (ha : Morrey.SpatialHolder D.T D.a (9/20)) :
    Extension.StrongCalibration.{0} D accessible atZero := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  exact Extension.theorem_two_ii D accessible hr
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp))
    (by norm_num [Set.mem_Ioo,Parameters.ν,accessible]) ha

end CIRClient
#print axioms LSV.Calibration.CIR.Gain.eventually_admissible
#print axioms LSV.Calibration.CIR.Quadratic.Construction.boundary_gain
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_forty_seven
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_forty_eight
#print axioms LSV.Calibration.CIR.Quadratic.Construction.action_limit
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_forty_nine
#print axioms LSV.Calibration.CIR.Quadratic.Construction.signed_sublinear
#print axioms LSV.Calibration.CIR.Regularization.Family.proposition_three
#print axioms LSV.Calibration.CIR.Extension.theorem_two_ii

namespace CIRClient
open Filter

example :
    ∃ (a q : ℝ × ℝ → ℝ) (B : ℝ) (U : ℕ → ℝ × ℝ → ℝ → ℝ),
      Morrey.SpatialHolder 1 a (1/5) ∧ ¬ Wave.MeasureDerivative q ∧
      (∀ n, Wave.Controlled (1/2) B (U n)) ∧
      (∀ n, ∀ t ∈ Set.Icc (0:ℝ) 1, Wave.JointLaw q (U n) t) ∧
      Tendsto (fun n => Wave.priceTerm a q (U n) 2) atTop atTop := by
  obtain ⟨a,q,_,B,U,_,hs,_,_,_,_,hq,hu,hp,hd⟩ :=
    Wave.proposition_six (ν := (1/2:ℝ)) (s := (1/5:ℝ))
      (by norm_num [Set.mem_Ioo]) (by norm_num [Set.mem_Ico])
  exact ⟨a,q,B,U,hs,hq,hu,hp,hd 2 (by norm_num)⟩

end CIRClient
#print axioms LSV.Calibration.CIR.Wave.Frequency.rapid_exists
#print axioms LSV.Calibration.CIR.Wave.Frequency.holder_divergence
#print axioms LSV.Calibration.CIR.Wave.proposition_six

example : Nonempty (LSV.Calibration.CIR.Truncated.Orders (1/4) (11/2)) :=
  LSV.Calibration.CIR.Truncated.orders (by norm_num) (by norm_num)
#print axioms LSV.Calibration.CIR.Truncated.orders
#print axioms LSV.Calibration.CIR.Truncated.Orders.balance
#print axioms LSV.Calibration.CIR.Truncated.estimate_fifty_seven
#print axioms LSV.Calibration.CIR.Quadratic.Construction.uniform_supply
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_fifty_eight
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_fifty_nine
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty
#print axioms LSV.Calibration.CIR.Quadratic.Construction.correction_limit
#print axioms LSV.Calibration.CIR.Truncated.compare_layers
#print axioms LSV.Calibration.CIR.Truncated.Orders.crossing_mass
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty_two
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty_three
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty_four
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty_five
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty_seven
#print axioms LSV.Calibration.CIR.Quadratic.Construction.local_limit
#print axioms LSV.Calibration.CIR.Quadratic.Construction.absolute_step
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty_nine
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_one
#print axioms LSV.Calibration.CIR.Quadratic.Construction.edgeWeight_budget
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_two
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_six_time
#print axioms LSV.Calibration.CIR.Quadratic.Construction.partial_bound
#print axioms LSV.Calibration.CIR.Quadratic.Construction.transported_initial
#print axioms LSV.Calibration.CIR.Quadratic.Construction.variation_bound
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_three
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_six_flux
#print axioms LSV.Calibration.CIR.Quadratic.Construction.diffIncrement_good
#print axioms LSV.Calibration.CIR.Quadratic.Construction.diffIncrement_value
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_five
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_five_dx
#print axioms LSV.Calibration.CIR.Truncated.flux_loss
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_seventy_four
#print axioms LSV.Calibration.CIR.Chain.Many.combined
#print axioms LSV.Calibration.CIR.Chain.Many.Data.side_limit
#print axioms LSV.Calibration.CIR.Chain.Many.Bounds.ac
#print axioms LSV.Calibration.CIR.Chain.Many.Equations.chain
#print axioms LSV.Calibration.CIR.Chain.Many.Equations.balance
#print axioms LSV.Calibration.CIR.Quadratic.Construction.vector_equations
#print axioms LSV.Calibration.CIR.Quadratic.Construction.mass_balance
#print axioms LSV.Calibration.CIR.Truncated.Expr.law
#print axioms LSV.Calibration.CIR.Quadratic.Construction.expression_balance
#print axioms LSV.Calibration.CIR.Quadratic.Construction.estimate_sixty_eight
#print axioms LSV.Calibration.CIR.Quadratic.Construction.mass_resolutions
#print axioms LSV.Calibration.CIR.Quadratic.Construction.mass_transfer
#print axioms LSV.Calibration.CIR.Quadratic.Construction.localPair_charge

namespace CIRClient

open scoped NNReal
noncomputable def quarter : Parameters := ⟨1,1/2,2,by norm_num,by norm_num,by norm_num⟩

theorem strong_quarter (D : Market) {K : ℝ≥0} (hr : D.Spatial K) :
    Extension.StrongCalibration.{0} D quarter atZero := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  exact Extension.theorem_three D quarter hr (b := 11/2)
    (by norm_num [Parameters.ν,quarter,max_lt_iff])
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp))

end CIRClient

#print axioms CIRClient.strong_quarter
#print axioms LSV.Calibration.CIR.Truncated.Mild.mul
#print axioms LSV.Calibration.CIR.Quadratic.Construction.charge_sum
#print axioms LSV.Calibration.CIR.Quadratic.Construction.signed_truncated
#print axioms LSV.Calibration.CIR.Quadratic.Construction.signedCost_small
#print axioms LSV.Calibration.CIR.Regularization.Family.estimate_seventy_seven
#print axioms LSV.Calibration.CIR.Extension.theorem_three
#print axioms LSV.Calibration.CIR.Transition.largePart_bound
#print axioms LSV.Calibration.CIR.FirstMoment.steps
#print axioms LSV.Calibration.CIR.FirstMoment.Step.estimate_thirty_seven
#print axioms LSV.Calibration.CIR.FirstMoment.extract
#print axioms LSV.Calibration.CIR.FirstMoment.Narrow.price
#print axioms LSV.Calibration.CIR.FirstMoment.Narrow.transition
#print axioms LSV.Calibration.CIR.FirstMoment.Narrow.projected_limit
#print axioms LSV.Calibration.CIR.FirstMoment.Narrow.first
#print axioms LSV.Calibration.CIR.FirstMoment.Step.estimate_thirty_nine
#print axioms LSV.Calibration.CIR.FirstMoment.Step.mean_tails
#print axioms LSV.Calibration.CIR.FirstMoment.approximate
#print axioms LSV.Calibration.CIR.Rigidity.proportional
#print axioms LSV.Calibration.CIR.Rigidity.Coupled.size_bias
#print axioms LSV.Calibration.CIR.Rigidity.Coupled.independent
#print axioms LSV.Calibration.CIR.Rigidity.Covariance.rigidity
#print axioms LSV.Calibration.CIR.Rigidity.Covariance.dirac
#print axioms LSV.Calibration.CIR.Rigidity.covariance_of_tests
#print axioms LSV.Calibration.CIR.Rigidity.point_mass
#print axioms LSV.Calibration.CIR.FirstMoment.Sample.sublevel
#print axioms LSV.Calibration.CIR.FirstMoment.Sample.lift_measurable
#print axioms LSV.Calibration.CIR.FirstMoment.Step.graph_ae
#print axioms LSV.Calibration.CIR.FirstMoment.graph_tight
#print axioms LSV.Calibration.CIR.FirstMoment.young_limit
#print axioms LSV.Calibration.CIR.FirstMoment.Young.disintegrate
#print axioms LSV.Calibration.CIR.FirstMoment.Young.equation_thirty_eight
#print axioms LSV.Calibration.CIR.FirstMoment.Young.barycentre_eq
#print axioms LSV.Calibration.CIR.FirstMoment.Young.no_loss
#print axioms LSV.Calibration.CIR.FirstMoment.Young.admissible
#print axioms LSV.Calibration.CIR.FirstMoment.Young.mean_integrable
#print axioms LSV.Calibration.CIR.FirstMoment.Young.point_mass
#print axioms LSV.Calibration.CIR.FirstMoment.Young.calibrated
#print axioms LSV.Calibration.CIR.FirstMoment.Young.weighted
#print axioms LSV.Calibration.CIR.FirstMoment.Young.quotient
#print axioms LSV.Calibration.CIR.FirstMoment.Young.weak_R
#print axioms LSV.Calibration.CIR.FirstMoment.Young.weak_S
#print axioms LSV.Calibration.CIR.FirstMoment.Young.weak_product
#print axioms LSV.Calibration.CIR.FirstMoment.Young.weighted_covariance
#print axioms LSV.Calibration.CIR.FirstMoment.Young.criterion
#print axioms LSV.Calibration.CIR.FirstMoment.Step.occupation
#print axioms LSV.Calibration.CIR.FirstMoment.Step.equation_forty
#print axioms LSV.Calibration.CIR.FirstMoment.Projection.cross_bound
#print axioms LSV.Calibration.CIR.FirstMoment.Young.weak_mixed
#print axioms LSV.Calibration.CIR.FirstMoment.Young.tested_projection
#print axioms LSV.Calibration.CIR.FirstMoment.Young.equation_forty
#print axioms LSV.Calibration.CIR.FirstMoment.Young.difference
#print axioms LSV.Calibration.CIR.Compensation.half_pairing
#print axioms LSV.Calibration.CIR.Compensation.Layer.energy
#print axioms LSV.Calibration.CIR.Compensation.Layer.identity
#print axioms LSV.Calibration.CIR.Compensation.local_compensation
#print axioms LSV.Calibration.CIR.Compensation.Window.cancellation
#print axioms LSV.Calibration.CIR.FirstMoment.Young.equation
#print axioms LSV.Calibration.CIR.FirstMoment.Young.equation_forty_one
#print axioms LSV.Calibration.CIR.FirstMoment.Young.covariance_zero
#print axioms LSV.Calibration.CIR.FirstMoment.Young.concentration
#print axioms LSV.Calibration.CIR.FirstMoment.Young.calibration
#print axioms LSV.Calibration.CIR.FirstMoment.Young.full_forty_one
#print axioms LSV.Calibration.CIR.FirstMoment.Young.equation_forty_two

namespace CIRClient

theorem evolution_quarter (D : Market) :
    Nonempty (FirstMoment.Evolution D quarter atZero) := by
  have he : (atZero : Measure (ℝ × ℝ)) = Measure.dirac (0,0) := rfl
  exact FirstMoment.joint_existence D quarter
    (by rw [he]; exact integrable_dirac (by simp))
    (zero_initial weighted.U).1
    (by rw [he]; exact integrable_dirac (by simp))

end CIRClient

#print axioms CIRClient.evolution_quarter
#print axioms LSV.Calibration.CIR.FirstMoment.Young.point_ae
#print axioms LSV.Calibration.CIR.FirstMoment.Young.in_measure
#print axioms LSV.Calibration.CIR.FirstMoment.Young.strong_mean
#print axioms LSV.Calibration.CIR.FirstMoment.Young.strong_observable
#print axioms LSV.Calibration.CIR.FirstMoment.Young.generator_limit
#print axioms LSV.Calibration.CIR.FirstMoment.Young.time_balance
#print axioms LSV.Calibration.CIR.FirstMoment.joint_existence
#print axioms LSV.Calibration.CIR.FirstMoment.Young.density_slices
#print axioms LSV.Calibration.CIR.FirstMoment.Young.density_mean
#print axioms LSV.Calibration.CIR.FirstMoment.Young.curve_balance
#print axioms LSV.Calibration.CIR.FirstMoment.Young.paths_of_ac
#print axioms LSV.Calibration.CIR.InteriorDensity.vertical
#print axioms LSV.Calibration.CIR.InteriorDensity.coercive
#print axioms LSV.Calibration.CIR.InteriorDensity.dissipation
#print axioms LSV.Calibration.CIR.InteriorDensity.estimate_ac
#print axioms LSV.Calibration.CIR.FirstMoment.Young.remove_weights
#print axioms LSV.Calibration.CIR.InteriorDensity.formula
#print axioms LSV.Calibration.CIR.InteriorDensity.Window.cover
#print axioms LSV.Calibration.CIR.InteriorDensity.Window.spatial
#print axioms LSV.Calibration.CIR.InteriorDensity.Window.ac

namespace CIRClient

theorem weak_quarter_first_moment (D : Market) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hx : Integrable (fun z => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ (B : Reference D quarter μ) (H : B.Curve)
      (Q : ProbabilityMeasure (LSV.Interval.Clock.Paths D.T)), H.WeakSolution Q :=
  FirstMoment.theorem_one_i D quarter hx hy hi

end CIRClient

#print axioms CIRClient.weak_quarter_first_moment
#print axioms LSV.Calibration.CIR.InteriorDensity.Window.operator
#print axioms LSV.Calibration.CIR.FirstMoment.Young.avg_rate
#print axioms LSV.Calibration.CIR.FirstMoment.Young.date_bary
#print axioms LSV.Calibration.CIR.FirstMoment.Young.days
#print axioms LSV.Calibration.CIR.FirstMoment.Young.absolute_continuity
#print axioms LSV.Calibration.CIR.FirstMoment.Young.paths
#print axioms LSV.Calibration.CIR.FirstMoment.theorem_one_i
#print axioms LSV.Calibration.CIR.Reference.Curve.MassCompensation.small_cuts
#print axioms LSV.Calibration.CIR.Reference.Curve.ConditionalDecay.small_cuts
#print axioms LSV.Calibration.CIR.Reference.Curve.theorem_three

namespace CIRClient

open LSV.Interval.Clock
open scoped NNReal

/-- The endpoint exponent alone suffices on every strip, with strip-dependent constants. -/
theorem critical_mass.{u} {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
    {F : Reference D P μ} {h : F.Curve} {Q : ProbabilityMeasure (Paths D.T)} {K : ℝ≥0}
    (hs : h.WeakSolution Q) (hr : D.Spatial K) (he : StripEnergy D P F.q.q h.p .weighted)
    (hc : ∀ S : Strip D, ∃ C ≥ (0 : ℝ), ∀ᵐ z ∂S.area, ∀ s ∈ Set.Ioo (0:ℝ) 1,
      h.smallMass z s ≤ C*s^((2:ℝ)/3)) (c : Convention D) :
    Reference.Curve.FixedUniqueness.{u} h Q c := by
  refine Reference.Curve.theorem_three hs hr he (fun S => Or.inr ?_) c
  obtain ⟨C,hC,hb⟩ := hc S
  exact ⟨C,2/3,hC,le_rfl,hb⟩

end CIRClient
#print axioms CIRClient.critical_mass

namespace CIRClient

open LSV.Interval.Clock LSV.Calibration Real Set
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {F : Reference D P μ} {h : F.Curve} {Q : ProbabilityMeasure (Paths D.T)}

/-- In particular, Theorem 1(i) suffices for (E2) even with an accessible boundary. -/
theorem call_price (hs : h.WeakSolution Q) (t : Icc (0:ℝ) D.T) {K : ℝ} (hk : 0 ≤ K) :
    Integrable (fun z => max (exp (z t).1 - K) 0) (Q : Measure (Paths D.T)) ∧
    (∫ z, max (exp (z t).1 - K) 0 ∂(Q : Measure (Paths D.T))) =
      ∫ x, max (exp x-K) 0 ∂((D.target P).prices μ t : Measure ℝ) := by
  constructor
  · refine (hs.true_price.integrable t).mono'
      ((((ContinuousMap.measurable_eval t).fst.exp.sub measurable_const).max
        measurable_const).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hk) (exp_pos _).le
  rw [← hs.projected t,integral_map (ContinuousMap.measurable_eval t).fst.aemeasurable
    (show Measurable (fun x => max (exp x-K) 0) by fun_prop).aestronglyMeasurable]

/-- Agreement across the two articles requires the same scalar data only.
The joint initial distributions and the two factor state spaces may differ. -/
theorem same_calls (hs : h.WeakSolution Q)
    {d : V5.Data} {U : V5.Potential d} {E : V5.Directions d} {B : V5.Bounds U E}
    {H : V5.Target d} {ν : ProbabilityMeasure (ℝ × ℝ)} {R : ℝ → ProbabilityMeasure ℝ}
    (S : V5.Solution H B ν R) (ht : D.T = d.T) (ha : D.a = d.a)
    (h₀ : μ.map Prod.fst = ν.map Prod.fst) (t : Icc (0:ℝ) D.T) {K : ℝ} (hk : 0 ≤ K) :
    (∫ z, max (exp (z t).1 - K) 0 ∂(Q : Measure (Paths D.T))) =
      S.call ⟨t.val,ht ▸ t.property⟩ K := by
  have he : V5.PriceEquation D.a D.T R := by rw [ha,ht]; exact S.scalar
  have hi := ((D.target P).scalar_proposition μ).1
  have hu := (D.target P).unique_prices (Q := (D.target P).prices μ)
    (Classical.choose_spec ((D.target P).coupling μ)) he
    (hi.trans (h₀.trans S.initial_projection.symm)) t.property
  rw [(call_price hs t hk).2,S.call_price,hu]

end CIRClient
#print axioms CIRClient.call_price
#print axioms CIRClient.same_calls
#print axioms LSV.Calibration.CIR.Morrey.Whole.interpolate
#print axioms LSV.Calibration.CIR.Morrey.Smoothed.at_scale
#print axioms LSV.Calibration.CIR.Morrey.lemma_three_all
#print axioms LSV.Calibration.CIR.LogApprox.sparse_uniform
#print axioms LSV.Calibration.CIR.LogApprox.lemma_five

namespace CIRClient

open LSV.Calibration LogApprox
open LSV.Interval (PriceDensity)
open scoped ContDiff

/-- Exercise the range m < 2P, including the sharper loss-free estimate. -/
theorem logarithm_test {a₀ : ℝ × ℝ → ℝ} {T : ℝ}
    (H : V5.Elliptic a₀ T) (ht : 0 < T) :
    ∃ B ≥ (2:ℝ), ∀ {a : ℝ × ℝ → ℝ} (A : V5.Elliptic a T)
      {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν}, H.SameBounds A →
      V5.PriceEquation a T ν → LogApprox.Classical p a → ∀ l ∈ Set.Ioc (0:ℝ) 1,
      ∃ b, Resolved (law (clock T 8) p.q) (slab (Set.Ioo 0 T)) 5 0 B l (Flow.target p.q) b ∧
        ∀ z ∈ slab (Set.Ioo 0 T), ContDiffAt ℝ ∞ (Flow.target p.q - b) z :=
  sparse_uniform (P := 5) (m := 8) H ht (by norm_num) le_rfl (by norm_num)

end CIRClient
#print axioms CIRClient.logarithm_test
#print axioms LSV.Calibration.CIR.Chain.Many.Homogeneous.law
#print axioms LSV.Calibration.CIR.Quadratic.Construction.actual_coefficients
#print axioms LSV.Calibration.CIR.Quadratic.Construction.mass_witness
#print axioms LSV.Calibration.CIR.Quadratic.Construction.burden_of_flux
#print axioms LSV.Calibration.CIR.Quadratic.Construction.lemma_four
#print axioms LSV.Calibration.CIR.DensityWindow.uniform
#print axioms LSV.Calibration.CIR.DensityWindow.Admissible.shift
#print axioms LSV.Calibration.CIR.Morrey.shifted_band
#print axioms LSV.Calibration.CIR.Morrey.uniform_translations
#print axioms LSV.Calibration.CIR.Morrey.estimate_six_six
#print axioms LSV.Calibration.CIR.DensityWindow.extrema
#print axioms LSV.Calibration.CIR.DensityWindow.covered
#print axioms LSV.Calibration.CIR.DensityWindow.overlap
#print axioms LSV.Calibration.CIR.DensityWindow.estimate_fifteen
#print axioms LSV.Calibration.CIR.InteriorLp.sharp
#print axioms LSV.Calibration.CIR.InteriorLp.weak_type
#print axioms LSV.Calibration.CIR.InteriorLp.distribution
#print axioms LSV.Calibration.CIR.InteriorLp.high_power
#print axioms LSV.Calibration.CIR.InteriorLp.interior_ge_two
#print axioms LSV.Calibration.CIR.InteriorLp.Dual.solve
#print axioms LSV.Calibration.CIR.InteriorLp.Dual.approximate
#print axioms LSV.Calibration.CIR.InteriorLp.Dual.bounded_profile
#print axioms LSV.Calibration.CIR.InteriorLp.Dual.pairing
#print axioms LSV.Calibration.CIR.InteriorLp.Dual.norm_limit
#print axioms LSV.Calibration.CIR.InteriorLp.Dual.local_power

namespace CIRClient
open LSV.Calibration.CIR.InteriorLp
open LSV.Calibration.V5.Parabolic

/-- Below the energy exponent, on translated rectangles of arbitrary aspect ratio. -/
theorem gradient_three_halves :
    ∃ B > (0:ℝ), ∀ (z : Pt) {S : Set Pt} {W : Strip S} {A D F : Field},
      IsCompact S → panel z (1/8+(1/10)^2) (1/3+1/10) ⊆ S →
      Local (1/4) 4 20 3 W A D F →
      lp (panel z (1/8) (1/3)) W.g (3/2) ≤ B*(lp S W.u (3/2) + lp S F (3/2)) := by
  obtain ⟨B,hB,h⟩ := estimate_sixteen (by norm_num : (0:ℝ) < 1/4) 4 20
    (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (1:ℝ) < 3/2) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1/10)
  refine ⟨B,hB,?_⟩
  intro z S W A D F hs he H
  exact h (rectangles (by norm_num) (by norm_num) hs he) H
end CIRClient
#print axioms CIRClient.gradient_three_halves
#print axioms LSV.Calibration.CIR.InteriorLp.power_estimate
#print axioms LSV.Calibration.CIR.InteriorLp.interior_all
#print axioms LSV.Calibration.CIR.InteriorLp.estimate_sixteen
