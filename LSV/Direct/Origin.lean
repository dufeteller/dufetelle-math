/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Caratheodory
import LSV.Direct.Dynamics

/-!
# The moment equation at zero

The auxiliary windows regularize the field, always with the same initial
vector at zero. On each positive time slab all sufficiently fine fields
coincide exactly with the requested field.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Direct
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d} {ε : ℝ}

namespace Basis
variable (F : Basis P ι) (Z : ScalarRealization A μ) (φ : ι → PlaneTest d)

def start : Start P ι where
  test := F.test
  L := F.L
  hL := F.hL
  t := fun n => d.T * (1 / ((n:ℝ) + 1))
  ht := by
    intro n
    have := d.T_pos
    refine ⟨by positivity, mul_le_of_le_one_right this.le ?_⟩
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  tends := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d.T

def atTime (t : ℝ) : Window P ι :=
  if ht : t ∈ Ioc 0 d.T then F.win t ht else F.win d.T ⟨d.T_pos,le_rfl⟩

def field (ε t : ℝ) := (F.atTime t).momentField Z φ ε t

theorem field_eq {W : Window P ι} (hw : F.Fits W)
    {t : ℝ} (ht : t ∈ Icc W.τ d.T) :
    F.field Z φ ε t = W.momentField Z φ ε t := by
  have hp : t ∈ Ioc 0 d.T := ⟨W.hτ.1.trans_le ht.1,ht.2⟩
  have he : (F.atTime t).family t = W.family t := by
    simp only [atTime,hp,dite_true]
    have h : (F.win t hp).time t = t := (F.win t hp).time_eq ⟨le_rfl,hp.2⟩
    simp only [Window.family,h,W.time_eq ht,hw.1,hw.2]
    rfl
  funext m i
  simp only [field,Window.momentField,Window.planeRhs,he]

theorem clipped_solution (B : Bounds P D) (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∃ m : ℝ → ι → ℝ, Continuous m ∧ m 0 = F.start.initial μ ∧
      IntegrableOn (fun s => F.field Z φ ε s (clip R (m s))) (Icc 0 d.T) ∧
      ∀ t ∈ Icc 0 d.T, m t = F.start.initial μ +
        ∫ s in Ioc 0 t, F.field Z φ ε s (clip R (m s)) := by
  let W := F.start.window
  let G (n : ℕ) (t : ℝ) := (W n).momentField Z φ ε t ∘ clip R
  let H (t : ℝ) := F.field Z φ ε t ∘ clip R
  obtain ⟨C,hC,h⟩ := F.speed_bound B A Z.Q φ ((R+F.testNorm)/ε)
  have hw (n : ℕ) : F.Fits (W n) := ⟨rfl,rfl⟩
  have hb (n : ℕ) (t : ℝ) (v : ι → ℝ) : ‖G n t v‖ ≤ C :=
    h _ (hw n) t _ (F.projection_bound (hw n) t _ hε (clip_bound hR v))
  have hl (n : ℕ) := (W n).field_lip_clip Z φ B hε hR
  apply evolution_limit d.T_pos.le (F.start.initial μ) G H hC hb _ hl
  · intro s hs
    have he : ∀ᶠ n in atTop, G n s = H s := by
      filter_upwards [F.start.tends.eventually (gt_mem_nhds hs.1)] with n hn
      unfold G H
      rw [F.field_eq Z φ (hw n) (show s ∈ Icc (W n).τ d.T from ⟨hn.le,hs.2⟩)]
    refine ⟨?_,he⟩
    obtain ⟨n,hn⟩ := he.exists
    obtain ⟨K,hK,hlip⟩ := hl n
    rw [← hn]
    exact (LipschitzWith.of_dist_le_mul (K := ⟨K,hK⟩) (f := G n s)
      (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact hlip s x y)).continuous
  · intro n u hu
    exact Integrable.of_bound ((W n).field_measurable_path Z φ B hε
      ((clip_lip R).continuous.comp hu)).aestronglyMeasurable C (ae_of_all _ fun s => hb n s _)

def Solves (ε : ℝ) (m : ℝ → ι → ℝ) (b : ℝ) : Prop :=
  IntegrableOn (fun s => F.field Z φ ε s (m s)) (Icc 0 b) ∧
  ∀ t ∈ Icc 0 b, m t = F.start.initial μ + ∫ s in Ioc 0 t, F.field Z φ ε s (m s)

theorem restrict_solution {m : ℝ → ι → ℝ} {b : ℝ} (hs : F.Solves Z φ ε m b)
    {W : Window P ι} (hw : F.Fits W) (hb : b ∈ Icc W.τ d.T) (hε : 0 < ε) :
    let θ := W.invPath Z ε m
    IntegrableOn (fun s => W.planeRhs Z.Q φ s (θ s)) (Icc W.τ b) ∧
    ∀ t ∈ Icc W.τ b, corrected ((W.family t).raw (Z.Q t)) ε (θ t) =
      m W.τ + ∫ s in Ioc W.τ t, W.planeRhs Z.Q φ s (θ s) := by
  intro θ
  have ha : W.τ ∈ Icc 0 b := ⟨W.hτ.1.le,hb.1⟩
  have he (t : ℝ) (ht : t ∈ Icc W.τ b) :
      W.planeRhs Z.Q φ t (θ t) = F.field Z φ ε t (m t) := by
    rw [F.field_eq Z φ hw (show t ∈ Icc W.τ d.T from ⟨ht.1,ht.2.trans hb.2⟩)]
    rfl
  have hsub : Icc W.τ b ⊆ Icc 0 b := Icc_subset_Icc_left ha.1
  constructor
  · exact (hs.1.mono_set hsub).congr_fun (fun s ht => (he s ht).symm) measurableSet_Icc
  intro t ht
  have hq : (∫ s in Ioc W.τ t, W.planeRhs Z.Q φ s (θ s)) =
      ∫ s in Ioc W.τ t, F.field Z φ ε s (m s) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs' => he s ⟨hs'.1.le,hs'.2.trans ht.2⟩
  rw [hq,← primitive_increment hs.1 ha (hsub ht) ht.1,
    show corrected ((W.family t).raw (Z.Q t)) ε (θ t) = m t from
      (W.family t).project_spec _ hε _,hs.2 _ (hsub ht),hs.2 _ ha]
  abel

end Basis
end
end LSV.Interval.Direct
