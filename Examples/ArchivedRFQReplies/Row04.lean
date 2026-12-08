import Examples.ArchivedRFQRanking.Row04
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 4. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row04

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (6860028909621603880704387502803472639 / 14774472839000862356281711000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (6309369008824491099 / 101010101010100000000),
    (1592490006611463411 / 50505050505050000000),
    (2363049687229098851 / 101010101010100000000),
    (1438378070487936323 / 50505050505050000000),
    (333909194934645391 / 6313131313131250000),
    (1438378070487936323 / 101010101010100000000),
    (82193032599281787 / 4040404040404000000),
    (7191890352437661413 / 101010101010100000000),
    (924671616742172629 / 50505050505050000000),
    (9246716167420716189 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (13972815541880934093 / 101010101010100000000),
    (205482581497699417 / 101010101010100000000),
    (10890576819408372131 / 101010101010100000000),
    (10787835528658007271 / 101010101010100000000),
    (5334841522147543841 / 50505050505050000000),
    (1896604227228907033 / 20202020202020000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1188235294117653 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-3 / 25000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    (-1 / 12500000000000),
    (3 / 12500000000000),
    (735294117647 / 1562500000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2733216310988417663444313157412873 / 2453102453102379509379509380000000)
  upper := (413363596004442263 / 371000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (6860028909624441254413387446055998459 / 14774472839000862356281711000)]
  mass := ![
    (43335749559571793 / 5050505050505000000),
    (7558070850236462459 / 101010101010100000000),
    (1952084524233700017 / 101010101010100000000),
    (2363049687229098851 / 101010101010100000000),
    (1438378070487936323 / 50505050505050000000),
    (3904169048466389933 / 101010101010100000000),
    (1078783552865699717 / 25252525252525000000),
    (616447744495118453 / 101010101010100000000),
    (7191890352437661413 / 101010101010100000000),
    (924671616742172629 / 50505050505050000000),
    (9246716167420716189 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (13972815541880934093 / 101010101010100000000),
    (3493203885468970897 / 101010101010100000000),
    (431513421146481907 / 10101010101010000000),
    (14075556832629278751 / 101010101010100000000),
    (5334841522147543841 / 50505050505050000000),
    (4741510568072772633 / 50505050505050000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-735294117647 / 1562500000000),
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-68262892069361040112107650209092597 / 61327561327559487734487734500000000)
  upper := (-5471655882352920443 / 4915750000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (21647058823758167 / 19663000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((165182064372913113 / 148400000000000000), (43816541176470969371 / 39326000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((165182064372913113 / 148400000000000000) : ℚ) : ℝ) (((43816541176470969371 / 39326000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (482864367810083704781758315877670806 / 1846809104875107794535213875)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (471391531113357369 / 6313131313131250000),
    (3390462594720626239 / 101010101010100000000),
    (924671616742172629 / 20202020202020000000),
    (2260308396480754193 / 50505050505050000000),
    (1417829812337863351 / 20202020202020000000),
    (17671502008849624609 / 101010101010100000000),
    (333909194934645391 / 3156565656565625000),
    (3544574530844153327 / 50505050505050000000),
    (3287721303972281581 / 50505050505050000000),
    (10787835528658007271 / 101010101010100000000),
    (20152704180439622847 / 101010101010100000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1690993236027 / 1250000000000000000000),
    (708818593297 / 625000000000000000000),
    (2008849107461 / 2500000000000000000000),
    (2428418857753 / 2500000000000000000000),
    (9815389309871 / 10000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (11764705882353 / 50000000000000),
    (4705882352941 / 20000000000000),
    (1 / 25000000000000),
    (-1 / 25000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (239228346115734561003157654637202519 / 214646464646462500000000000000000000)
  upper := (2191485882352946239 / 1966300000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (482864367809941836096308315877670806 / 1846809104875107794535213875)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (471391531113357369 / 6313131313131250000),
    (1001727584803936173 / 25252525252525000000),
    (333909194934645391 / 12626262626262500000),
    (117125071454001799 / 1010101010101000000),
    (488021131058172479 / 25252525252525000000),
    (8116561969180844143 / 50505050505050000000),
    (12123472308394568633 / 101010101010100000000),
    (4828840665209572663 / 50505050505050000000),
    (3518889208157572213 / 25252525252525000000),
    (20152704180439622847 / 101010101010100000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1690993236027 / 1250000000000000000000),
    (708818593297 / 625000000000000000000),
    (2008849107461 / 2500000000000000000000),
    (2428418857753 / 2500000000000000000000),
    (9815389309871 / 10000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    (4705882352941 / 20000000000000),
    (-14117647058823 / 20000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-238699228468376798135707654637202519 / 214646464646462500000000000000000000)
  upper := (-1366649264705879167 / 1228937500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (3462184873956837 / 1404500000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((3717285999999998227 / 3342710000000000000), (313069411764706657 / 280900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3717285999999998227 / 3342710000000000000) : ℚ) : ℝ) (((313069411764706657 / 280900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (15254597314968281183358922437497833 / 72409545102035377560797555)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (3566053955300846229 / 99009900990100000000),
    (3826858770278936667 / 49504950495050000000),
    (3524738341046675643 / 49504950495050000000),
    (1409895336418868277 / 99009900990100000000),
    (3826858770278936667 / 24752475247525000000),
    (218198087779405239 / 24752475247525000000),
    (12756195900930118923 / 49504950495050000000),
    (11681989930327624281 / 99009900990100000000),
    (2719083863093319513 / 99009900990100000000),
    (5593004446167974781 / 24752475247525000000),
    (288623998129 / 3333333333333400000000),
    (252654667037 / 312500000000006250000),
    (915424909729 / 3333333333333400000000),
    (1305328112021 / 3333333333333400000000),
    (742511315669 / 2000000000000040000000),
    (1423994304023 / 5000000000000100000000),
    (116547152859 / 208333333333337500000),
    (9713675431013 / 10000000000000200000000),
    (13527945888217 / 10000000000000200000000),
    (708818593297 / 625000000000012500000),
    (2008849107461 / 2500000000000050000000),
    (9713675431013 / 10000000000000200000000),
    (9815389309871 / 10000000000000200000000),
    (1637429394983 / 1666666666666700000000),
    (5207094379 / 200000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (47058823529413 / 100000000000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (117210328187814827074446719225301919 / 105198019801983353960396039625000000)
  upper := (2190827058823540709 / 1966300000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1525459731497801534167742263218099937 / 7240954510203537756079755500)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (866336786389107297 / 24752475247525000000),
    (981891395005838427 / 12376237623762500000),
    (1523190497380966161 / 24752475247525000000),
    (735159711132561231 / 19801980198020000000),
    (12487644408279000213 / 99009900990100000000),
    (8560078828260597 / 495049504950500000),
    (28550380562477379639 / 99009900990100000000),
    (2996027589890218851 / 49504950495050000000),
    (5941701774906744033 / 99009900990100000000),
    (5593004446167974781 / 24752475247525000000),
    (288623998129 / 3333333333333400000000),
    (252654667037 / 312500000000006250000),
    (915424909729 / 3333333333333400000000),
    (1305328112021 / 3333333333333400000000),
    (742511315669 / 2000000000000040000000),
    (1423994304023 / 5000000000000100000000),
    (116547152859 / 208333333333337500000),
    (9713675431013 / 10000000000000200000000),
    (13527945888217 / 10000000000000200000000),
    (708818593297 / 625000000000012500000),
    (2008849107461 / 2500000000000050000000),
    (9713675431013 / 10000000000000200000000),
    (9815389309871 / 10000000000000200000000),
    (1637429394983 / 1666666666666700000000),
    (5207094379 / 200000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-117094515356608893675890095106680273 / 105198019801983353960396039625000000)
  upper := (-132883071428571289 / 119382500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (36800000000231133 / 33427100000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((23254537499999959 / 20891937500000000), (10954135294119648891 / 9831500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((23254537499999959 / 20891937500000000) : ℚ) : ℝ) (((10954135294119648891 / 9831500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (6860028909621603880704387502803472639 / 14774472839000862356281711000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (6309369008824491099 / 101010101010100000000),
    (1592490006611463411 / 50505050505050000000),
    (2363049687229098851 / 101010101010100000000),
    (1438378070487936323 / 50505050505050000000),
    (333909194934645391 / 6313131313131250000),
    (1438378070487936323 / 101010101010100000000),
    (82193032599281787 / 4040404040404000000),
    (7191890352437661413 / 101010101010100000000),
    (924671616742172629 / 50505050505050000000),
    (9246716167420716189 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (13972815541880934093 / 101010101010100000000),
    (205482581497699417 / 101010101010100000000),
    (10890576819408372131 / 101010101010100000000),
    (10787835528658007271 / 101010101010100000000),
    (5334841522147543841 / 50505050505050000000),
    (1896604227228907033 / 20202020202020000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1188235294117653 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-3 / 25000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    (-1 / 12500000000000),
    (3 / 12500000000000),
    (735294117647 / 1562500000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2733216310988417663444313157412873 / 2453102453102379509379509380000000)
  upper := (413363596004442263 / 371000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (6860028909624441254413387446055998459 / 14774472839000862356281711000)]
  mass := ![
    (43335749559571793 / 5050505050505000000),
    (7558070850236462459 / 101010101010100000000),
    (1952084524233700017 / 101010101010100000000),
    (2363049687229098851 / 101010101010100000000),
    (1438378070487936323 / 50505050505050000000),
    (3904169048466389933 / 101010101010100000000),
    (1078783552865699717 / 25252525252525000000),
    (616447744495118453 / 101010101010100000000),
    (7191890352437661413 / 101010101010100000000),
    (924671616742172629 / 50505050505050000000),
    (9246716167420716189 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (13972815541880934093 / 101010101010100000000),
    (3493203885468970897 / 101010101010100000000),
    (431513421146481907 / 10101010101010000000),
    (14075556832629278751 / 101010101010100000000),
    (5334841522147543841 / 50505050505050000000),
    (4741510568072772633 / 50505050505050000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-735294117647 / 1562500000000),
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-68262892069361040112107650209092597 / 61327561327559487734487734500000000)
  upper := (-5471655882352920443 / 4915750000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (21647058823758167 / 19663000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((43773247058821943219 / 39326000000000000000), (43816541176470730249 / 39326000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((43773247058821943219 / 39326000000000000000) : ℚ) : ℝ) (((43816541176470730249 / 39326000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (482864367810083704781758315877670806 / 1846809104875107794535213875)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (471391531113357369 / 6313131313131250000),
    (3390462594720626239 / 101010101010100000000),
    (924671616742172629 / 20202020202020000000),
    (2260308396480754193 / 50505050505050000000),
    (1417829812337863351 / 20202020202020000000),
    (17671502008849624609 / 101010101010100000000),
    (333909194934645391 / 3156565656565625000),
    (3544574530844153327 / 50505050505050000000),
    (3287721303972281581 / 50505050505050000000),
    (10787835528658007271 / 101010101010100000000),
    (20152704180439622847 / 101010101010100000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1690993236027 / 1250000000000000000000),
    (708818593297 / 625000000000000000000),
    (2008849107461 / 2500000000000000000000),
    (2428418857753 / 2500000000000000000000),
    (9815389309871 / 10000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (11764705882353 / 50000000000000),
    (4705882352941 / 20000000000000),
    (1 / 25000000000000),
    (-1 / 25000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (239228346115734561003157654637202519 / 214646464646462500000000000000000000)
  upper := (2191485882352946239 / 1966300000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (482864367809941836096308315877670806 / 1846809104875107794535213875)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (471391531113357369 / 6313131313131250000),
    (1001727584803936173 / 25252525252525000000),
    (333909194934645391 / 12626262626262500000),
    (117125071454001799 / 1010101010101000000),
    (488021131058172479 / 25252525252525000000),
    (8116561969180844143 / 50505050505050000000),
    (12123472308394568633 / 101010101010100000000),
    (4828840665209572663 / 50505050505050000000),
    (3518889208157572213 / 25252525252525000000),
    (20152704180439622847 / 101010101010100000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1690993236027 / 1250000000000000000000),
    (708818593297 / 625000000000000000000),
    (2008849107461 / 2500000000000000000000),
    (2428418857753 / 2500000000000000000000),
    (9815389309871 / 10000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    (4705882352941 / 20000000000000),
    (-14117647058823 / 20000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-238699228468376798135707654637202519 / 214646464646462500000000000000000000)
  upper := (-1366649264705879167 / 1228937500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (3462184873956837 / 1404500000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((2323303749999998061 / 2089193750000000000), (438297176470589349 / 393260000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2323303749999998061 / 2089193750000000000) : ℚ) : ℝ) (((438297176470589349 / 393260000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (15254597314968281183358922437497833 / 72409545102035377560797555)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (3566053955300846229 / 99009900990100000000),
    (3826858770278936667 / 49504950495050000000),
    (3524738341046675643 / 49504950495050000000),
    (1409895336418868277 / 99009900990100000000),
    (3826858770278936667 / 24752475247525000000),
    (218198087779405239 / 24752475247525000000),
    (12756195900930118923 / 49504950495050000000),
    (11681989930327624281 / 99009900990100000000),
    (2719083863093319513 / 99009900990100000000),
    (5593004446167974781 / 24752475247525000000),
    (288623998129 / 3333333333333400000000),
    (252654667037 / 312500000000006250000),
    (915424909729 / 3333333333333400000000),
    (1305328112021 / 3333333333333400000000),
    (742511315669 / 2000000000000040000000),
    (1423994304023 / 5000000000000100000000),
    (116547152859 / 208333333333337500000),
    (9713675431013 / 10000000000000200000000),
    (13527945888217 / 10000000000000200000000),
    (708818593297 / 625000000000012500000),
    (2008849107461 / 2500000000000050000000),
    (9713675431013 / 10000000000000200000000),
    (9815389309871 / 10000000000000200000000),
    (1637429394983 / 1666666666666700000000),
    (5207094379 / 200000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (47058823529413 / 100000000000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (117210328187814827074446719225301919 / 105198019801983353960396039625000000)
  upper := (2190827058823540709 / 1966300000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1525459731497801534167742263218099937 / 7240954510203537756079755500)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (866336786389107297 / 24752475247525000000),
    (981891395005838427 / 12376237623762500000),
    (1523190497380966161 / 24752475247525000000),
    (735159711132561231 / 19801980198020000000),
    (12487644408279000213 / 99009900990100000000),
    (8560078828260597 / 495049504950500000),
    (28550380562477379639 / 99009900990100000000),
    (2996027589890218851 / 49504950495050000000),
    (5941701774906744033 / 99009900990100000000),
    (5593004446167974781 / 24752475247525000000),
    (288623998129 / 3333333333333400000000),
    (252654667037 / 312500000000006250000),
    (915424909729 / 3333333333333400000000),
    (1305328112021 / 3333333333333400000000),
    (742511315669 / 2000000000000040000000),
    (1423994304023 / 5000000000000100000000),
    (116547152859 / 208333333333337500000),
    (9713675431013 / 10000000000000200000000),
    (13527945888217 / 10000000000000200000000),
    (708818593297 / 625000000000012500000),
    (2008849107461 / 2500000000000050000000),
    (9713675431013 / 10000000000000200000000),
    (9815389309871 / 10000000000000200000000),
    (1637429394983 / 1666666666666700000000),
    (5207094379 / 200000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-117094515356608893675890095106680273 / 105198019801983353960396039625000000)
  upper := (-132883071428571289 / 119382500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (36800000000231133 / 33427100000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((4377324705882344831 / 3932600000000000000), (1095413529412086693 / 983150000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4377324705882344831 / 3932600000000000000) : ℚ) : ℝ) (((1095413529412086693 / 983150000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (11500721976689982477009665883875662469 / 73872364195004311781408555000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (6309369008824491099 / 101010101010100000000),
    (924671616742172629 / 25252525252525000000),
    (616447744495118453 / 101010101010100000000),
    (4212392920713444109 / 101010101010100000000),
    (5239805828204971497 / 101010101010100000000),
    (1438378070487936323 / 101010101010100000000),
    (256853226872881847 / 101010101010100000000),
    (4494931470273917171 / 50505050505050000000),
    (3287721303972281581 / 101010101010100000000),
    (3904169048466389933 / 101010101010100000000),
    (11096059400905061447 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (1823657910796754043 / 12626262626262500000),
    (421239292071445421 / 2525252525252500000),
    (873300971366990199 / 50505050505050000000),
    (7816043693739562281 / 50505050505050000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-12195121951219 / 50000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2204006961681978449703364364210775557 / 2070707070707008585858585859000000000)
  upper := (2989826829268296169 / 2809000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (57503609884482712374720178308834368907609090883 / 369361820975021558907042775000000000000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (6309369008824491099 / 101010101010100000000),
    (924671616742172629 / 25252525252525000000),
    (924671616742172629 / 50505050505050000000),
    (924671616742172629 / 50505050505050000000),
    (256853226872881847 / 25252525252525000000),
    (333909194934645391 / 6313131313131250000),
    (1746601942734990499 / 50505050505050000000),
    (7191890352437661413 / 101010101010100000000),
    (3287721303972281581 / 101010101010100000000),
    (3904169048466389933 / 101010101010100000000),
    (11096059400905061447 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (1823657910796754043 / 12626262626262500000),
    (421239292071445421 / 2525252525252500000),
    (873300971366990199 / 50505050505050000000),
    (7816043693739562281 / 50505050505050000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-546317379695402114337468092904529401 / 517676767676752146464646464750000000)
  upper := (-8300344390243886577 / 7865200000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (355853658536713481 / 39326000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((4139238861788445869 / 3932600000000000000), (262197347560975613 / 245787500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4139238861788445869 / 3932600000000000000) : ℚ) : ℝ) (((262197347560975613 / 245787500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (6724186752994451614317033206186977303 / 14481909020407075512159511000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (462057045348736431 / 6188118811881250000),
    (6646649443116673221 / 99009900990100000000),
    (241696343386006839 / 19801980198020000000),
    (149046078421420389 / 3960396039604000000),
    (12756195900930118923 / 99009900990100000000),
    (852650989167549429 / 19801980198020000000),
    (2888145419951218779 / 9900990099010000000),
    (4794902978945029137 / 19801980198020000000),
    (4647619269695093967 / 49504950495050000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (1957992168031 / 5000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    (100000000000001 / 100000000000000),
    (-100000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (1082607404993307162651118359770549603 / 1014851485148525000000000000000000000)
  upper := (20975787804878064763 / 19663000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (6860028909701076433039175554823225903 / 14774472839000862356281711000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (471391531113357369 / 6313131313131250000),
    (9631996007720443 / 3156565656565625000),
    (1417829812337863351 / 20202020202020000000),
    (4417875502212153627 / 101010101010100000000),
    (3553136305073687099 / 25252525252525000000),
    (97261755242533953 / 4040404040404000000),
    (3795488026846129453 / 12626262626262500000),
    (6069762817537724753 / 25252525252525000000),
    (1896604227228907033 / 20202020202020000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (1957992168031 / 5000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-90199999999999669 / 82000000000000000), 0, Sum.elim ![
    0,
    0,
    (4878048780487 / 20000000000000),
    (66666666666671 / 100000000000000),
    (-46666666666667 / 20000000000000),
    (83333333333333 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    (9 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-1089756290872891233864309804678530203 / 1035353535353525000000000000000000000)
  upper := (-1697087933333323616147 / 1612366000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (22926666666677694419 / 1612366000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((51740485772357672737 / 49157500000000000000), (20975787804878064763 / 19663000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((51740485772357672737 / 49157500000000000000) : ℚ) : ℝ) (((20975787804878064763 / 19663000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1193428582898545422640859 / 2925345622122200)]
  mass := ![
    (4290239206397607507 / 500000000000000000000),
    (174061133516688647427 / 2000000000000000000000),
    (10171387784186121141 / 5000000000000000000000),
    (33057010298529893709 / 1250000000000000000000),
    (10171387784186121141 / 10000000000000000000000),
    (752682696028072964451 / 10000000000000000000000),
    (386512735798172603367 / 2500000000000000000000),
    (864567961654320297 / 50000000000000000000),
    (1495194004271959807761 / 5000000000000000000000),
    (8025860673441392463 / 39062500000000000000),
    (1232263630051263576261 / 10000000000000000000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (330570106291 / 2500000000000000000000),
    (81371103087 / 500000000000000000000),
    (387784163149 / 1250000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(11 / 10), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    1,
    (-1),
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (4373733916172902237110671 / 4100000000000000000000000)
  upper := (262197347560975613 / 245787500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (73755953107105039727022711719048009 / 182834101382637500000000000)]
  mass := ![
    (4290239206397607507 / 500000000000000000000),
    (174061133516688647427 / 2000000000000000000000),
    (24411330681986690739 / 2000000000000000000000),
    (91542490057475090271 / 5000000000000000000000),
    (305141633524883634237 / 5000000000000000000000),
    (33057010298529893709 / 2500000000000000000000),
    (351760494202295022801 / 2500000000000000000000),
    (9628913769010861347 / 400000000000000000000),
    (3085320961196090079507 / 10000000000000000000000),
    (401430771214992247707 / 2000000000000000000000),
    (1255996868214331192257 / 10000000000000000000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (330570106291 / 2500000000000000000000),
    (81371103087 / 500000000000000000000),
    (387784163149 / 1250000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-219999999999991 / 200000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (33333333333333 / 50000000000000),
    (-58333333333333 / 25000000000000),
    (33333333333333 / 20000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2157717455928340393051393 / 2050000000000000000000000)
  upper := (-4139238861788445869 / 3932600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (7988385598166277 / 561800000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((4139238861788445869 / 3932600000000000000), (262197347560975613 / 245787500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4139238861788445869 / 3932600000000000000) : ℚ) : ℝ) (((262197347560975613 / 245787500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (11500721976689982477009665883875662469 / 73872364195004311781408555000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (6309369008824491099 / 101010101010100000000),
    (924671616742172629 / 25252525252525000000),
    (616447744495118453 / 101010101010100000000),
    (4212392920713444109 / 101010101010100000000),
    (5239805828204971497 / 101010101010100000000),
    (1438378070487936323 / 101010101010100000000),
    (256853226872881847 / 101010101010100000000),
    (4494931470273917171 / 50505050505050000000),
    (3287721303972281581 / 101010101010100000000),
    (3904169048466389933 / 101010101010100000000),
    (11096059400905061447 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (1823657910796754043 / 12626262626262500000),
    (421239292071445421 / 2525252525252500000),
    (873300971366990199 / 50505050505050000000),
    (7816043693739562281 / 50505050505050000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-12195121951219 / 50000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2204006961681978449703364364210775557 / 2070707070707008585858585859000000000)
  upper := (2989826829268296169 / 2809000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (57503609884482712374720178308834368907609090883 / 369361820975021558907042775000000000000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (6309369008824491099 / 101010101010100000000),
    (924671616742172629 / 25252525252525000000),
    (924671616742172629 / 50505050505050000000),
    (924671616742172629 / 50505050505050000000),
    (256853226872881847 / 25252525252525000000),
    (333909194934645391 / 6313131313131250000),
    (1746601942734990499 / 50505050505050000000),
    (7191890352437661413 / 101010101010100000000),
    (3287721303972281581 / 101010101010100000000),
    (3904169048466389933 / 101010101010100000000),
    (11096059400905061447 / 101010101010100000000),
    (2260308396480754193 / 101010101010100000000),
    (1823657910796754043 / 12626262626262500000),
    (421239292071445421 / 2525252525252500000),
    (873300971366990199 / 50505050505050000000),
    (7816043693739562281 / 50505050505050000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-546317379695402114337468092904529401 / 517676767676752146464646464750000000)
  upper := (-8300344390243886577 / 7865200000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (355853658536713481 / 39326000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((4139238861788445869 / 3932600000000000000), (262197347560975613 / 245787500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4139238861788445869 / 3932600000000000000) : ℚ) : ℝ) (((262197347560975613 / 245787500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (6724186752994451614317033206186977303 / 14481909020407075512159511000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (462057045348736431 / 6188118811881250000),
    (6646649443116673221 / 99009900990100000000),
    (241696343386006839 / 19801980198020000000),
    (149046078421420389 / 3960396039604000000),
    (12756195900930118923 / 99009900990100000000),
    (852650989167549429 / 19801980198020000000),
    (2888145419951218779 / 9900990099010000000),
    (4794902978945029137 / 19801980198020000000),
    (4647619269695093967 / 49504950495050000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (1957992168031 / 5000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    (100000000000001 / 100000000000000),
    (-100000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (1082607404993307162651118359770549603 / 1014851485148525000000000000000000000)
  upper := (20975787804878064763 / 19663000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (6860028909701076433039175554823225903 / 14774472839000862356281711000)]
  mass := ![
    (176504268722836083 / 20202020202020000000),
    (471391531113357369 / 6313131313131250000),
    (9631996007720443 / 3156565656565625000),
    (1417829812337863351 / 20202020202020000000),
    (4417875502212153627 / 101010101010100000000),
    (3553136305073687099 / 25252525252525000000),
    (97261755242533953 / 4040404040404000000),
    (3795488026846129453 / 12626262626262500000),
    (6069762817537724753 / 25252525252525000000),
    (1896604227228907033 / 20202020202020000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (1957992168031 / 5000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-90199999999999669 / 82000000000000000), 0, Sum.elim ![
    0,
    0,
    (4878048780487 / 20000000000000),
    (66666666666671 / 100000000000000),
    (-46666666666667 / 20000000000000),
    (83333333333333 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    (9 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-1089756290872891233864309804678530203 / 1035353535353525000000000000000000000)
  upper := (-1697087933333323616147 / 1612366000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (22926666666677694419 / 1612366000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((51740485772357672737 / 49157500000000000000), (20975787804878064763 / 19663000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((51740485772357672737 / 49157500000000000000) : ℚ) : ℝ) (((20975787804878064763 / 19663000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1193428582898545422640859 / 2925345622122200)]
  mass := ![
    (4290239206397607507 / 500000000000000000000),
    (174061133516688647427 / 2000000000000000000000),
    (10171387784186121141 / 5000000000000000000000),
    (33057010298529893709 / 1250000000000000000000),
    (10171387784186121141 / 10000000000000000000000),
    (752682696028072964451 / 10000000000000000000000),
    (386512735798172603367 / 2500000000000000000000),
    (864567961654320297 / 50000000000000000000),
    (1495194004271959807761 / 5000000000000000000000),
    (8025860673441392463 / 39062500000000000000),
    (1232263630051263576261 / 10000000000000000000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (330570106291 / 2500000000000000000000),
    (81371103087 / 500000000000000000000),
    (387784163149 / 1250000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(11 / 10), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    1,
    (-1),
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (4373733916172902237110671 / 4100000000000000000000000)
  upper := (262197347560975613 / 245787500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (73755953107105039727022711719048009 / 182834101382637500000000000)]
  mass := ![
    (4290239206397607507 / 500000000000000000000),
    (174061133516688647427 / 2000000000000000000000),
    (24411330681986690739 / 2000000000000000000000),
    (91542490057475090271 / 5000000000000000000000),
    (305141633524883634237 / 5000000000000000000000),
    (33057010298529893709 / 2500000000000000000000),
    (351760494202295022801 / 2500000000000000000000),
    (9628913769010861347 / 400000000000000000000),
    (3085320961196090079507 / 10000000000000000000000),
    (401430771214992247707 / 2000000000000000000000),
    (1255996868214331192257 / 10000000000000000000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (330570106291 / 2500000000000000000000),
    (81371103087 / 500000000000000000000),
    (387784163149 / 1250000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-219999999999991 / 200000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (33333333333333 / 50000000000000),
    (-58333333333333 / 25000000000000),
    (33333333333333 / 20000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2157717455928340393051393 / 2050000000000000000000000)
  upper := (-4139238861788445869 / 3932600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (7988385598166277 / 561800000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((4139238861788445869 / 3932600000000000000), (262197347560975613 / 245787500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4139238861788445869 / 3932600000000000000) : ℚ) : ℝ) (((262197347560975613 / 245787500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (339571431031733545183141067957145149 / 731336405530550000000000000)]
  mass := ![
    (17473922603560772217 / 1999999999999960000000),
    (89232504553374945543 / 1428571428571400000000),
    (157656510654534877689 / 4999999999999900000000),
    (335655796877341997661 / 9999999999999800000000),
    (8137110227328896913 / 999999999999980000000),
    (34964145508058541423 / 2499999999999950000000),
    (775568318542416737019 / 9999999999999800000000),
    (61028326705016726847 / 9999999999999800000000),
    (711997144891328479887 / 9999999999999800000000),
    (91542490057475090271 / 4999999999999900000000),
    (915424900574650902711 / 9999999999999800000000),
    (31967218750227809301 / 1428571428571400000000),
    (1945277913721120668261 / 9999999999999800000000),
    (278441740591482566241 / 4999999999999900000000),
    (1749478698876112836291 / 9999999999999800000000),
    (354472864277971321773 / 9999999999999800000000),
    (187763818495661796267 / 1999999999999960000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (14448456454507949519409 / 249999999999995000000000)
  upper := (2272800000000067863 / 39326000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (8489285775705854526881944540135860670058700000113 / 18283410138263750000000000000000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (624627531873624618801 / 10000000000000000000000),
    (157656510654534877689 / 5000000000000000000000),
    (335655796877341997661 / 10000000000000000000000),
    (8137110227328896913 / 1000000000000000000000),
    (25428469460415302853 / 2500000000000000000000),
    (25428469460415302853 / 2500000000000000000000),
    (355998572445714239943 / 5000000000000000000000),
    (61028326705016726847 / 10000000000000000000000),
    (711997144891328479887 / 10000000000000000000000),
    (91542490057475090271 / 5000000000000000000000),
    (915424900574650902711 / 10000000000000000000000),
    (223770531251594665107 / 10000000000000000000000),
    (1593517419518925645459 / 10000000000000000000000),
    (562816790723532036483 / 10000000000000000000000),
    (345827184661628118801 / 10000000000000000000000),
    (1749478698876112836291 / 10000000000000000000000),
    (354472864277971321773 / 10000000000000000000000),
    (469409546239204490667 / 5000000000000000000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-157147943942930289630399693688567359 / 6249999999999875000000000000000000000)
  upper := (-988799999999984457 / 39326000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (642000000000041703 / 19663000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((395314285713500497 / 19663000000000000000), (181371428571429869 / 2809000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((395314285713500497 / 19663000000000000000) : ℚ) : ℝ) (((181371428571429869 / 2809000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (105204119418758286642286793452429907 / 499376173117485362488259000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6184431008649748701 / 99009900990100000000),
    (2416963433861058489 / 99009900990100000000),
    (100706809744417041 / 99009900990100000000),
    (327297131668612809 / 6188118811881250000),
    (8200411650598852971 / 99009900990100000000),
    (1122161594292245331 / 12376237623762500000),
    (10098255458040216687 / 99009900990100000000),
    (5199588498339758061 / 19801980198020000000),
    (2140019707064159151 / 24752475247525000000),
    (5593004446167974781 / 24752475247525000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (1957992168031 / 5000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (3196434159256715075760179761657191 / 49504950495050000000000000000000000)
  upper := (181371428571429869 / 2809000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (3050919463048938384028782224412889303 / 14481909020407075512159511000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6184431008649748701 / 99009900990100000000),
    (2416963433861058489 / 99009900990100000000),
    (100706809744417041 / 99009900990100000000),
    (327297131668612809 / 6188118811881250000),
    (2301869937010013271 / 24752475247525000000),
    (6963156559454572323 / 99009900990100000000),
    (3150684476282263833 / 99009900990100000000),
    (809251149730260699 / 12376237623762500000),
    (27478572373056847779 / 99009900990100000000),
    (2140019707064159151 / 24752475247525000000),
    (5593004446167974781 / 24752475247525000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (1957992168031 / 5000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-995271031990901023980179761657191 / 49504950495050000000000000000000000)
  upper := (-564734693877529083 / 28090000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (1248979591836769607 / 28090000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((564734693877529083 / 28090000000000000000), (181371428571429869 / 2809000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((564734693877529083 / 28090000000000000000) : ℚ) : ℝ) (((181371428571429869 / 2809000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (6724186753157009744839357084707925303 / 14481909020407075512159511000)]
  mass := ![
    (42477615904926807 / 4950495049505000000),
    (1723377559571174727 / 19801980198020000000),
    (100706809744417041 / 49504950495050000000),
    (3826858770278936667 / 99009900990100000000),
    (327297131668612809 / 24752475247525000000),
    (8200411650598852971 / 99009900990100000000),
    (415487523630273237 / 3960396039604000000),
    (1878361835318361657 / 24752475247525000000),
    (13586427636023841093 / 49504950495050000000),
    (19378507865025810501 / 99009900990100000000),
    (1444198593487716891 / 12376237623762500000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (330570106291 / 2500000000000000000000),
    (81371103087 / 500000000000000000000),
    (387784163149 / 1250000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (3196434159256774481700179761657191 / 49504950495050000000000000000000000)
  upper := (181371428571429869 / 2809000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (84892857757321450847562711355102139 / 182834101382637500000000000)]
  mass := ![
    (4290239206397607507 / 500000000000000000000),
    (174061133516688647427 / 2000000000000000000000),
    (10171387784186121141 / 5000000000000000000000),
    (386512735798172603367 / 10000000000000000000000),
    (33057010298529893709 / 2500000000000000000000),
    (232488863638011340371 / 2500000000000000000000),
    (703278812504911804623 / 10000000000000000000000),
    (318219132104508647133 / 10000000000000000000000),
    (81734366122756330599 / 1250000000000000000000),
    (2775335809678741625679 / 10000000000000000000000),
    (1957229294367606860601 / 10000000000000000000000),
    (145864057942259405991 / 1250000000000000000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (330570106291 / 2500000000000000000000),
    (81371103087 / 500000000000000000000),
    (387784163149 / 1250000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (13527945888217 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-5026118711554050171099 / 250000000000000000000000)
  upper := (-564734693877529083 / 28090000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (1248979591836769607 / 28090000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((564734693877529083 / 28090000000000000000), (181371428571429869 / 2809000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((564734693877529083 / 28090000000000000000) : ℚ) : ℝ) (((181371428571429869 / 2809000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (339571431031733545183141067957145149 / 731336405530550000000000000)]
  mass := ![
    (17473922603560772217 / 1999999999999960000000),
    (89232504553374945543 / 1428571428571400000000),
    (157656510654534877689 / 4999999999999900000000),
    (335655796877341997661 / 9999999999999800000000),
    (8137110227328896913 / 999999999999980000000),
    (34964145508058541423 / 2499999999999950000000),
    (775568318542416737019 / 9999999999999800000000),
    (61028326705016726847 / 9999999999999800000000),
    (711997144891328479887 / 9999999999999800000000),
    (91542490057475090271 / 4999999999999900000000),
    (915424900574650902711 / 9999999999999800000000),
    (31967218750227809301 / 1428571428571400000000),
    (1945277913721120668261 / 9999999999999800000000),
    (278441740591482566241 / 4999999999999900000000),
    (1749478698876112836291 / 9999999999999800000000),
    (354472864277971321773 / 9999999999999800000000),
    (187763818495661796267 / 1999999999999960000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (14448456454507949519409 / 249999999999995000000000)
  upper := (2272800000000067863 / 39326000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (8489285775705854526881944540135860670058700000113 / 18283410138263750000000000000000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (624627531873624618801 / 10000000000000000000000),
    (157656510654534877689 / 5000000000000000000000),
    (335655796877341997661 / 10000000000000000000000),
    (8137110227328896913 / 1000000000000000000000),
    (25428469460415302853 / 2500000000000000000000),
    (25428469460415302853 / 2500000000000000000000),
    (355998572445714239943 / 5000000000000000000000),
    (61028326705016726847 / 10000000000000000000000),
    (711997144891328479887 / 10000000000000000000000),
    (91542490057475090271 / 5000000000000000000000),
    (915424900574650902711 / 10000000000000000000000),
    (223770531251594665107 / 10000000000000000000000),
    (1593517419518925645459 / 10000000000000000000000),
    (562816790723532036483 / 10000000000000000000000),
    (345827184661628118801 / 10000000000000000000000),
    (1749478698876112836291 / 10000000000000000000000),
    (354472864277971321773 / 10000000000000000000000),
    (469409546239204490667 / 5000000000000000000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-157147943942930289630399693688567359 / 6249999999999875000000000000000000000)
  upper := (-988799999999984457 / 39326000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (642000000000041703 / 19663000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((564734693877529083 / 28090000000000000000), (181371428571429869 / 2809000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((564734693877529083 / 28090000000000000000) : ℚ) : ℝ) (((181371428571429869 / 2809000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (423 / 100),
    (17 / 4),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (7703571644428014966351976096483983626764610206409 / 36566820276527500000000000000000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (87500015425299836997 / 2500000000000000000000),
    (99171030895589681127 / 1250000000000000000000),
    (33057010298529893709 / 1250000000000000000000),
    (228856225143737725677 / 10000000000000000000000),
    (104892436524175624269 / 1250000000000000000000),
    (258643860797261366163 / 5000000000000000000000),
    (238882307388076902231 / 2000000000000000000000),
    (2600969161950208120401 / 10000000000000000000000),
    (216141990413480074251 / 2500000000000000000000),
    (564893449062965452881 / 2500000000000000000000),
    (288623998129 / 3333333333333400000000),
    (252654667037 / 312500000000006250000),
    (915424909729 / 3333333333333400000000),
    (1305328112021 / 3333333333333400000000),
    (26752869179 / 52083333333334375000),
    (4882266185221 / 10000000000000200000000),
    (1067995728017 / 2500000000000050000000),
    (7577683974979 / 10000000000000200000000),
    (13527945888217 / 10000000000000200000000),
    (7679397853837 / 5000000000000100000000),
    (915424909729 / 666666666666680000000),
    (9815389309871 / 10000000000000200000000),
    (1637429394983 / 1666666666666700000000),
    (5207094379 / 200000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (269033208404112232873937822258083711 / 4166666666666750000000000000000000000)
  upper := (181371428571429869 / 2809000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1925892911047873810291539476649896815123855102139 / 9141705069131875000000000000000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (87500015425299836997 / 2500000000000000000000),
    (99171030895589681127 / 1250000000000000000000),
    (33057010298529893709 / 1250000000000000000000),
    (232488863638011340371 / 2500000000000000000000),
    (703278812504911804623 / 10000000000000000000000),
    (318219132104508647133 / 10000000000000000000000),
    (81734366122756330599 / 1250000000000000000000),
    (2775335809678741625679 / 10000000000000000000000),
    (216141990413480074251 / 2500000000000000000000),
    (564893449062965452881 / 2500000000000000000000),
    (288623998129 / 3333333333333400000000),
    (252654667037 / 312500000000006250000),
    (915424909729 / 3333333333333400000000),
    (1305328112021 / 3333333333333400000000),
    (26752869179 / 52083333333334375000),
    (4882266185221 / 10000000000000200000000),
    (1067995728017 / 2500000000000050000000),
    (7577683974979 / 10000000000000200000000),
    (13527945888217 / 10000000000000200000000),
    (7679397853837 / 5000000000000100000000),
    (915424909729 / 666666666666680000000),
    (9815389309871 / 10000000000000200000000),
    (1637429394983 / 1666666666666700000000),
    (5207094379 / 200000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-20942161298142294556130897867774137 / 1041666666666687500000000000000000000)
  upper := (-564734693877529083 / 28090000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (1248979591836769607 / 28090000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((564734693877529083 / 28090000000000000000), (181371428571429869 / 2809000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((564734693877529083 / 28090000000000000000) : ℚ) : ℝ) (((181371428571429869 / 2809000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (4527619080457422694890567195869234721 / 9751152073740861689708141480)]
  mass := ![
    (1430079735465869169 / 166666666666670000000),
    (69417548253457843857 / 833333333333350000000),
    (24015776712608897139 / 416666666666675000000),
    (276080525570161383357 / 3333333333333400000000),
    (13988079962219198979 / 133333333333336000000),
    (63238181789051509119 / 833333333333350000000),
    (457409730412802650131 / 1666666666666700000000),
    (652409764789202286867 / 3333333333333400000000),
    (388970821179391749309 / 3333333333333400000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (3407414941769 / 5000000000000000000000),
    (115953821899 / 200000000000000000000),
    (10629100340741 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (67258302101027963052432564969740121 / 1041666666666687500000000000000000000)
  upper := (181371428571429869 / 2809000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (268967470122109713578341269174535383 / 579276360816283020486380440)]
  mass := ![
    (42477615904926807 / 4950495049505000000),
    (2061907373865084471 / 24752475247525000000),
    (713339902354719717 / 12376237623762500000),
    (2301869937010013271 / 24752475247525000000),
    (6963156559454572323 / 99009900990100000000),
    (3150684476282263833 / 99009900990100000000),
    (809251149730260699 / 12376237623762500000),
    (27478572373056847779 / 99009900990100000000),
    (19378507865025810501 / 99009900990100000000),
    (11553588747902725227 / 99009900990100000000),
    (865871994387 / 10000000000000000000000),
    (233583314751 / 312500000000000000000),
    (244113309261 / 2000000000000000000000),
    (1067995728017 / 5000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (3407414941769 / 5000000000000000000000),
    (115953821899 / 200000000000000000000),
    (10629100340741 / 10000000000000000000000),
    (7679397853837 / 5000000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-1244088789988626279974482127814063 / 61881188118812500000000000000000000)
  upper := (-564734693877529083 / 28090000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (1248979591836769607 / 28090000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((564734693877529083 / 28090000000000000000), (181371428571429869 / 2809000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((564734693877529083 / 28090000000000000000) : ℚ) : ℝ) (((181371428571429869 / 2809000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (14091231135190020322494192777430942334582531827 / 90511931377544221950996943750000000000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6184431008649748701 / 99009900990100000000),
    (906361287697773171 / 24752475247525000000),
    (604240858465512147 / 99009900990100000000),
    (80565447795335613 / 2475247524752500000),
    (3222617911814414619 / 99009900990100000000),
    (3713563609316838783 / 49504950495050000000),
    (5866171667598678777 / 99009900990100000000),
    (906361287697773171 / 49504950495050000000),
    (2832379024055417397 / 24752475247525000000),
    (2366610028988354919 / 99009900990100000000),
    (4632513248232292797 / 99009900990100000000),
    (115393219498543041 / 618811881188125000),
    (4296823882420869657 / 99009900990100000000),
    (2719083863093319513 / 49504950495050000000),
    (8660785637999073447 / 99009900990100000000),
    (2748037070894876541 / 24752475247525000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-37 / 25),
    0,
    (-194999999999999 / 100000000000000),
    (7 / 10),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (76078242633452137914448435476280872071001243427 / 123762376237622524752475247500000000000000000000)
  upper := (120870860000000171 / 196630000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (6155115740060282079621684097138905139299575671 / 36204772551017688780398777500000000000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6184431008649748701 / 99009900990100000000),
    (906361287697773171 / 24752475247525000000),
    (604240858465512147 / 99009900990100000000),
    (1057421502313903683 / 24752475247525000000),
    (604240858465512147 / 49504950495050000000),
    (251767024360547553 / 24752475247525000000),
    (8308311803896089051 / 99009900990100000000),
    (1787545872959194557 / 49504950495050000000),
    (3222617911814414619 / 99009900990100000000),
    (2832379024055417397 / 24752475247525000000),
    (2366610028988354919 / 99009900990100000000),
    (4632513248232292797 / 99009900990100000000),
    (21148430046279063759 / 99009900990100000000),
    (11749127803489908909 / 99009900990100000000),
    (3738320700045505497 / 24752475247525000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (13 / 10),
    0,
    (-1099 / 2000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (157 / 1000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-29344947519968695139901820340892396192842362471 / 49504950495049009900990099000000000000000000000)
  upper := (-72847474999999989 / 122893750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (21574500000000943 / 983150000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((155759491721216747 / 265000000000000000), (115079423180593251 / 185500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((155759491721216747 / 265000000000000000) : ℚ) : ℝ) (((115079423180593251 / 185500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (67446429361319492623829316740816103 / 182834101382637500000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (115916562908734359321 / 2000000000000000000000),
    (334202741479672551783 / 10000000000000000000000),
    (459165505685044897233 / 10000000000000000000000),
    (26518261008717387261 / 1250000000000000000000),
    (552161051140289433381 / 5000000000000000000000),
    (613915905544140883167 / 2500000000000000000000),
    (793126071265039208037 / 5000000000000000000000),
    (64321918939880804169 / 2000000000000000000000),
    (437369674719003209073 / 5000000000000000000000),
    (1984946326079436540711 / 10000000000000000000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1690993236027 / 1250000000000000000000),
    (708818593297 / 625000000000000000000),
    (2008849107461 / 2500000000000000000000),
    (2428418857753 / 2500000000000000000000),
    (9815389309871 / 10000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (5357142857143 / 25000000000000),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (155093562196723705910833684767948503 / 250000000000000000000000000000000000)
  upper := (8713156326530633 / 14045000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (840523344147917509950891179193266106 / 1810238627550884439019938875)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6788671867114270749 / 99009900990100000000),
    (604240858465512147 / 49504950495050000000),
    (6646649443116673221 / 99009900990100000000),
    (2618377053349892571 / 99009900990100000000),
    (2517670243604485431 / 24752475247525000000),
    (21292296917343365331 / 99009900990100000000),
    (2323449967669460487 / 9900990099010000000),
    (155101974525217863 / 1237623762376250000),
    (6938519357786092857 / 49504950495050000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1690993236027 / 1250000000000000000000),
    (708818593297 / 625000000000000000000),
    (2008849107461 / 2500000000000000000000),
    (2428418857753 / 2500000000000000000000),
    (9815389309871 / 10000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-599999999999879 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (2999999999997 / 50000000000000),
    (4500000000003 / 50000000000000),
    (-1836428571429 / 10000000000000),
    (2397142857143 / 10000000000000),
    0,
    (-5607142857143 / 12500000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-14548803639442252670163997465697174549 / 24752475247525000000000000000000000000)
  upper := (-11557354285711923077 / 19663000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (641064571430963123 / 19663000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((288933857142856749 / 491575000000000000), (8713156326530633 / 14045000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((288933857142856749 / 491575000000000000) : ℚ) : ℝ) (((8713156326530633 / 14045000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (2846428689404250608754046543491996095714240816103 / 18283410138263750000000000000000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (46667761580222379531 / 625000000000000000000),
    (167101370739886275891 / 10000000000000000000000),
    (459165505685044897233 / 10000000000000000000000),
    (26518261008717387261 / 1250000000000000000000),
    (552161051140289433381 / 5000000000000000000000),
    (613915905544140883167 / 2500000000000000000000),
    (260944531843654655469 / 2500000000000000000000),
    (1189568018948019691563 / 10000000000000000000000),
    (549254940344750541627 / 10000000000000000000000),
    (874739349437906418147 / 10000000000000000000000),
    (277551744160382530641 / 2500000000000000000000),
    (865871994387 / 10000000000000100000000),
    (233583314751 / 312500000000003125000),
    (244113309261 / 2000000000000020000000),
    (1067995728017 / 5000000000000050000000),
    (3915984336063 / 10000000000000100000000),
    (80258607537 / 156250000000001562500),
    (1403651528251 / 2000000000000020000000),
    (9713675431013 / 10000000000000100000000),
    (1690993236027 / 1250000000000012500000),
    (708818593297 / 625000000000006250000),
    (2008849107461 / 2500000000000025000000),
    (9713675431013 / 10000000000000100000000),
    (9815389309871 / 10000000000000100000000),
    (4912288184949 / 5000000000000050000000),
    (5207094379 / 200000000000002000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (5357142857143 / 25000000000000),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (15509356219672520834645605542719463489679767948503 / 25000000000000250000000000000000000000000000000000)
  upper := (8713156326530633 / 14045000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (14232143447353143145043162660203941 / 91417050691318750000000000)]
  mass := ![
    (42477615904926807 / 4950495049505000000),
    (500790433711897593 / 6188118811881250000),
    (6646649443116673221 / 99009900990100000000),
    (2618377053347912373 / 99009900990100000000),
    (5035340487209960961 / 49504950495050000000),
    (21292296917343365331 / 99009900990100000000),
    (2323449967669460487 / 9900990099010000000),
    (439872958275527799 / 3960396039604000000),
    (15288372720701419779 / 99009900990100000000),
    (865871994387 / 10000000000000100000000),
    (233583314751 / 312500000000003125000),
    (244113309261 / 2000000000000020000000),
    (1067995728017 / 5000000000000050000000),
    (3915984336063 / 10000000000000100000000),
    (80258607537 / 156250000000001562500),
    (1403651528251 / 2000000000000020000000),
    (9713675431013 / 10000000000000100000000),
    (1690993236027 / 1250000000000012500000),
    (708818593297 / 625000000000006250000),
    (2008849107461 / 2500000000000025000000),
    (9713675431013 / 10000000000000100000000),
    (9815389309871 / 10000000000000100000000),
    (4912288184949 / 5000000000000050000000),
    (5207094379 / 200000000000002000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-599999999999957 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (8999999999999 / 100000000000000),
    (-3672857142857 / 20000000000000),
    (5992857142857 / 25000000000000),
    0,
    (-44857142857143 / 100000000000000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-73471458379183311484328791638106741 / 125000000000001250000000000000000000)
  upper := (-11557354285713460491 / 19663000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (641064571429425709 / 19663000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1651050612244891811 / 2809000000000000000), (8713156326530633 / 14045000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1651050612244891811 / 2809000000000000000) : ℚ) : ℝ) (((8713156326530633 / 14045000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (14091231135190020322494192777430942334582531827 / 90511931377544221950996943750000000000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6184431008649748701 / 99009900990100000000),
    (906361287697773171 / 24752475247525000000),
    (604240858465512147 / 99009900990100000000),
    (80565447795335613 / 2475247524752500000),
    (3222617911814414619 / 99009900990100000000),
    (3713563609316838783 / 49504950495050000000),
    (5866171667598678777 / 99009900990100000000),
    (906361287697773171 / 49504950495050000000),
    (2832379024055417397 / 24752475247525000000),
    (2366610028988354919 / 99009900990100000000),
    (4632513248232292797 / 99009900990100000000),
    (115393219498543041 / 618811881188125000),
    (4296823882420869657 / 99009900990100000000),
    (2719083863093319513 / 49504950495050000000),
    (8660785637999073447 / 99009900990100000000),
    (2748037070894876541 / 24752475247525000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-37 / 25),
    0,
    (-194999999999999 / 100000000000000),
    (7 / 10),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (76078242633452137914448435476280872071001243427 / 123762376237622524752475247500000000000000000000)
  upper := (120870860000000171 / 196630000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (6155115740060282079621684097138905139299575671 / 36204772551017688780398777500000000000)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6184431008649748701 / 99009900990100000000),
    (906361287697773171 / 24752475247525000000),
    (604240858465512147 / 99009900990100000000),
    (1057421502313903683 / 24752475247525000000),
    (604240858465512147 / 49504950495050000000),
    (251767024360547553 / 24752475247525000000),
    (8308311803896089051 / 99009900990100000000),
    (1787545872959194557 / 49504950495050000000),
    (3222617911814414619 / 99009900990100000000),
    (2832379024055417397 / 24752475247525000000),
    (2366610028988354919 / 99009900990100000000),
    (4632513248232292797 / 99009900990100000000),
    (21148430046279063759 / 99009900990100000000),
    (11749127803489908909 / 99009900990100000000),
    (3738320700045505497 / 24752475247525000000),
    (865871994387 / 9999999999999800000000),
    (233583314751 / 312499999999993750000),
    (244113309261 / 1999999999999960000000),
    (330570106291 / 2499999999999950000000),
    (81371103087 / 499999999999990000000),
    (81371103087 / 399999999999992000000),
    (1067995728017 / 4999999999999900000000),
    (330570106291 / 1249999999999975000000),
    (1423994304023 / 4999999999999900000000),
    (1729135940599 / 4999999999999900000000),
    (1067995728017 / 2499999999999950000000),
    (292427401719 / 624999999999987500000),
    (115953821899 / 199999999999996000000),
    (6611402125821 / 9999999999999800000000),
    (4017698214921 / 4999999999999900000000),
    (732339927783 / 999999999999980000000),
    (286978443923 / 357142857142850000000),
    (3356558002339 / 4999999999999900000000),
    (1500279713167 / 2499999999999950000000),
    (4983980064079 / 9999999999999800000000),
    (1830849819457 / 4999999999999900000000),
    (7993726550441 / 9999999999999800000000),
    (5207094379 / 199999999999996000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (13 / 10),
    0,
    (-1099 / 2000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (157 / 1000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-29344947519968695139901820340892396192842362471 / 49504950495049009900990099000000000000000000000)
  upper := (-72847474999999989 / 122893750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (21574500000000943 / 983150000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((823539999999998231 / 1404500000000000000), (152220315079365431 / 245787500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((823539999999998231 / 1404500000000000000) : ℚ) : ℝ) (((152220315079365431 / 245787500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (134892858722226422445872504042856531 / 365668202765275000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (1877605467923945133 / 31250000000000000000),
    (291700871095891259871 / 10000000000000000000000),
    (100333475213765237829 / 2000000000000000000000),
    (169644217685857806177 / 10000000000000000000000),
    (1175158552920314353281 / 10000000000000000000000),
    (1058460041289499481259 / 5000000000000000000000),
    (223770531251594665107 / 10000000000000000000000),
    (18986590530434092797 / 200000000000000000000),
    (379731810608781855939 / 2000000000000000000000),
    (1984946326079436540711 / 10000000000000000000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1902049534659 / 2000000000000000000000),
    (8035396429843 / 10000000000000000000000),
    (708818593297 / 625000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-31383928571429 / 25000000000000),
    0,
    (-94321428571429 / 100000000000000),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (92071428571429 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (309440417380710055731345385495331331 / 500000000000000000000000000000000000)
  upper := (304226346428571543 / 491575000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (268967470126862596666799139517638663 / 579276360816283020486380440)]
  mass := ![
    (173009134688720517 / 19801980198020000000),
    (6788671867114270749 / 99009900990100000000),
    (604240858465512147 / 49504950495050000000),
    (6646649443116673221 / 99009900990100000000),
    (2618377053349892571 / 99009900990100000000),
    (2517670243604485431 / 24752475247525000000),
    (1243099682779894137 / 6188118811881250000),
    (29517513200864469 / 3414134516900000000),
    (2215549814372224407 / 99009900990100000000),
    (21148430046279063759 / 99009900990100000000),
    (13033978851142388403 / 99009900990100000000),
    (13668431752530532593 / 99009900990100000000),
    (865871994387 / 10000000000000000000000),
    (252654667037 / 312500000000000000000),
    (2746274729187 / 10000000000000000000000),
    (3915984336063 / 10000000000000000000000),
    (80258607537 / 156250000000000000000),
    (1403651528251 / 2000000000000000000000),
    (9713675431013 / 10000000000000000000000),
    (1902049534659 / 2000000000000000000000),
    (8035396429843 / 10000000000000000000000),
    (708818593297 / 625000000000000000000),
    (2746274729187 / 2000000000000000000000),
    (981538930987 / 1000000000000000000000),
    (4912288184949 / 5000000000000000000000),
    (5207094379 / 200000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999759 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (2999999999997 / 50000000000000),
    (4500000000003 / 50000000000000),
    (-3000000000001 / 20000000000000),
    (7500000000001 / 50000000000000),
    0,
    (-27475000000001 / 50000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (15700000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-58208315073655566200662682105728557477 / 99009900990100000000000000000000000000)
  upper := (-23119911999995291657 / 39326000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (1218195714290431783 / 39326000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((115438304761904359 / 196630000000000000), (3481874775510446841 / 5618000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((115438304761904359 / 196630000000000000) : ℚ) : ℝ) (((3481874775510446841 / 5618000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (740 / 19663),
    (942 / 19663),
    (1208 / 19663),
    (1560 / 19663),
    (290 / 2809),
    (2664 / 19663),
    (3518 / 19663),
    (4668 / 19663),
    (6068 / 19663),
    (7740 / 19663)]
def ask : Fin 10 → ℚ := ![
    (752 / 19663),
    (136 / 2809),
    (174 / 2809),
    (1574 / 19663),
    (292 / 2809),
    (2678 / 19663),
    (506 / 2809),
    (4700 / 19663),
    (6200 / 19663),
    (7894 / 19663)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (5692857378756851637412345126610623733954042856531 / 36566820276527500000000000000000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (795300997132889949141 / 10000000000000000000000),
    (119780199953497988487 / 2000000000000000000000),
    (169644217685857806177 / 10000000000000000000000),
    (1175158552920314353281 / 10000000000000000000000),
    (1058460041289499481259 / 5000000000000000000000),
    (223770531251594665107 / 10000000000000000000000),
    (18986590530434092797 / 200000000000000000000),
    (379731810608781855939 / 2000000000000000000000),
    (874739349437906418147 / 10000000000000000000000),
    (277551744160382530641 / 2500000000000000000000),
    (865871994387 / 10000000000000100000000),
    (252654667037 / 312500000000003125000),
    (2746274729187 / 10000000000000100000000),
    (3915984336063 / 10000000000000100000000),
    (80258607537 / 156250000000001562500),
    (1403651528251 / 2000000000000020000000),
    (9713675431013 / 10000000000000100000000),
    (1902049534659 / 2000000000000020000000),
    (8035396429843 / 10000000000000100000000),
    (708818593297 / 625000000000006250000),
    (10730814219601 / 10000000000000100000000),
    (1500279713167 / 2500000000000025000000),
    (6814829883537 / 10000000000000100000000),
    (4912288184949 / 5000000000000050000000),
    (5207094379 / 200000000000002000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-31383928571429 / 25000000000000),
    0,
    (-94321428571429 / 100000000000000),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (92071428571429 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (30944041738017306443877879975110145269350495331331 / 50000000000000500000000000000000000000000000000000)
  upper := (304226346428571543 / 491575000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (49 / 10),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (11385714757813201700401075112491841731726728576447 / 73133640553055000000000000000000000000000)]
  mass := ![
    (17473922603560772217 / 2000000000000000000000),
    (383513480425965157389 / 5000000000000000000000),
    (355998572445714239943 / 5000000000000000000000),
    (264456082388339149671 / 10000000000000000000000),
    (254284694604053028531 / 2500000000000000000000),
    (125553067960769307837 / 625000000000000000000),
    (86456796165332029701 / 10000000000000000000000),
    (223770531251594665107 / 10000000000000000000000),
    (2135991434674185439659 / 10000000000000000000000),
    (145419059726709388191 / 1250000000000000000000),
    (1533590993157189915069 / 10000000000000000000000),
    (865871994387 / 10000000000000100000000),
    (252654667037 / 312500000000003125000),
    (2746274729187 / 10000000000000100000000),
    (3915984336063 / 10000000000000100000000),
    (80258607537 / 156250000000001562500),
    (1403651528251 / 2000000000000020000000),
    (9713675431013 / 10000000000000100000000),
    (1902049534659 / 2000000000000020000000),
    (8035396429843 / 10000000000000100000000),
    (708818593297 / 625000000000006250000),
    (10730814219601 / 10000000000000100000000),
    (1500279713167 / 2500000000000025000000),
    (6814829883537 / 10000000000000100000000),
    (4912288184949 / 5000000000000050000000),
    (5207094379 / 200000000000002000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-299999999999979 / 500000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (8999999999999 / 100000000000000),
    (-3 / 20),
    (3 / 20),
    0,
    (-1099 / 2000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (157 / 1000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-58790398224284086627303509703999593041373577984047 / 100000000000001000000000000000000000000000000000000)
  upper := (-5779977999999593997 / 9831500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (304548928571836863 / 9831500000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((3296630748299317391 / 5618000000000000000), (24374563428573127887 / 39326000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3296630748299317391 / 5618000000000000000) : ℚ) : ℝ) (((24374563428573127887 / 39326000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row04.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row04
