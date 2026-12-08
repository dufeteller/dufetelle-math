import Examples.ArchivedRFQRanking.Row02
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 2. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row02

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget10.chosen strikes bid ask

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
    (93 / 20),
    (47 / 10),
    (24 / 5),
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
    (32710000430583867654877787 / 94709677419349500)]
  mass := ![
    (139783413431865851703 / 10000000000000000000000),
    (403261960636480353309 / 5000000000000000000000),
    (37286566177234334499 / 1250000000000000000000),
    (128574366128356325859 / 5000000000000000000000),
    (102859492902705060687 / 5000000000000000000000),
    (452581768771882267023 / 10000000000000000000000),
    (15428923935410759103 / 1250000000000000000000),
    (72001645031883542481 / 5000000000000000000000),
    (555441261674487327711 / 10000000000000000000000),
    (20571898580581012137 / 10000000000000000000000),
    (152232049495979489817 / 2000000000000000000000),
    (4937255659327442913 / 400000000000000000000),
    (10028800558011993417 / 125000000000000000000),
    (483439616642703785229 / 5000000000000000000000),
    (802304044641059473359 / 10000000000000000000000),
    (966879233285307570459 / 10000000000000000000000),
    (1872042770828872104507 / 10000000000000000000000),
    (140300348319296502777 / 2000000000000000000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1188235294117733 / 1000000000000000), 0, Sum.elim ![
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
    (4705882352941 / 10000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (477269080432729236700273 / 425000000000000000000000)
  upper := (5458835294118052823 / 4861000000000000000)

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
    (47 / 10),
    (24 / 5),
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
    (327100004305606882550868506774193517319 / 947096774193466587096774195150)]
  mass := ![
    (13846470198435296631 / 999999999999970000000),
    (910702125623078652699 / 9999999999999700000000),
    (39086607303033923061 / 1999999999999940000000),
    (128574366128356325859 / 4999999999999850000000),
    (102859492902705060687 / 4999999999999850000000),
    (5464410560455893849 / 156249999999995312500),
    (329150377288596194199 / 9999999999999700000000),
    (1645751886442480971 / 399999999999988000000),
    (555441261674487327711 / 9999999999999700000000),
    (20571898580581012137 / 9999999999999700000000),
    (152232049495979489817 / 1999999999999940000000),
    (4937255659327442913 / 399999999999988000000),
    (822875943221540485497 / 9999999999999700000000),
    (267434681546953157787 / 4999999999999850000000),
    (1131454421929755667557 / 9999999999999700000000),
    (1049166827607431619009 / 9999999999999700000000),
    (1872042770828872104507 / 9999999999999700000000),
    (140300348319296502777 / 1999999999999940000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    (-3 / 100000000000000),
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
    (-9411764705881 / 20000000000000),
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-47659020777955791329973042110676815473 / 42499999999998725000000000000000000000)
  upper := (-1362767647058815331 / 1215250000000000000)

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
    upper.upper + lower.upper = (7764705882791499 / 4861000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((10902141176469127421 / 9722000000000000000), (10917670588236504529 / 9722000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10902141176469127421 / 9722000000000000000) : ℚ) : ℝ) (((10917670588236504529 / 9722000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (31108911330173768668312375963728267521 / 93771957840941036729479399500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (9207478344120265143 / 99009900990100000000),
    (3055232462456585961 / 99009900990100000000),
    (4073643283274457849 / 99009900990100000000),
    (3666278954948101173 / 99009900990100000000),
    (2698788675169538721 / 49504950495050000000),
    (12017247685662175407 / 99009900990100000000),
    (3258914626619764299 / 49504950495050000000),
    (840188927175338367 / 24752475247525000000),
    (3666278954948101173 / 49504950495050000000),
    (7943604402386727459 / 99009900990100000000),
    (701074009051636077 / 1980198019802000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (2280052115477 / 3333333333333400000000),
    (2965782075019 / 3333333333333400000000),
    (1614894054721 / 2000000000000040000000),
    (2022903380649 / 3333333333333400000000),
    (4525817732977 / 5000000000000100000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (236332926646217413394338268670093653 / 210396039603966707920792079250000000)
  upper := (8736395294117667 / 7777600000000000)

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
    (30712871730178727084104376063054999201 / 93771957840941036729479399500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (9207478344120265143 / 99009900990100000000),
    (1884060018514845171 / 49504950495050000000),
    (1018410820818861987 / 49504950495050000000),
    (9980426044024451433 / 99009900990100000000),
    (1018410820818861987 / 99009900990100000000),
    (10795154700679144983 / 99009900990100000000),
    (10184108208187629771 / 99009900990100000000),
    (1782218936432265903 / 49504950495050000000),
    (11202519029007481857 / 99009900990100000000),
    (6184211915385603 / 17070672584500000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (2280052115477 / 3333333333333400000000),
    (2965782075019 / 3333333333333400000000),
    (1614894054721 / 2000000000000040000000),
    (2022903380649 / 3333333333333400000000),
    (4525817732977 / 5000000000000100000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    (735294117647 / 3125000000000),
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
  lower := (-6933445774001118400952401914193433 / 6188118811881373762376237625000000)
  upper := (-5446482352941165749 / 4861000000000000000)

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
    upper.upper + lower.upper = (6882352941188063 / 2430500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((18518039999999991661 / 16527400000000000000), (546024705882354377 / 486100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((18518039999999991661 / 16527400000000000000) : ℚ) : ℝ) (((546024705882354377 / 486100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (15212121442664006037862392523192146877 / 47833170413812400456174649750)]
  mass := ![
    (1411953671028947997 / 101010101010100000000),
    (1144481692592556697 / 20202020202020000000),
    (917769886168765693 / 12626262626262500000),
    (6095377357196730869 / 101010101010100000000),
    (49871269286135787 / 4040404040404000000),
    (11221035589382572277 / 101010101010100000000),
    (207796955359404163 / 12626262626262500000),
    (1870172598230597063 / 12626262626262500000),
    (12883411232257805581 / 101010101010100000000),
    (38463216436946619663 / 101010101010100000000),
    (695620295497 / 5000000000000050000000),
    (9820444247517 / 10000000000000100000000),
    (1337173421107 / 5000000000000050000000),
    (3342933552767 / 10000000000000100000000),
    (27931672921 / 86206896551725000000),
    (282863608311 / 1250000000000012500000),
    (1067167249537 / 2500000000000025000000),
    (6840156346431 / 10000000000000100000000),
    (8897346225057 / 10000000000000100000000),
    (1614894054721 / 2000000000000020000000),
    (6068710141947 / 10000000000000100000000),
    (4525817732977 / 5000000000000050000000),
    (11314544332441 / 10000000000000100000000),
    (21778341108627 / 10000000000000100000000),
    (38967157959 / 400000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (1 / 50000000000000),
    0,
    0,
    (3 / 100000000000000),
    (-1 / 20000000000000),
    0,
    0,
    0] ![
    0,
    0,
    0,
    (47058823529409 / 100000000000000),
    0,
    0,
    0,
    (-47058823529409 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (96417996047016234220417159864049651 / 85858585858585858585858585850000000)
  upper := (272941764705883091 / 243050000000000000)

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
    (29870000458977301454949419 / 94709677419349500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (5439358307090574801 / 99009900990100000000),
    (1884060018514845171 / 24752475247525000000),
    (5041133563053020301 / 99009900990100000000),
    (3004311921415296327 / 99009900990100000000),
    (4990213022011730667 / 49504950495050000000),
    (203682164164168437 / 49504950495050000000),
    (1253918323133093871 / 6188118811881250000),
    (1884060018514845171 / 49504950495050000000),
    (4175484365357037117 / 99009900990100000000),
    (1910538699855998949 / 4950495049505000000),
    (695620295497 / 5000000000000050000000),
    (9820444247517 / 10000000000000100000000),
    (1337173421107 / 5000000000000050000000),
    (3342933552767 / 10000000000000100000000),
    (27931672921 / 86206896551725000000),
    (282863608311 / 1250000000000012500000),
    (1067167249537 / 2500000000000025000000),
    (6840156346431 / 10000000000000100000000),
    (8897346225057 / 10000000000000100000000),
    (1614894054721 / 2000000000000020000000),
    (6068710141947 / 10000000000000100000000),
    (4525817732977 / 5000000000000050000000),
    (11314544332441 / 10000000000000100000000),
    (21778341108627 / 10000000000000100000000),
    (38967157959 / 400000000000004000000)]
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
  lower := (-476590207779576813299731 / 425000000000004250000000)
  upper := (-579176249999999277 / 516481250000000000)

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
    upper.upper + lower.upper = (6600000000018331 / 4131850000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((4633409999999989813 / 4131850000000000000), (2729417647059315487 / 2430500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4633409999999989813 / 4131850000000000000) : ℚ) : ℝ) (((2729417647059315487 / 2430500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget10.chosen strikes bid ask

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
    (93 / 20),
    (47 / 10),
    (24 / 5),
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
    (32710000430583867654877787 / 94709677419349500)]
  mass := ![
    (139783413431865851703 / 10000000000000000000000),
    (403261960636480353309 / 5000000000000000000000),
    (37286566177234334499 / 1250000000000000000000),
    (128574366128356325859 / 5000000000000000000000),
    (102859492902705060687 / 5000000000000000000000),
    (452581768771882267023 / 10000000000000000000000),
    (15428923935410759103 / 1250000000000000000000),
    (72001645031883542481 / 5000000000000000000000),
    (555441261674487327711 / 10000000000000000000000),
    (20571898580581012137 / 10000000000000000000000),
    (152232049495979489817 / 2000000000000000000000),
    (4937255659327442913 / 400000000000000000000),
    (10028800558011993417 / 125000000000000000000),
    (483439616642703785229 / 5000000000000000000000),
    (802304044641059473359 / 10000000000000000000000),
    (966879233285307570459 / 10000000000000000000000),
    (1872042770828872104507 / 10000000000000000000000),
    (140300348319296502777 / 2000000000000000000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1188235294117733 / 1000000000000000), 0, Sum.elim ![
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
    (4705882352941 / 10000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (477269080432729236700273 / 425000000000000000000000)
  upper := (5458835294118052823 / 4861000000000000000)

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
    (47 / 10),
    (24 / 5),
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
    (327100004305606882550868506774193517319 / 947096774193466587096774195150)]
  mass := ![
    (13846470198435296631 / 999999999999970000000),
    (910702125623078652699 / 9999999999999700000000),
    (39086607303033923061 / 1999999999999940000000),
    (128574366128356325859 / 4999999999999850000000),
    (102859492902705060687 / 4999999999999850000000),
    (5464410560455893849 / 156249999999995312500),
    (329150377288596194199 / 9999999999999700000000),
    (1645751886442480971 / 399999999999988000000),
    (555441261674487327711 / 9999999999999700000000),
    (20571898580581012137 / 9999999999999700000000),
    (152232049495979489817 / 1999999999999940000000),
    (4937255659327442913 / 399999999999988000000),
    (822875943221540485497 / 9999999999999700000000),
    (267434681546953157787 / 4999999999999850000000),
    (1131454421929755667557 / 9999999999999700000000),
    (1049166827607431619009 / 9999999999999700000000),
    (1872042770828872104507 / 9999999999999700000000),
    (140300348319296502777 / 1999999999999940000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    (-3 / 100000000000000),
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
    (-9411764705881 / 20000000000000),
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-47659020777955791329973042110676815473 / 42499999999998725000000000000000000000)
  upper := (-1362767647058815331 / 1215250000000000000)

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
    upper.upper + lower.upper = (7764705882791499 / 4861000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((10902141176470199033 / 9722000000000000000), (10917670588235329013 / 9722000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10902141176470199033 / 9722000000000000000) : ℚ) : ℝ) (((10917670588235329013 / 9722000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (31108911330173768668312375963728267521 / 93771957840941036729479399500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (9207478344120265143 / 99009900990100000000),
    (3055232462456585961 / 99009900990100000000),
    (4073643283274457849 / 99009900990100000000),
    (3666278954948101173 / 99009900990100000000),
    (2698788675169538721 / 49504950495050000000),
    (12017247685662175407 / 99009900990100000000),
    (3258914626619764299 / 49504950495050000000),
    (840188927175338367 / 24752475247525000000),
    (3666278954948101173 / 49504950495050000000),
    (7943604402386727459 / 99009900990100000000),
    (701074009051636077 / 1980198019802000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (2280052115477 / 3333333333333400000000),
    (2965782075019 / 3333333333333400000000),
    (1614894054721 / 2000000000000040000000),
    (2022903380649 / 3333333333333400000000),
    (4525817732977 / 5000000000000100000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (236332926646217413394338268670093653 / 210396039603966707920792079250000000)
  upper := (8736395294117667 / 7777600000000000)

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
    (30712871730178727084104376063054999201 / 93771957840941036729479399500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (9207478344120265143 / 99009900990100000000),
    (1884060018514845171 / 49504950495050000000),
    (1018410820818861987 / 49504950495050000000),
    (9980426044024451433 / 99009900990100000000),
    (1018410820818861987 / 99009900990100000000),
    (10795154700679144983 / 99009900990100000000),
    (10184108208187629771 / 99009900990100000000),
    (1782218936432265903 / 49504950495050000000),
    (11202519029007481857 / 99009900990100000000),
    (6184211915385603 / 17070672584500000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (2280052115477 / 3333333333333400000000),
    (2965782075019 / 3333333333333400000000),
    (1614894054721 / 2000000000000040000000),
    (2022903380649 / 3333333333333400000000),
    (4525817732977 / 5000000000000100000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    (735294117647 / 3125000000000),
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
  lower := (-6933445774001118400952401914193433 / 6188118811881373762376237625000000)
  upper := (-5446482352941165749 / 4861000000000000000)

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
    upper.upper + lower.upper = (6882352941188063 / 2430500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((18518039999999981223 / 16527400000000000000), (273012352941177161 / 243050000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((18518039999999981223 / 16527400000000000000) : ℚ) : ℝ) (((273012352941177161 / 243050000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (15212121442664006037862392523192146877 / 47833170413812400456174649750)]
  mass := ![
    (1411953671028947997 / 101010101010100000000),
    (1144481692592556697 / 20202020202020000000),
    (917769886168765693 / 12626262626262500000),
    (6095377357196730869 / 101010101010100000000),
    (49871269286135787 / 4040404040404000000),
    (11221035589382572277 / 101010101010100000000),
    (207796955359404163 / 12626262626262500000),
    (1870172598230597063 / 12626262626262500000),
    (12883411232257805581 / 101010101010100000000),
    (38463216436946619663 / 101010101010100000000),
    (695620295497 / 5000000000000050000000),
    (9820444247517 / 10000000000000100000000),
    (1337173421107 / 5000000000000050000000),
    (3342933552767 / 10000000000000100000000),
    (27931672921 / 86206896551725000000),
    (282863608311 / 1250000000000012500000),
    (1067167249537 / 2500000000000025000000),
    (6840156346431 / 10000000000000100000000),
    (8897346225057 / 10000000000000100000000),
    (1614894054721 / 2000000000000020000000),
    (6068710141947 / 10000000000000100000000),
    (4525817732977 / 5000000000000050000000),
    (11314544332441 / 10000000000000100000000),
    (21778341108627 / 10000000000000100000000),
    (38967157959 / 400000000000004000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (1 / 50000000000000),
    0,
    0,
    (3 / 100000000000000),
    (-1 / 20000000000000),
    0,
    0,
    0] ![
    0,
    0,
    0,
    (47058823529409 / 100000000000000),
    0,
    0,
    0,
    (-47058823529409 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (96417996047016234220417159864049651 / 85858585858585858585858585850000000)
  upper := (272941764705883091 / 243050000000000000)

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
    (29870000458977301454949419 / 94709677419349500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (5439358307090574801 / 99009900990100000000),
    (1884060018514845171 / 24752475247525000000),
    (5041133563053020301 / 99009900990100000000),
    (3004311921415296327 / 99009900990100000000),
    (4990213022011730667 / 49504950495050000000),
    (203682164164168437 / 49504950495050000000),
    (1253918323133093871 / 6188118811881250000),
    (1884060018514845171 / 49504950495050000000),
    (4175484365357037117 / 99009900990100000000),
    (1910538699855998949 / 4950495049505000000),
    (695620295497 / 5000000000000050000000),
    (9820444247517 / 10000000000000100000000),
    (1337173421107 / 5000000000000050000000),
    (3342933552767 / 10000000000000100000000),
    (27931672921 / 86206896551725000000),
    (282863608311 / 1250000000000012500000),
    (1067167249537 / 2500000000000025000000),
    (6840156346431 / 10000000000000100000000),
    (8897346225057 / 10000000000000100000000),
    (1614894054721 / 2000000000000020000000),
    (6068710141947 / 10000000000000100000000),
    (4525817732977 / 5000000000000050000000),
    (11314544332441 / 10000000000000100000000),
    (21778341108627 / 10000000000000100000000),
    (38967157959 / 400000000000004000000)]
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
  lower := (-476590207779576813299731 / 425000000000004250000000)
  upper := (-579176249999999277 / 516481250000000000)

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
    upper.upper + lower.upper = (6600000000018331 / 4131850000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((1090214117647056853 / 972200000000000000), (68235441176490367 / 60762500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1090214117647056853 / 972200000000000000) : ℚ) : ℝ) (((68235441176490367 / 60762500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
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
    (2575247574018169542068209561801341527 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (203682164164168437 / 99009900990100000000),
    (133446935141768259 / 3414134516900000000),
    (2138662723719313143 / 49504950495050000000),
    (152761623122878803 / 12376237623762500000),
    (25460270520644817 / 49504950495050000000),
    (6874273040525585739 / 99009900990100000000),
    (2240503805801892411 / 99009900990100000000),
    (1018410820818861987 / 49504950495050000000),
    (1507248014811678117 / 19801980198020000000),
    (712887574573104381 / 49504950495050000000),
    (5804941678666424217 / 49504950495050000000),
    (10184108208189609969 / 99009900990100000000),
    (5838888706025963841 / 99009900990100000000),
    (14301882627031667349 / 49504950495050000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (34353824437313635776690658262468913 / 32475247524752800000000000000000000)
  upper := (5142191463414641491 / 4861000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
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
    (2575247574023280930135906871108279127 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (1629457313310377199 / 99009900990100000000),
    (48883719399281613 / 3960396039604000000),
    (1018410820818861987 / 99009900990100000000),
    (4481007611602794723 / 99009900990100000000),
    (2800629757252117989 / 99009900990100000000),
    (167083025290555869 / 3094059405940625000),
    (2240503805801892411 / 99009900990100000000),
    (1018410820818861987 / 49504950495050000000),
    (1507248014811678117 / 19801980198020000000),
    (712887574573104381 / 49504950495050000000),
    (5804941678666424217 / 49504950495050000000),
    (10184108208189609969 / 99009900990100000000),
    (5838888706025963841 / 99009900990100000000),
    (14301882627031667349 / 49504950495050000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-34122645180987811729403458262468913 / 32475247524752800000000000000000000)
  upper := (-2043035121951215559 / 1944400000000000000)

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
    upper.upper + lower.upper = (69207317073205187 / 9722000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((1019284227642234151 / 972200000000000000), (4024563643292683 / 3797656250000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1019284227642234151 / 972200000000000000) : ℚ) : ℝ) (((4024563643292683 / 3797656250000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (217 / 50),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (19 / 4),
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
    (161930695200880814727580780055514602563 / 468859789204705183647396997500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (9207478344120265143 / 99009900990100000000),
    (3055232462456585961 / 49504950495050000000),
    (16294573133093871 / 792079207920800000),
    (1374854608105909227 / 99009900990100000000),
    (87794036277505173 / 3414134516900000000),
    (6874273040525585739 / 99009900990100000000),
    (1629457313310377199 / 49504950495050000000),
    (10489631454433387377 / 49504950495050000000),
    (63650676301116993 / 6188118811881250000),
    (224050380582268449 / 99009900990100000000),
    (45191980173822768 / 386757425742578125),
    (8106550133717666169 / 24752475247525000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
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
  lower := (858845610932859180240363289387254629 / 811881188118836237623762376400000000)
  upper := (5142191463414637651 / 4861000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (21 / 5),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (19 / 4),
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
    (25301671125177184014897836028768880917235829209 / 73259342063235184944905780859375000000)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (1916179129017416439 / 19801980198020000000),
    (6042570870191122377 / 99009900990100000000),
    (8911094682176181 / 2475247524752500000),
    (6823352499486276303 / 99009900990100000000),
    (167083025290555869 / 3094059405940625000),
    (1629457313310377199 / 49504950495050000000),
    (10489631454433387377 / 49504950495050000000),
    (63650676301116993 / 6188118811881250000),
    (224050380582268449 / 99009900990100000000),
    (45191980173822768 / 386757425742578125),
    (8106550133717666169 / 24752475247525000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-4265330647623567812392275632386055917 / 4059405940594181188118811882000000000)
  upper := (-2043035121951215559 / 1944400000000000000)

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
    upper.upper + lower.upper = (69207317073197507 / 9722000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((1019284227642234151 / 972200000000000000), (4024563643292683 / 3797656250000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1019284227642234151 / 972200000000000000) : ℚ) : ℝ) (((4024563643292683 / 3797656250000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (217 / 50),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (75429294088272474179726137837037512081 / 239165852069062002280873248750)]
  mass := ![
    (139863335337730269 / 10101010101010000000),
    (10445793102084492177 / 101010101010100000000),
    (3116954330385001839 / 101010101010100000000),
    (16623756428711929 / 1010101010101000000),
    (727289343756399419 / 25252525252525000000),
    (285720813618549411 / 12626262626262500000),
    (1298730970993498241 / 101010101010100000000),
    (7013147243364486461 / 101010101010100000000),
    (4052040629500805421 / 50505050505050000000),
    (7896284303640186477 / 101010101010100000000),
    (524687312281409653 / 5050505050505000000),
    (1350680209833601807 / 25252525252525000000),
    (1949135441267231251 / 5050505050505000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (8860555657 / 37453183520600000000),
    (130288692313 / 666666666666680000000),
    (3394363299733 / 10000000000000200000000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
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
  lower := (4380980136576639757791539796790136707 / 4141414141414182828282828282000000000)
  upper := (5142191463414637651 / 4861000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (2333593785860237374580291819096317434025975000109 / 7399193548386679687500000000000000000000)]
  mass := ![
    (13846470198435296631 / 1000000000000000000000),
    (1034133517106364725523 / 10000000000000000000000),
    (15428923935410759103 / 1250000000000000000000),
    (1645751886442480971 / 80000000000000000000),
    (216004935095650627443 / 5000000000000000000000),
    (164575188644348097099 / 10000000000000000000000),
    (172289650612003476651 / 5000000000000000000000),
    (16875385554346142769 / 312500000000000000000),
    (401152022320579736679 / 5000000000000000000000),
    (781732146060378461223 / 10000000000000000000000),
    (51944043915859555647 / 500000000000000000000),
    (133717340773526578893 / 2500000000000000000000),
    (192964408685455893849 / 500000000000000000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (8860555657 / 37453183520600000000),
    (130288692313 / 666666666666680000000),
    (3394363299733 / 10000000000000200000000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (-107699598852494462262900394564330405159 / 102500000000002050000000000000000000000)
  upper := (-2043035121951215559 / 1944400000000000000)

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
    upper.upper + lower.upper = (69207317073197507 / 9722000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1019284227642234151 / 972200000000000000), (4024563643292683 / 3797656250000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1019284227642234151 / 972200000000000000) : ℚ) : ℝ) (((4024563643292683 / 3797656250000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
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
    (2575247574018169542068209561801341527 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (203682164164168437 / 99009900990100000000),
    (133446935141768259 / 3414134516900000000),
    (2138662723719313143 / 49504950495050000000),
    (152761623122878803 / 12376237623762500000),
    (25460270520644817 / 49504950495050000000),
    (6874273040525585739 / 99009900990100000000),
    (2240503805801892411 / 99009900990100000000),
    (1018410820818861987 / 49504950495050000000),
    (1507248014811678117 / 19801980198020000000),
    (712887574573104381 / 49504950495050000000),
    (5804941678666424217 / 49504950495050000000),
    (10184108208189609969 / 99009900990100000000),
    (5838888706025963841 / 99009900990100000000),
    (14301882627031667349 / 49504950495050000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (34353824437313635776690658262468913 / 32475247524752800000000000000000000)
  upper := (5142191463414641491 / 4861000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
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
    (2575247574023280930135906871108279127 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (1629457313310377199 / 99009900990100000000),
    (48883719399281613 / 3960396039604000000),
    (1018410820818861987 / 99009900990100000000),
    (4481007611602794723 / 99009900990100000000),
    (2800629757252117989 / 99009900990100000000),
    (167083025290555869 / 3094059405940625000),
    (2240503805801892411 / 99009900990100000000),
    (1018410820818861987 / 49504950495050000000),
    (1507248014811678117 / 19801980198020000000),
    (712887574573104381 / 49504950495050000000),
    (5804941678666424217 / 49504950495050000000),
    (10184108208189609969 / 99009900990100000000),
    (5838888706025963841 / 99009900990100000000),
    (14301882627031667349 / 49504950495050000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-34122645180987811729403458262468913 / 32475247524752800000000000000000000)
  upper := (-2043035121951215559 / 1944400000000000000)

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
    upper.upper + lower.upper = (69207317073205187 / 9722000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((1019284227642234151 / 972200000000000000), (4024563643292683 / 3797656250000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1019284227642234151 / 972200000000000000) : ℚ) : ℝ) (((4024563643292683 / 3797656250000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (217 / 50),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (19 / 4),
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
    (161930695200880814727580780055514602563 / 468859789204705183647396997500)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (9207478344120265143 / 99009900990100000000),
    (3055232462456585961 / 49504950495050000000),
    (16294573133093871 / 792079207920800000),
    (1374854608105909227 / 99009900990100000000),
    (87794036277505173 / 3414134516900000000),
    (6874273040525585739 / 99009900990100000000),
    (1629457313310377199 / 49504950495050000000),
    (10489631454433387377 / 49504950495050000000),
    (63650676301116993 / 6188118811881250000),
    (224050380582268449 / 99009900990100000000),
    (45191980173822768 / 386757425742578125),
    (8106550133717666169 / 24752475247525000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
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
  lower := (858845610932859180240363289387254629 / 811881188118836237623762376400000000)
  upper := (5142191463414637651 / 4861000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (21 / 5),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (19 / 4),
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
    (25301671125177184014897836028768880917235829209 / 73259342063235184944905780859375000000)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (1916179129017416439 / 19801980198020000000),
    (6042570870191122377 / 99009900990100000000),
    (8911094682176181 / 2475247524752500000),
    (6823352499486276303 / 99009900990100000000),
    (167083025290555869 / 3094059405940625000),
    (1629457313310377199 / 49504950495050000000),
    (10489631454433387377 / 49504950495050000000),
    (63650676301116993 / 6188118811881250000),
    (224050380582268449 / 99009900990100000000),
    (45191980173822768 / 386757425742578125),
    (8106550133717666169 / 24752475247525000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-4265330647623567812392275632386055917 / 4059405940594181188118811882000000000)
  upper := (-2043035121951215559 / 1944400000000000000)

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
    upper.upper + lower.upper = (69207317073197507 / 9722000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((1019284227642234151 / 972200000000000000), (4024563643292683 / 3797656250000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1019284227642234151 / 972200000000000000) : ℚ) : ℝ) (((4024563643292683 / 3797656250000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (217 / 50),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (75429294088272474179726137837037512081 / 239165852069062002280873248750)]
  mass := ![
    (139863335337730269 / 10101010101010000000),
    (10445793102084492177 / 101010101010100000000),
    (3116954330385001839 / 101010101010100000000),
    (16623756428711929 / 1010101010101000000),
    (727289343756399419 / 25252525252525000000),
    (285720813618549411 / 12626262626262500000),
    (1298730970993498241 / 101010101010100000000),
    (7013147243364486461 / 101010101010100000000),
    (4052040629500805421 / 50505050505050000000),
    (7896284303640186477 / 101010101010100000000),
    (524687312281409653 / 5050505050505000000),
    (1350680209833601807 / 25252525252525000000),
    (1949135441267231251 / 5050505050505000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (8860555657 / 37453183520600000000),
    (130288692313 / 666666666666680000000),
    (3394363299733 / 10000000000000200000000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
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
  lower := (4380980136576639757791539796790136707 / 4141414141414182828282828282000000000)
  upper := (5142191463414637651 / 4861000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (2333593785860237374580291819096317434025975000109 / 7399193548386679687500000000000000000000)]
  mass := ![
    (13846470198435296631 / 1000000000000000000000),
    (1034133517106364725523 / 10000000000000000000000),
    (15428923935410759103 / 1250000000000000000000),
    (1645751886442480971 / 80000000000000000000),
    (216004935095650627443 / 5000000000000000000000),
    (164575188644348097099 / 10000000000000000000000),
    (172289650612003476651 / 5000000000000000000000),
    (16875385554346142769 / 312500000000000000000),
    (401152022320579736679 / 5000000000000000000000),
    (781732146060378461223 / 10000000000000000000000),
    (51944043915859555647 / 500000000000000000000),
    (133717340773526578893 / 2500000000000000000000),
    (192964408685455893849 / 500000000000000000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (8860555657 / 37453183520600000000),
    (130288692313 / 666666666666680000000),
    (3394363299733 / 10000000000000200000000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (-107699598852494462262900394564330405159 / 102500000000002050000000000000000000000)
  upper := (-2043035121951215559 / 1944400000000000000)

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
    upper.upper + lower.upper = (69207317073197507 / 9722000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((1019284227642234151 / 972200000000000000), (4024563643292683 / 3797656250000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1019284227642234151 / 972200000000000000) : ℚ) : ℝ) (((4024563643292683 / 3797656250000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (1101346815848956925709383189825132709 / 3188878027587493363744976650)]
  mass := ![
    (1411953671028947997 / 101010101010100000000),
    (4073353137742225791 / 50505050505050000000),
    (376631981588225601 / 12626262626262500000),
    (727289343756399419 / 20202020202020000000),
    (766251272885972043 / 50505050505050000000),
    (1590945439467313123 / 25252525252525000000),
    (16623756428711929 / 4040404040404000000),
    (5610517794691791189 / 101010101010100000000),
    (207796955359404163 / 101010101010100000000),
    (1537697469656358483 / 20202020202020000000),
    (49871269286135787 / 4040404040404000000),
    (1720818536566561937 / 12626262626262500000),
    (800018278132140371 / 20202020202020000000),
    (10701543200987597223 / 101010101010100000000),
    (727289343756399419 / 10101010101010000000),
    (18909522937665374793 / 101010101010100000000),
    (1417175235548449523 / 20202020202020000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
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
  lower := (1058985241228868327380228223398353 / 25252525252525000000000000000000000)
  upper := (407700000000019251 / 9722000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (163550002153180521038367983941398062273 / 473548387096738029032258065050)]
  mass := ![
    (139783413431865851703 / 9999999999999800000000),
    (403261960636480353309 / 4999999999999900000000),
    (5326652311033476357 / 178571428571425000000),
    (72001645031883542481 / 1999999999999960000000),
    (102859492902705060687 / 9999999999999800000000),
    (13028869101011307687 / 999999999999980000000),
    (109716792429532064733 / 1999999999999960000000),
    (235107412348925853 / 57142857142856000000),
    (555441261674487327711 / 9999999999999800000000),
    (20571898580581012137 / 9999999999999800000000),
    (152232049495979489817 / 1999999999999960000000),
    (705322237046777559 / 57142857142856000000),
    (960021933758480566413 / 9999999999999800000000),
    (644586155523438380307 / 9999999999999800000000),
    (15428923935410759103 / 999999999999980000000),
    (1059452776897772125077 / 9999999999999800000000),
    (72001645031883542481 / 999999999999980000000),
    (1872042770828872104507 / 9999999999999800000000),
    (140300348319296502777 / 1999999999999960000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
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
  lower := (-22526229315982386443137594116436947 / 1249999999999975000000000000000000000)
  upper := (-175199999999995869 / 9722000000000000000)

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
    upper.upper + lower.upper = (116250000000011691 / 4861000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((641142857142811807 / 48610000000000000000), (230400000000002941 / 4861000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((641142857142811807 / 48610000000000000000) : ℚ) : ℝ) (((230400000000002941 / 4861000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget1.chosen strikes bid ask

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
    (1493500022958338077082339733414288223 / 4735483870967475000000000000)]
  mass := ![
    (46594471143955283901 / 3333333333333400000000),
    (183125063005382684967 / 3333333333333400000000),
    (63430020623333120757 / 833333333333350000000),
    (34286497634235020229 / 1666666666666700000000),
    (94287868494154638963 / 3333333333333400000000),
    (12750291307730418981 / 208333333333337500000),
    (69919964818367011491 / 1666666666666700000000),
    (115961833070081657703 / 1666666666666700000000),
    (646545383959779429081 / 3333333333333400000000),
    (44572446924508859631 / 833333333333350000000),
    (64321469561818631283 / 166666666666670000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (789960909720236066653 / 16666666666667000000000)
  upper := (230400000000002941 / 4861000000000000000)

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
    (184839111751582255710179899715313020182050282881 / 586074736505881479559246246875000000000)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (5439358307090574801 / 99009900990100000000),
    (1884060018514845171 / 24752475247525000000),
    (1018410820818861987 / 49504950495050000000),
    (2000449826608372821 / 24752475247525000000),
    (4771982131835623749 / 99009900990100000000),
    (2560575778058598399 / 99009900990100000000),
    (3549889146854573523 / 99009900990100000000),
    (2022272915625785493 / 9900990099010000000),
    (1323934067064619593 / 24752475247525000000),
    (1910538699855998949 / 4950495049505000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (-37525680227698065831180130038487 / 2845112097416723568908615000000000)
  upper := (-641142857142811807 / 48610000000000000000)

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
    upper.upper + lower.upper = (1662857142857217603 / 48610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((641142857142811807 / 48610000000000000000), (28800000000000267 / 607625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((641142857142811807 / 48610000000000000000) : ℚ) : ℝ) (((28800000000000267 / 607625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget2.chosen strikes bid ask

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
    (137668351981293410437095067323043683621399438841 / 398609753448436670468122081250000000000)]
  mass := ![
    (139863335337730269 / 10101010101010000000),
    (2068378924880857009 / 20202020202020000000),
    (2493563464307799451 / 50505050505050000000),
    (7272893437565004291 / 101010101010100000000),
    (7896284303640186477 / 101010101010100000000),
    (4294470410753275261 / 101010101010100000000),
    (10216683638482657543 / 50505050505050000000),
    (11054798025097473189 / 101010101010100000000),
    (16665315819790274479 / 50505050505050000000),
    (695620295497 / 5000000000000100000000),
    (9203287283929 / 10000000000000200000000),
    (154289240897 / 1250000000000025000000),
    (342864979771 / 1666666666666700000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (3989701564243595282178119083663211 / 84175084175085016835016835000000000)
  upper := (230400000000002941 / 4861000000000000000)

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
    (68834175990395528667828602377368452432174506973 / 199304876724218335234061040625000000000)]
  mass := ![
    (139863335337730269 / 10101010101010000000),
    (2068378924880857009 / 20202020202020000000),
    (2493563464307799451 / 50505050505050000000),
    (2040862954418642979 / 25252525252525000000),
    (4868385811266646451 / 101010101010100000000),
    (2612304581655741801 / 101010101010100000000),
    (3621604079114261877 / 101010101010100000000),
    (2063126913921255907 / 10101010101010000000),
    (11054798025097473189 / 101010101010100000000),
    (16665315819790274479 / 50505050505050000000),
    (695620295497 / 5000000000000100000000),
    (9203287283929 / 10000000000000200000000),
    (154289240897 / 1250000000000025000000),
    (342864979771 / 1666666666666700000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (-1110229468554824594136205309401239 / 84175084175085016835016835000000000)
  upper := (-641142857142811807 / 48610000000000000000)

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
    upper.upper + lower.upper = (1662857142857217603 / 48610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((641142857142811807 / 48610000000000000000), (230400000000002941 / 4861000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((641142857142811807 / 48610000000000000000) : ℚ) : ℝ) (((230400000000002941 / 4861000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (1101346815848956925709383189825132709 / 3188878027587493363744976650)]
  mass := ![
    (1411953671028947997 / 101010101010100000000),
    (4073353137742225791 / 50505050505050000000),
    (376631981588225601 / 12626262626262500000),
    (727289343756399419 / 20202020202020000000),
    (766251272885972043 / 50505050505050000000),
    (1590945439467313123 / 25252525252525000000),
    (16623756428711929 / 4040404040404000000),
    (5610517794691791189 / 101010101010100000000),
    (207796955359404163 / 101010101010100000000),
    (1537697469656358483 / 20202020202020000000),
    (49871269286135787 / 4040404040404000000),
    (1720818536566561937 / 12626262626262500000),
    (800018278132140371 / 20202020202020000000),
    (10701543200987597223 / 101010101010100000000),
    (727289343756399419 / 10101010101010000000),
    (18909522937665374793 / 101010101010100000000),
    (1417175235548449523 / 20202020202020000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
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
  lower := (1058985241228868327380228223398353 / 25252525252525000000000000000000000)
  upper := (407700000000019251 / 9722000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (163550002153180521038367983941398062273 / 473548387096738029032258065050)]
  mass := ![
    (139783413431865851703 / 9999999999999800000000),
    (403261960636480353309 / 4999999999999900000000),
    (5326652311033476357 / 178571428571425000000),
    (72001645031883542481 / 1999999999999960000000),
    (102859492902705060687 / 9999999999999800000000),
    (13028869101011307687 / 999999999999980000000),
    (109716792429532064733 / 1999999999999960000000),
    (235107412348925853 / 57142857142856000000),
    (555441261674487327711 / 9999999999999800000000),
    (20571898580581012137 / 9999999999999800000000),
    (152232049495979489817 / 1999999999999960000000),
    (705322237046777559 / 57142857142856000000),
    (960021933758480566413 / 9999999999999800000000),
    (644586155523438380307 / 9999999999999800000000),
    (15428923935410759103 / 999999999999980000000),
    (1059452776897772125077 / 9999999999999800000000),
    (72001645031883542481 / 999999999999980000000),
    (1872042770828872104507 / 9999999999999800000000),
    (140300348319296502777 / 1999999999999960000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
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
  lower := (-22526229315982386443137594116436947 / 1249999999999975000000000000000000000)
  upper := (-175199999999995869 / 9722000000000000000)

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
    upper.upper + lower.upper = (116250000000011691 / 4861000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((641142857142811807 / 48610000000000000000), (230400000000002941 / 4861000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((641142857142811807 / 48610000000000000000) : ℚ) : ℝ) (((230400000000002941 / 4861000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget1.chosen strikes bid ask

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
    (1493500022958338077082339733414288223 / 4735483870967475000000000000)]
  mass := ![
    (46594471143955283901 / 3333333333333400000000),
    (183125063005382684967 / 3333333333333400000000),
    (63430020623333120757 / 833333333333350000000),
    (34286497634235020229 / 1666666666666700000000),
    (94287868494154638963 / 3333333333333400000000),
    (12750291307730418981 / 208333333333337500000),
    (69919964818367011491 / 1666666666666700000000),
    (115961833070081657703 / 1666666666666700000000),
    (646545383959779429081 / 3333333333333400000000),
    (44572446924508859631 / 833333333333350000000),
    (64321469561818631283 / 166666666666670000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (789960909720236066653 / 16666666666667000000000)
  upper := (230400000000002941 / 4861000000000000000)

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
    (184839111751582255710179899715313020182050282881 / 586074736505881479559246246875000000000)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (5439358307090574801 / 99009900990100000000),
    (1884060018514845171 / 24752475247525000000),
    (1018410820818861987 / 49504950495050000000),
    (2000449826608372821 / 24752475247525000000),
    (4771982131835623749 / 99009900990100000000),
    (2560575778058598399 / 99009900990100000000),
    (3549889146854573523 / 99009900990100000000),
    (2022272915625785493 / 9900990099010000000),
    (1323934067064619593 / 24752475247525000000),
    (1910538699855998949 / 4950495049505000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (3908660769389 / 10000000000000200000000),
    (2982925324007 / 10000000000000200000000),
    (1337173421107 / 2500000000000050000000),
    (2965782075019 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (-37525680227698065831180130038487 / 2845112097416723568908615000000000)
  upper := (-641142857142811807 / 48610000000000000000)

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
    upper.upper + lower.upper = (1662857142857217603 / 48610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((641142857142811807 / 48610000000000000000), (28800000000000267 / 607625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((641142857142811807 / 48610000000000000000) : ℚ) : ℝ) (((28800000000000267 / 607625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget2.chosen strikes bid ask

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
    (137668351981293410437095067323043683621399438841 / 398609753448436670468122081250000000000)]
  mass := ![
    (139863335337730269 / 10101010101010000000),
    (2068378924880857009 / 20202020202020000000),
    (2493563464307799451 / 50505050505050000000),
    (7272893437565004291 / 101010101010100000000),
    (7896284303640186477 / 101010101010100000000),
    (4294470410753275261 / 101010101010100000000),
    (10216683638482657543 / 50505050505050000000),
    (11054798025097473189 / 101010101010100000000),
    (16665315819790274479 / 50505050505050000000),
    (695620295497 / 5000000000000100000000),
    (9203287283929 / 10000000000000200000000),
    (154289240897 / 1250000000000025000000),
    (342864979771 / 1666666666666700000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (3989701564243595282178119083663211 / 84175084175085016835016835000000000)
  upper := (230400000000002941 / 4861000000000000000)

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
    (68834175990395528667828602377368452432174506973 / 199304876724218335234061040625000000000)]
  mass := ![
    (139863335337730269 / 10101010101010000000),
    (2068378924880857009 / 20202020202020000000),
    (2493563464307799451 / 50505050505050000000),
    (2040862954418642979 / 25252525252525000000),
    (4868385811266646451 / 101010101010100000000),
    (2612304581655741801 / 101010101010100000000),
    (3621604079114261877 / 101010101010100000000),
    (2063126913921255907 / 10101010101010000000),
    (11054798025097473189 / 101010101010100000000),
    (16665315819790274479 / 50505050505050000000),
    (695620295497 / 5000000000000100000000),
    (9203287283929 / 10000000000000200000000),
    (154289240897 / 1250000000000025000000),
    (342864979771 / 1666666666666700000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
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
  lower := (-1110229468554824594136205309401239 / 84175084175085016835016835000000000)
  upper := (-641142857142811807 / 48610000000000000000)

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
    upper.upper + lower.upper = (1662857142857217603 / 48610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((641142857142811807 / 48610000000000000000), (230400000000002941 / 4861000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((641142857142811807 / 48610000000000000000) : ℚ) : ℝ) (((230400000000002941 / 4861000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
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
    (2575247574026731161784573261603324727 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (203682164164168437 / 99009900990100000000),
    (1527616231227797931 / 49504950495050000000),
    (712887574573104381 / 24752475247525000000),
    (5855862219707713851 / 99009900990100000000),
    (78136692286949901 / 1707067258450000000),
    (203682164164168437 / 99009900990100000000),
    (2355075023143308939 / 24752475247525000000),
    (152761623122878803 / 19801980198020000000),
    (712887574573104381 / 24752475247525000000),
    (9844637934580352343 / 99009900990100000000),
    (9708849825140213649 / 99009900990100000000),
    (8079392511828846351 / 99009900990100000000),
    (14301882627031667349 / 49504950495050000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133 / 100),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (9 / 500),
    0,
    0] ![
    0,
    0,
    0,
    (-37 / 25),
    0,
    (-194999999999999 / 100000000000000),
    (70000000000001 / 100000000000000),
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (602928440266018874211103655000213869 / 990099009901000000000000000000000000)
  upper := (296014350000001043 / 486100000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (2741914239040501009831692713682538127 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (203682164164168437 / 99009900990100000000),
    (4073643283274457849 / 99009900990100000000),
    (814728656655683649 / 99009900990100000000),
    (1018410820818861987 / 99009900990100000000),
    (3309835167661053933 / 49504950495050000000),
    (1273013526023329959 / 49504950495050000000),
    (1425775149147198861 / 99009900990100000000),
    (2355075023143308939 / 24752475247525000000),
    (152761623122878803 / 19801980198020000000),
    (712887574573104381 / 24752475247525000000),
    (15912669075292119537 / 99009900990100000000),
    (13196906886443801103 / 99009900990100000000),
    (27127069563874846203 / 99009900990100000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (-585747900639360185902535891892696169 / 990099009901000000000000000000000000)
  upper := (-287579374999999953 / 486100000000000000)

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
    upper.upper + lower.upper = (843497500000109 / 48610000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((1144400299999842361 / 1944400000000000000), (5952936857142867713 / 9722000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1144400299999842361 / 1944400000000000000) : ℚ) : ℝ) (((5952936857142867713 / 9722000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (67471123000551188766673390934506522747374917493 / 195358245501960493186415415625000000000)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (111814187132353167 / 1547029702970312500),
    (410274073529932491 / 9900990099010000000),
    (1716749669380027887 / 49504950495050000000),
    (1862236929497432499 / 99009900990100000000),
    (9456671907602586909 / 99009900990100000000),
    (117117244394174079 / 4950495049505000000),
    (2355075023143308939 / 24752475247525000000),
    (2189583264760602777 / 99009900990100000000),
    (5092054104092329737 / 99009900990100000000),
    (20164534252213071303 / 99009900990100000000),
    (10387790372350808109 / 49504950495050000000),
    (2326050314750387709 / 19801980198020000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (12842857142857 / 20000000000000),
    (79 / 40),
    (-7 / 20),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (25186459501460620920220732004395986449429926817 / 41254125412542491749174917500000000000000000000)
  upper := (5935473285714290181 / 9722000000000000000)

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
    (22 / 5),
    (223 / 50),
    (9 / 2),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (109033334769411693575042510695635119709086666679 / 315698924731165000000000000000000000000)]
  mass := ![
    (139783413431865851703 / 10000000000000000000000),
    (816809870563201212687 / 10000000000000000000000),
    (226290884385991133511 / 10000000000000000000000),
    (534869363094006315573 / 10000000000000000000000),
    (164575188644348097099 / 5000000000000000000000),
    (720016450318735424811 / 10000000000000000000000),
    (11828841683811581979 / 500000000000000000000),
    (237862577337474202839 / 2500000000000000000000),
    (221147909740820880477 / 10000000000000000000000),
    (1787183689184262929439 / 10000000000000000000000),
    (558269897729400966879 / 10000000000000000000000),
    (1739225450618445319893 / 5000000000000000000000),
    (695620295497 / 5000000000000100000000),
    (3273481415839 / 3333333333333400000000),
    (1337173421107 / 5000000000000100000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999759 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (2999999999997 / 50000000000000),
    (4500000000003 / 50000000000000),
    (-20000000000001 / 25000000000000),
    (210000000000001 / 100000000000000),
    (7850000000001 / 100000000000000),
    (-47100000000001 / 100000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-130000000000001 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-39340523219177211328984202907561893176315980251 / 66666666666668000000000000000000000000000000000)
  upper := (-5737028499998842889 / 9722000000000000000)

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
    upper.upper + lower.upper = (49611196428861823 / 2430500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((5722001499999985457 / 9722000000000000000), (23811747428571499 / 38888000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5722001499999985457 / 9722000000000000000) : ℚ) : ℝ) (((23811747428571499 / 38888000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (231 / 50),
    (93 / 20),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (67471123000551188766673390934506522747374917493 / 195358245501960493186415415625000000000)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (9207478344120265143 / 99009900990100000000),
    (410274073529932491 / 19801980198020000000),
    (1716749669380027887 / 49504950495050000000),
    (1862236929497432499 / 99009900990100000000),
    (9456671907602586909 / 99009900990100000000),
    (117117244394174079 / 4950495049505000000),
    (2355075023143308939 / 24752475247525000000),
    (2189583264760602777 / 99009900990100000000),
    (5092054104092329737 / 99009900990100000000),
    (20164534252213071303 / 99009900990100000000),
    (10387790372350808109 / 49504950495050000000),
    (2326050314750387709 / 19801980198020000000),
    (695620295497 / 5000000000000100000000),
    (9203287283929 / 10000000000000200000000),
    (154289240897 / 1250000000000025000000),
    (342864979771 / 1666666666666700000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (12842857142857 / 20000000000000),
    (79 / 40),
    (-7 / 20),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (25186459501460620920220732004395986449429926817 / 41254125412542491749174917500000000000000000000)
  upper := (5935473285714290181 / 9722000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (4619999999999 / 1000000000000),
    (237 / 50),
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
    (1101346815851906393694412720428733688680875421 / 3188878027587493363744976650000000000)]
  mass := ![
    (139863335337730269 / 10101010101010000000),
    (496315035684324341 / 5050505050505000000),
    (155847716519300597 / 25252525252525000000),
    (5402720839333397127 / 101010101010100000000),
    (1662375642872203001 / 50505050505050000000),
    (7272893437562984089 / 101010101010100000000),
    (119483249331430121 / 5050505050505000000),
    (2402652296338123261 / 25252525252525000000),
    (2233817270109301823 / 101010101010100000000),
    (18052360496810736661 / 101010101010100000000),
    (5126445341867869301 / 101010101010100000000),
    (17824256111724103767 / 50505050505050000000),
    (695620295497 / 5000000000000100000000),
    (9203287283929 / 10000000000000200000000),
    (154289240897 / 1250000000000025000000),
    (342864979771 / 1666666666666700000000),
    (3342933552767 / 10000000000000200000000),
    (54644106151 / 125000000000002500000),
    (5400123431393 / 10000000000000200000000),
    (318864431187 / 666666666666680000000),
    (342864979771 / 833333333333350000000),
    (2280052115477 / 3333333333333400000000),
    (11108825344579 / 10000000000000200000000),
    (4028663512309 / 3333333333333400000000),
    (11314544332441 / 10000000000000200000000),
    (7259447036209 / 3333333333333400000000),
    (12989052653 / 133333333333336000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(-1199999999999921 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999997 / 100000000000000),
    (1800000000001 / 20000000000000),
    (-20000000000001 / 25000000000000),
    (210000000000001 / 100000000000000),
    (7850000000001 / 100000000000000),
    (-47100000000001 / 100000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-130000000000001 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-397379022415928144063805865566566123412484649 / 673400673400680134680134680000000000000000000)
  upper := (-5737028499999616541 / 9722000000000000000)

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
    upper.upper + lower.upper = (4961119642866841 / 243050000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((5722001499999981837 / 9722000000000000000), (23811747428571499 / 38888000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5722001499999981837 / 9722000000000000000) : ℚ) : ℝ) (((23811747428571499 / 38888000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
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
    (2575247574026731161784573261603324727 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (203682164164168437 / 99009900990100000000),
    (1527616231227797931 / 49504950495050000000),
    (712887574573104381 / 24752475247525000000),
    (5855862219707713851 / 99009900990100000000),
    (78136692286949901 / 1707067258450000000),
    (203682164164168437 / 99009900990100000000),
    (2355075023143308939 / 24752475247525000000),
    (152761623122878803 / 19801980198020000000),
    (712887574573104381 / 24752475247525000000),
    (9844637934580352343 / 99009900990100000000),
    (9708849825140213649 / 99009900990100000000),
    (8079392511828846351 / 99009900990100000000),
    (14301882627031667349 / 49504950495050000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133 / 100),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (9 / 500),
    0,
    0] ![
    0,
    0,
    0,
    (-37 / 25),
    0,
    (-194999999999999 / 100000000000000),
    (70000000000001 / 100000000000000),
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (602928440266018874211103655000213869 / 990099009901000000000000000000000000)
  upper := (296014350000001043 / 486100000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (2741914239040501009831692713682538127 / 9377195784094103672947939950)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (3992692679569112409 / 49504950495050000000),
    (54103074855998949 / 1547029702970312500),
    (203682164164168437 / 99009900990100000000),
    (203682164164168437 / 99009900990100000000),
    (4073643283274457849 / 99009900990100000000),
    (814728656655683649 / 99009900990100000000),
    (1018410820818861987 / 99009900990100000000),
    (3309835167661053933 / 49504950495050000000),
    (1273013526023329959 / 49504950495050000000),
    (1425775149147198861 / 99009900990100000000),
    (2355075023143308939 / 24752475247525000000),
    (152761623122878803 / 19801980198020000000),
    (712887574573104381 / 24752475247525000000),
    (15912669075292119537 / 99009900990100000000),
    (13196906886443801103 / 99009900990100000000),
    (27127069563874846203 / 99009900990100000000),
    (695620295497 / 5000000000000000000000),
    (9203287283929 / 10000000000000000000000),
    (154289240897 / 1250000000000000000000),
    (49372557087 / 400000000000000000000),
    (1645751902901 / 10000000000000000000000),
    (1542892408969 / 10000000000000000000000),
    (390866076939 / 2000000000000000000000),
    (282863608311 / 1250000000000000000000),
    (282863608311 / 1250000000000000000000),
    (555441267229 / 2000000000000000000000),
    (2982925324007 / 10000000000000000000000),
    (1645751902901 / 5000000000000000000000),
    (4114379757251 / 10000000000000000000000),
    (2211479119523 / 5000000000000000000000),
    (4834396214771 / 10000000000000000000000),
    (282863608311 / 500000000000000000000),
    (6068710141947 / 10000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (1357745319893 / 2000000000000000000000),
    (5657272166221 / 10000000000000000000000),
    (181032709319 / 400000000000000000000),
    (19515432242139 / 10000000000000000000000),
    (38967157959 / 400000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (-585747900639360185902535891892696169 / 990099009901000000000000000000000000)
  upper := (-287579374999999953 / 486100000000000000)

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
    upper.upper + lower.upper = (843497500000109 / 48610000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((2856498003968247503 / 4861000000000000000), (148641970634921031 / 243050000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2856498003968247503 / 4861000000000000000) : ℚ) : ℝ) (((148641970634921031 / 243050000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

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
    (47 / 10),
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
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (16867780750176648707356985310895759126318316831 / 48839561375490123296603853906250000000)]
  mass := ![
    (1383994192394711403 / 99009900990100000000),
    (6899686680515013693 / 99009900990100000000),
    (4615583327211492999 / 99009900990100000000),
    (584131349369577537 / 19801980198020000000),
    (593769880352400147 / 24752475247525000000),
    (8601934254415310061 / 99009900990100000000),
    (515172661312629771 / 3094059405940625000),
    (3437136520263287919 / 24752475247525000000),
    (1323934067064619593 / 24752475247525000000),
    (300431192141232603 / 49504950495050000000),
    (2255143461350545359 / 6188118811881250000),
    (695620295497 / 5000000000000150000000),
    (9820444247517 / 10000000000000300000000),
    (1337173421107 / 5000000000000150000000),
    (3342933552767 / 10000000000000300000000),
    (54644106151 / 125000000000003750000),
    (5400123431393 / 10000000000000300000000),
    (6840156346431 / 10000000000000300000000),
    (8897346225057 / 10000000000000300000000),
    (11108825344579 / 10000000000000300000000),
    (1738325447439 / 2000000000000060000000),
    (1357745319893 / 2000000000000060000000),
    (7920181032709 / 10000000000000300000000),
    (21778341108627 / 10000000000000300000000),
    (38967157959 / 400000000000012000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (5669642857143 / 6250000000000),
    (-31383928571429 / 25000000000000),
    0,
    (-9 / 400),
    (22071428571429 / 100000000000000),
    (9 / 500),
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
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (18941719244858245847604556044367590567003503817 / 30940594059407178217821782187500000000000000000)
  upper := (297588653571429129 / 486100000000000000)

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
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (1362916684617482549807748620285208856643314285999 / 3946236559139562500000000000000000000000)]
  mass := ![
    (139783413431865851703 / 10000000000000000000000),
    (816809870563201212687 / 10000000000000000000000),
    (226290884385991133511 / 10000000000000000000000),
    (534869363094006315573 / 10000000000000000000000),
    (164575188644348097099 / 5000000000000000000000),
    (720016450318735424811 / 10000000000000000000000),
    (57895200290947991301 / 400000000000000000000),
    (1739427496050824865549 / 10000000000000000000000),
    (286298377834716193023 / 5000000000000000000000),
    (3473675281923546833397 / 10000000000000000000000),
    (695620295497 / 5000000000000150000000),
    (9820444247517 / 10000000000000300000000),
    (1337173421107 / 5000000000000150000000),
    (3342933552767 / 10000000000000300000000),
    (54644106151 / 125000000000003750000),
    (5400123431393 / 10000000000000300000000),
    (6840156346431 / 10000000000000300000000),
    (8897346225057 / 10000000000000300000000),
    (11108825344579 / 10000000000000300000000),
    (1738325447439 / 2000000000000060000000),
    (1357745319893 / 2000000000000060000000),
    (7920181032709 / 10000000000000300000000),
    (21778341108627 / 10000000000000300000000),
    (38967157959 / 400000000000012000000)]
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
  lower := (-1471500224358655551056579444354906737244703195993 / 2500000000000075000000000000000000000000000000000)
  upper := (-357648129464213223 / 607625000000000000)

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
    upper.upper + lower.upper = (57350750000292753 / 2430500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((572014235714284243 / 972200000000000000), (185992908482156211 / 303812500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((572014235714284243 / 972200000000000000) : ℚ) : ℝ) (((185992908482156211 / 303812500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (288 / 4861),
    (697 / 9722),
    (424 / 4861),
    (518 / 4861),
    (635 / 4861),
    (1561 / 9722),
    (1933 / 9722),
    (2389 / 9722),
    (1483 / 4861),
    (3653 / 9722)]
def ask : Fin 10 → ℚ := ![
    (291 / 4861),
    (703 / 9722),
    (853 / 9722),
    (1041 / 9722),
    (638 / 4861),
    (1571 / 9722),
    (970 / 4861),
    (2417 / 9722),
    (3001 / 9722),
    (3717 / 9722)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (231 / 50),
    (93 / 20),
    (19 / 4),
    (49 / 10),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (10837500207362732047507950891132417755304600000379 / 39462365591395625000000000000000000000000)]
  mass := ![
    (139783413431865851703 / 10000000000000000000000),
    (490692529603774654893 / 5000000000000000000000),
    (16530989930790099039 / 312500000000000000000),
    (161636345989936523937 / 10000000000000000000000),
    (955123862667861277809 / 10000000000000000000000),
    (11828841683811581979 / 500000000000000000000),
    (237862577337474202839 / 2500000000000000000000),
    (221147909740820880477 / 10000000000000000000000),
    (1234313914832160728247 / 10000000000000000000000),
    (221147909740820880477 / 2500000000000000000000),
    (816018643694713481451 / 10000000000000000000000),
    (1444490145330198402249 / 5000000000000000000000),
    (695620295497 / 5000000000000150000000),
    (9820444247517 / 10000000000000300000000),
    (1337173421107 / 5000000000000150000000),
    (3342933552767 / 10000000000000300000000),
    (54644106151 / 125000000000003750000),
    (5400123431393 / 10000000000000300000000),
    (956593293561 / 2000000000000060000000),
    (1028594939313 / 2500000000000075000000),
    (6840156346431 / 10000000000000300000000),
    (11108825344579 / 10000000000000300000000),
    (1738325447439 / 2000000000000060000000),
    (1357745319893 / 2000000000000060000000),
    (7920181032709 / 10000000000000300000000),
    (21778341108627 / 10000000000000300000000),
    (38967157959 / 400000000000012000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (12842857142857 / 20000000000000),
    (79 / 40),
    (-7 / 20),
    (9 / 500),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    0,
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (15259106369022864284964146079239171408654303476653 / 25000000000000750000000000000000000000000000000000)
  upper := (5933961285714290181 / 9722000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (9 / 2),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (1751515185038255816332395604227822459602626263 / 6377756055174986727489953300000000000)]
  mass := ![
    (1411953671028947997 / 101010101010100000000),
    (1954889818492515761 / 20202020202020000000),
    (6164643008982862223 / 101010101010100000000),
    (1662375642872203001 / 50505050505050000000),
    (7272893437562984089 / 101010101010100000000),
    (119483249331430121 / 5050505050505000000),
    (2402652296338123261 / 25252525252525000000),
    (2233817270109301823 / 101010101010100000000),
    (18052360496810736661 / 101010101010100000000),
    (2383171331773336949 / 20202020202020000000),
    (2885910090644939209 / 10101010101010000000),
    (695620295497 / 5000000000000150000000),
    (9820444247517 / 10000000000000300000000),
    (1337173421107 / 5000000000000150000000),
    (3342933552767 / 10000000000000300000000),
    (54644106151 / 125000000000003750000),
    (5400123431393 / 10000000000000300000000),
    (956593293561 / 2000000000000060000000),
    (1028594939313 / 2500000000000075000000),
    (6840156346431 / 10000000000000300000000),
    (11108825344579 / 10000000000000300000000),
    (1738325447439 / 2000000000000060000000),
    (1357745319893 / 2000000000000060000000),
    (7920181032709 / 10000000000000300000000),
    (21778341108627 / 10000000000000300000000),
    (38967157959 / 400000000000012000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999913 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (8999999999999 / 100000000000000),
    (-79999999999999 / 100000000000000),
    (21 / 10),
    (157 / 2000),
    (-471 / 1000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-130000000000001 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2384274134490651330203398730589166247752361841 / 4040404040404121212121212120000000000000000000)
  upper := (-5737028499999590663 / 9722000000000000000)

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
    upper.upper + lower.upper = (98466392857349759 / 4861000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((2859886892856943093 / 4861000000000000000), (18598202678571477 / 30381250000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2859886892856943093 / 4861000000000000000) : ℚ) : ℝ) (((18598202678571477 / 30381250000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row02.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row02
