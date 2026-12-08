import Examples.ArchivedRFQRanking.Row01
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 1. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row01

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (390333336621361674466605550567366660993 / 898924731183936000000000000000)]
  mass := ![
    (84765875801041233513 / 10000000000000000000000),
    (16190282277997175601 / 250000000000000000000),
    (244125722307042752517 / 10000000000000000000000),
    (122062861153471376259 / 5000000000000000000000),
    (71203335672866636151 / 2500000000000000000000),
    (20343810192261896043 / 10000000000000000000000),
    (447563824229461712949 / 10000000000000000000000),
    (45773572932564266097 / 2500000000000000000000),
    (111890956057390428237 / 5000000000000000000000),
    (651001926151880673381 / 10000000000000000000000),
    (244125722307042752517 / 10000000000000000000000),
    (854440028074499633811 / 10000000000000000000000),
    (264469532499204648561 / 10000000000000000000000),
    (630658115959718777337 / 5000000000000000000000),
    (12714881370151185027 / 625000000000000000000),
    (7787864839221350829 / 78125000000000000000),
    (539110970094590245143 / 5000000000000000000000),
    (904282363045276279119 / 10000000000000000000000),
    (1161631561977584264061 / 10000000000000000000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(59411764705887 / 50000000000000), 0, Sum.elim ![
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
    (23529411764707 / 50000000000000),
    (-1 / 50000000000000),
    0,
    (-3 / 100000000000000),
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (370404762357347699726948778652471773 / 332031249999993359375000000000000000)
  upper := (274179705882374867 / 245775000000000000)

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
    (1314253658656931530198867817000242249 / 3026682596578878824083125120)]
  mass := ![
    (845682863469433907 / 101010101010100000000),
    (1843509606582075467 / 25252525252525000000),
    (328788851591909431 / 20202020202020000000),
    (1232958193469407841 / 50505050505050000000),
    (719225612857238749 / 25252525252525000000),
    (205493032245069657 / 101010101010100000000),
    (328788851591909431 / 10101010101010000000),
    (2157676838571716247 / 50505050505050000000),
    (128433145153042273 / 12626262626262500000),
    (6575777031837178519 / 101010101010100000000),
    (2465916386939825783 / 101010101010100000000),
    (8630707354287875089 / 101010101010100000000),
    (2671409419183885339 / 101010101010100000000),
    (6370283999593118963 / 50505050505050000000),
    (4726339741632561707 / 101010101010100000000),
    (4726339741634581909 / 101010101010100000000),
    (6781270064083258277 / 50505050505050000000),
    (4567082641643314541 / 50505050505050000000),
    (5866826070593354869 / 50505050505050000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(-2376470588234537 / 2000000000000000), 0, Sum.elim ![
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
    (-1 / 20000000000000),
    0,
    (1 / 50000000000000),
    (-23529411764707 / 50000000000000),
    0,
    (-3 / 100000000000000),
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-478516730731058623592240825588608391 / 429292929292916414141414141500000000)
  upper := (-7305498039213258249 / 6554000000000000000)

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
    upper.upper + lower.upper = (17882352950214613 / 19662000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((21916494117641807407 / 19662000000000000000), (7311458823529435571 / 6554000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((21916494117641807407 / 19662000000000000000) : ℚ) : ℝ) (((7311458823529435571 / 6554000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (1630751996204561230976557818326635249 / 6053365193157757648166250240)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (3733123419116240183 / 50505050505050000000),
    (3082395483674024653 / 101010101010100000000),
    (4418100193266472373 / 101010101010100000000),
    (4520846709388502151 / 101010101010100000000),
    (6986763096327317833 / 101010101010100000000),
    (2234736725663743631 / 12626262626262500000),
    (10274651612246412143 / 101010101010100000000),
    (423829379005140511 / 6313131313131250000),
    (1397352619265867607 / 20202020202020000000),
    (5445565354490810557 / 50505050505050000000),
    (1043390871223666941 / 5050505050505000000),
    (842442404847 / 10000000000000000000000),
    (195091925333 / 250000000000000000000),
    (2695554877429 / 10000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (4984233546943 / 10000000000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (712033363849 / 625000000000000000000),
    (7934086054319 / 10000000000000000000000),
    (2014037229173 / 2000000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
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
  lower := (11976275315411149168292628592403539 / 10732323232323125000000000000000000)
  upper := (365682745098040061 / 327700000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (242166671436386492799855422043010668953 / 898924731183918021505376321280)]
  mass := ![
    (84765875801041233513 / 9999999999999800000000),
    (369579218492507778117 / 4999999999999900000000),
    (71203335672866636151 / 1999999999999960000000),
    (71203335672866636151 / 2499999999999950000000),
    (1098565750381442386329 / 9999999999999800000000),
    (19326619682633801241 / 999999999999980000000),
    (104262027235279717221 / 624999999999987500000),
    (1118909560573604282373 / 9999999999999800000000),
    (884955743362742477877 / 9999999999999800000000),
    (20343810192261896043 / 1249999999999975000000),
    (1342691472688385138847 / 9999999999999800000000),
    (103295696251143027159 / 499999999999990000000),
    (842442404847 / 10000000000000000000000),
    (195091925333 / 250000000000000000000),
    (2695554877429 / 10000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (4984233546943 / 10000000000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (712033363849 / 625000000000000000000),
    (7934086054319 / 10000000000000000000000),
    (2014037229173 / 2000000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-591681288789531714678061480647950361 / 531249999999989375000000000000000000)
  upper := (-2737326470588230211 / 2457750000000000000)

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
    upper.upper + lower.upper = (10588235294140493 / 4915500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((193893958333333243 / 174090625000000000), (9142068627451003 / 8192500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((193893958333333243 / 174090625000000000) : ℚ) : ℝ) (((9142068627451003 / 8192500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget2.chosen strikes bid ask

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
    (2381226112489656832935643447807156999 / 10332468174528206649363490560)]
  mass := ![
    (28255291933680411171 / 3333333333333400000000),
    (1624679286186540309 / 41666666666667500000),
    (232823605533530588049 / 3333333333333400000000),
    (232823605533530588049 / 3333333333333400000000),
    (15257857644188088699 / 833333333333350000000),
    (14622113575678862781 / 104166666666668750000),
    (6781270064087298681 / 333333333333340000000),
    (417048108941085535551 / 1666666666666700000000),
    (372969853524601427457 / 3333333333333400000000),
    (145797306377793588309 / 3333333333333400000000),
    (759841310680486817211 / 3333333333333400000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (3458447767267 / 10000000000000100000000),
    (3051571559353 / 10000000000000100000000),
    (5391109754857 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (712033363849 / 625000000000006250000),
    (7934086054319 / 10000000000000100000000),
    (2014037229173 / 2000000000000020000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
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
  lower := (7901968263623799653222884445255703049 / 7083333333333545833333333334750000000)
  upper := (1096718823529417343 / 983100000000000000)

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
    (7215836704509360657142084174842865 / 31310509619781505076721984)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (3870118773946286621 / 101010101010100000000),
    (7192256128573397591 / 101010101010100000000),
    (1566884370867519771 / 25252525252525000000),
    (1900810548265631701 / 50505050505050000000),
    (11713102837960889641 / 101010101010100000000),
    (2568662903061855561 / 101010101010100000000),
    (28409411707862445737 / 101010101010100000000),
    (777020528176259287 / 12626262626262500000),
    (443094350778147357 / 6313131313131250000),
    (23025494263045055067 / 101010101010100000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (3458447767267 / 10000000000000100000000),
    (3051571559353 / 10000000000000100000000),
    (5391109754857 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (712033363849 / 625000000000006250000),
    (7934086054319 / 10000000000000100000000),
    (2014037229173 / 2000000000000020000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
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
  lower := (-478516730731072575053759043035551271 / 429292929292929292929292929250000000)
  upper := (-18629019999999980983 / 16712700000000000000)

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
    upper.upper + lower.upper = (633333333338077 / 696362500000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((82429292035398089 / 73950000000000000), (1370898529412015033 / 1228875000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((82429292035398089 / 73950000000000000) : ℚ) : ℝ) (((1370898529412015033 / 1228875000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (390333336621361674466605550567366660993 / 898924731183936000000000000000)]
  mass := ![
    (84765875801041233513 / 10000000000000000000000),
    (16190282277997175601 / 250000000000000000000),
    (244125722307042752517 / 10000000000000000000000),
    (122062861153471376259 / 5000000000000000000000),
    (71203335672866636151 / 2500000000000000000000),
    (20343810192261896043 / 10000000000000000000000),
    (447563824229461712949 / 10000000000000000000000),
    (45773572932564266097 / 2500000000000000000000),
    (111890956057390428237 / 5000000000000000000000),
    (651001926151880673381 / 10000000000000000000000),
    (244125722307042752517 / 10000000000000000000000),
    (854440028074499633811 / 10000000000000000000000),
    (264469532499204648561 / 10000000000000000000000),
    (630658115959718777337 / 5000000000000000000000),
    (12714881370151185027 / 625000000000000000000),
    (7787864839221350829 / 78125000000000000000),
    (539110970094590245143 / 5000000000000000000000),
    (904282363045276279119 / 10000000000000000000000),
    (1161631561977584264061 / 10000000000000000000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(59411764705887 / 50000000000000), 0, Sum.elim ![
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
    (23529411764707 / 50000000000000),
    (-1 / 50000000000000),
    0,
    (-3 / 100000000000000),
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (370404762357347699726948778652471773 / 332031249999993359375000000000000000)
  upper := (274179705882374867 / 245775000000000000)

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
    (1314253658656931530198867817000242249 / 3026682596578878824083125120)]
  mass := ![
    (845682863469433907 / 101010101010100000000),
    (1843509606582075467 / 25252525252525000000),
    (328788851591909431 / 20202020202020000000),
    (1232958193469407841 / 50505050505050000000),
    (719225612857238749 / 25252525252525000000),
    (205493032245069657 / 101010101010100000000),
    (328788851591909431 / 10101010101010000000),
    (2157676838571716247 / 50505050505050000000),
    (128433145153042273 / 12626262626262500000),
    (6575777031837178519 / 101010101010100000000),
    (2465916386939825783 / 101010101010100000000),
    (8630707354287875089 / 101010101010100000000),
    (2671409419183885339 / 101010101010100000000),
    (6370283999593118963 / 50505050505050000000),
    (4726339741632561707 / 101010101010100000000),
    (4726339741634581909 / 101010101010100000000),
    (6781270064083258277 / 50505050505050000000),
    (4567082641643314541 / 50505050505050000000),
    (5866826070593354869 / 50505050505050000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(-2376470588234537 / 2000000000000000), 0, Sum.elim ![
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
    (-1 / 20000000000000),
    0,
    (1 / 50000000000000),
    (-23529411764707 / 50000000000000),
    0,
    (-3 / 100000000000000),
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-478516730731058623592240825588608391 / 429292929292916414141414141500000000)
  upper := (-7305498039213258249 / 6554000000000000000)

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
    upper.upper + lower.upper = (17882352950214613 / 19662000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((465725499999999661 / 417817500000000000), (7311458823529435571 / 6554000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((465725499999999661 / 417817500000000000) : ℚ) : ℝ) (((7311458823529435571 / 6554000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (1630751996204561230976557818326635249 / 6053365193157757648166250240)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (3733123419116240183 / 50505050505050000000),
    (3082395483674024653 / 101010101010100000000),
    (4418100193266472373 / 101010101010100000000),
    (4520846709388502151 / 101010101010100000000),
    (6986763096327317833 / 101010101010100000000),
    (2234736725663743631 / 12626262626262500000),
    (10274651612246412143 / 101010101010100000000),
    (423829379005140511 / 6313131313131250000),
    (1397352619265867607 / 20202020202020000000),
    (5445565354490810557 / 50505050505050000000),
    (1043390871223666941 / 5050505050505000000),
    (842442404847 / 10000000000000000000000),
    (195091925333 / 250000000000000000000),
    (2695554877429 / 10000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (4984233546943 / 10000000000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (712033363849 / 625000000000000000000),
    (7934086054319 / 10000000000000000000000),
    (2014037229173 / 2000000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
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
  lower := (11976275315411149168292628592403539 / 10732323232323125000000000000000000)
  upper := (365682745098040061 / 327700000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (242166671436386492799855422043010668953 / 898924731183918021505376321280)]
  mass := ![
    (84765875801041233513 / 9999999999999800000000),
    (369579218492507778117 / 4999999999999900000000),
    (71203335672866636151 / 1999999999999960000000),
    (71203335672866636151 / 2499999999999950000000),
    (1098565750381442386329 / 9999999999999800000000),
    (19326619682633801241 / 999999999999980000000),
    (104262027235279717221 / 624999999999987500000),
    (1118909560573604282373 / 9999999999999800000000),
    (884955743362742477877 / 9999999999999800000000),
    (20343810192261896043 / 1249999999999975000000),
    (1342691472688385138847 / 9999999999999800000000),
    (103295696251143027159 / 499999999999990000000),
    (842442404847 / 10000000000000000000000),
    (195091925333 / 250000000000000000000),
    (2695554877429 / 10000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (4984233546943 / 10000000000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (712033363849 / 625000000000000000000),
    (7934086054319 / 10000000000000000000000),
    (2014037229173 / 2000000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-591681288789531714678061480647950361 / 531249999999989375000000000000000000)
  upper := (-2737326470588230211 / 2457750000000000000)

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
    upper.upper + lower.upper = (10588235294140493 / 4915500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((3102303333333330817 / 2785450000000000000), (1097048235294120431 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3102303333333330817 / 2785450000000000000) : ℚ) : ℝ) (((1097048235294120431 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget2.chosen strikes bid ask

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
    (2381226112489656832935643447807156999 / 10332468174528206649363490560)]
  mass := ![
    (28255291933680411171 / 3333333333333400000000),
    (1624679286186540309 / 41666666666667500000),
    (232823605533530588049 / 3333333333333400000000),
    (232823605533530588049 / 3333333333333400000000),
    (15257857644188088699 / 833333333333350000000),
    (14622113575678862781 / 104166666666668750000),
    (6781270064087298681 / 333333333333340000000),
    (417048108941085535551 / 1666666666666700000000),
    (372969853524601427457 / 3333333333333400000000),
    (145797306377793588309 / 3333333333333400000000),
    (759841310680486817211 / 3333333333333400000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (3458447767267 / 10000000000000100000000),
    (3051571559353 / 10000000000000100000000),
    (5391109754857 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (712033363849 / 625000000000006250000),
    (7934086054319 / 10000000000000100000000),
    (2014037229173 / 2000000000000020000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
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
  lower := (7901968263623799653222884445255703049 / 7083333333333545833333333334750000000)
  upper := (1096718823529417343 / 983100000000000000)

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
    (7215836704509360657142084174842865 / 31310509619781505076721984)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (3870118773946286621 / 101010101010100000000),
    (7192256128573397591 / 101010101010100000000),
    (1566884370867519771 / 25252525252525000000),
    (1900810548265631701 / 50505050505050000000),
    (11713102837960889641 / 101010101010100000000),
    (2568662903061855561 / 101010101010100000000),
    (28409411707862445737 / 101010101010100000000),
    (777020528176259287 / 12626262626262500000),
    (443094350778147357 / 6313131313131250000),
    (23025494263045055067 / 101010101010100000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (3458447767267 / 10000000000000100000000),
    (3051571559353 / 10000000000000100000000),
    (5391109754857 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (712033363849 / 625000000000006250000),
    (7934086054319 / 10000000000000100000000),
    (2014037229173 / 2000000000000020000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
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
  lower := (-478516730731072575053759043035551271 / 429292929292929292929292929250000000)
  upper := (-18629019999999980983 / 16712700000000000000)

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
    upper.upper + lower.upper = (633333333338077 / 696362500000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((2191649411764701847 / 1966200000000000000), (1096718823529415131 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2191649411764701847 / 1966200000000000000) : ℚ) : ℝ) (((1096718823529415131 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 43) where
  node := ![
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
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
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
    (2108585928300641003359125071923552283 / 11350059737170795590311719200)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (163538204828254299 / 2525252525252500000),
    (2671409419183885339 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (195218380632664659 / 5050505050505000000),
    (205493032245069657 / 101010101010100000000),
    (4520846709388502151 / 101010101010100000000),
    (462359322551154203 / 25252525252525000000),
    (616479096735208971 / 101010101010100000000),
    (4109860644898362837 / 50505050505050000000),
    (462359322551154203 / 12626262626262500000),
    (3904367612654303281 / 101010101010100000000),
    (10685637676736551457 / 101010101010100000000),
    (719225612857238749 / 25252525252525000000),
    (13151554063675367139 / 101010101010100000000),
    (205493032245069657 / 12626262626262500000),
    (15925709998982292357 / 101010101010100000000),
    (423829379005140511 / 12626262626262500000),
    (3778503130403857207 / 25252525252525000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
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
  lower := (1102650192259942732862157188661774391 / 1035353535353504292929292929500000000)
  upper := (10470002439024402391 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 43) where
  node := ![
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
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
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
    (260937508630577644444570617650533979748787499959 / 1404569892474900000000000000000000000000)]
  mass := ![
    (84765875801041233513 / 10000000000000000000000),
    (16190282277997175601 / 250000000000000000000),
    (264469532499204648561 / 10000000000000000000000),
    (61031430576785688129 / 10000000000000000000000),
    (32550096307599033669 / 2000000000000000000000),
    (45773572932564266097 / 2500000000000000000000),
    (122062861153471376259 / 10000000000000000000000),
    (447563824229461712949 / 10000000000000000000000),
    (81375240768947584173 / 10000000000000000000000),
    (144949647619803509307 / 5000000000000000000000),
    (21456362312136374733 / 312500000000000000000),
    (45773572932564266097 / 1250000000000000000000),
    (386532393652776024819 / 10000000000000000000000),
    (1057878129996918594243 / 10000000000000000000000),
    (71203335672866636151 / 2500000000000000000000),
    (1302003852303861346761 / 10000000000000000000000),
    (20343810192261896043 / 1250000000000000000000),
    (788322644949673471671 / 5000000000000000000000),
    (41959108521508910589 / 1250000000000000000000),
    (374071809909981863493 / 2500000000000000000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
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
  lower := (-216631115868966402133558016216471600067 / 204999999999995900000000000000000000000)
  upper := (-166220526829267973 / 157296000000000000)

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
    upper.upper + lower.upper = (162439024390308157 / 19662000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((690918861788589193 / 655400000000000000), (1049500243902439037 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690918861788589193 / 655400000000000000) : ℚ) : ℝ) (((1049500243902439037 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (91 / 20),
    (93 / 20),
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
    (39033333662166113412960307 / 89892473118393600)]
  mass := ![
    (84765875801041233513 / 10000000000000000000000),
    (708642721696672712169 / 10000000000000000000000),
    (61031430576785688129 / 10000000000000000000000),
    (137320718797692798291 / 2500000000000000000000),
    (32550096307599033669 / 2000000000000000000000),
    (396704298748856972841 / 10000000000000000000000),
    (1237581786695082009291 / 10000000000000000000000),
    (440782554165474414267 / 10000000000000000000000),
    (2944257930073120404843 / 10000000000000000000000),
    (16783643408863564233 / 10000000000000000000000),
    (2235784740127852375143 / 10000000000000000000000),
    (580815780988742132031 / 5000000000000000000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (77878649171 / 156250000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (561489166921 / 400000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (2188460481994809250564603 / 2050000000000000000000000)
  upper := (10495002439024398271 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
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
    (53306020706821023068986007489950613 / 122761998113205188016020736)]
  mass := ![
    (839266097040012213 / 99009900990100000000),
    (7016264571254185269 / 99009900990100000000),
    (20836951374798801 / 3414134516900000000),
    (322278181263356769 / 4950495049505000000),
    (50355965822182911 / 49504950495050000000),
    (4431324992370908049 / 99009900990100000000),
    (3273137778455750601 / 24752475247525000000),
    (1510678974672418023 / 49504950495050000000),
    (14931802765486921347 / 49504950495050000000),
    (2761710000572008629 / 12376237623762500000),
    (11501302593837467961 / 99009900990100000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (77878649171 / 156250000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (561489166921 / 400000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-2749999999999999 / 2500000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (66666666666667 / 100000000000000),
    (-58333333333333 / 25000000000000),
    (83333333333333 / 50000000000000),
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
  lower := (-534925261704519876333305027501911009 / 507425742574262500000000000000000000)
  upper := (-539780360772357203 / 512031250000000000)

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
    upper.upper + lower.upper = (656097560975699867 / 49155000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((539780360772357203 / 512031250000000000), (1049500243902439037 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((539780360772357203 / 512031250000000000) : ℚ) : ℝ) (((1049500243902439037 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (780666673242308975604533948875187953021 / 1797849462367836043010752642560)]
  mass := ![
    (83722603483473956793 / 9999999999999800000000),
    (395530617391593786531 / 4999999999999900000000),
    (97650288922797101007 / 1999999999999960000000),
    (5812517197774827441 / 1428571428571400000000),
    (32550096307599033669 / 999999999999980000000),
    (14622113575678862781 / 624999999999987500000),
    (1485098144034118411149 / 9999999999999800000000),
    (193266196826438012409 / 9999999999999800000000),
    (1474926238938037463127 / 4999999999999900000000),
    (799221114707788773 / 714285714285700000000),
    (2235784740127852375143 / 9999999999999800000000),
    (580815780988742132031 / 4999999999999900000000),
    (280814134949 / 3333333333333300000000),
    (7193362701449 / 9999999999999900000000),
    (1220628623741 / 9999999999999900000000),
    (1042620282779 / 4999999999999950000000),
    (74876524373 / 277777777777775000000),
    (1118909571763 / 4999999999999950000000),
    (3865323975181 / 9999999999999900000000),
    (6916895534533 / 9999999999999900000000),
    (27452585051 / 28409090909090625000),
    (533007832367 / 399999999999996000000),
    (5119858949581 / 3333333333333300000000),
    (561489166921 / 399999999999996000000),
    (5085952598921 / 4999999999999950000000),
    (1123466876959 / 1111111111111100000000),
    (476238393 / 17361111111110937500)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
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
  lower := (109423024099737518297985512058488693921 / 102499999999996925000000000020500000000)
  upper := (10495002439024398271 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (3323565143312409542347478226064350792000182087 / 7672624882075324251001296000000000000)]
  mass := ![
    (828936668153207493 / 99009900990100000000),
    (3916144726649443431 / 49504950495050000000),
    (20836951374798801 / 3414134516900000000),
    (6945650458266267 / 1707067258450000000),
    (3222781812632577591 / 99009900990100000000),
    (845980225816435281 / 19801980198020000000),
    (144773401739394681 / 6188118811881250000),
    (3273137778455750601 / 24752475247525000000),
    (1510678974672418023 / 49504950495050000000),
    (3734734131827905833 / 12376237623762500000),
    (22022342386330039281 / 99009900990100000000),
    (5779186344217046871 / 49504950495050000000),
    (280814134949 / 3333333333333300000000),
    (7193362701449 / 9999999999999900000000),
    (1220628623741 / 9999999999999900000000),
    (1042620282779 / 4999999999999950000000),
    (74876524373 / 277777777777775000000),
    (1118909571763 / 4999999999999950000000),
    (3865323975181 / 9999999999999900000000),
    (6916895534533 / 9999999999999900000000),
    (27452585051 / 28409090909090625000),
    (533007832367 / 399999999999996000000),
    (5119858949581 / 3333333333333300000000),
    (561489166921 / 399999999999996000000),
    (5085952598921 / 4999999999999950000000),
    (1123466876959 / 1111111111111100000000),
    (476238393 / 17361111111110937500)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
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
  lower := (-2139701046818061821193993821361323849 / 2029702970297029702970297029500000000)
  upper := (-690918861788589193 / 655400000000000000)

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
    upper.upper + lower.upper = (16402439024445047 / 1228875000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((690918861788589193 / 655400000000000000), (1049500243902439037 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690918861788589193 / 655400000000000000) : ℚ) : ℝ) (((1049500243902439037 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 43) where
  node := ![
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
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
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
    (2108585928300641003359125071923552283 / 11350059737170795590311719200)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (163538204828254299 / 2525252525252500000),
    (2671409419183885339 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (195218380632664659 / 5050505050505000000),
    (205493032245069657 / 101010101010100000000),
    (4520846709388502151 / 101010101010100000000),
    (462359322551154203 / 25252525252525000000),
    (616479096735208971 / 101010101010100000000),
    (4109860644898362837 / 50505050505050000000),
    (462359322551154203 / 12626262626262500000),
    (3904367612654303281 / 101010101010100000000),
    (10685637676736551457 / 101010101010100000000),
    (719225612857238749 / 25252525252525000000),
    (13151554063675367139 / 101010101010100000000),
    (205493032245069657 / 12626262626262500000),
    (15925709998982292357 / 101010101010100000000),
    (423829379005140511 / 12626262626262500000),
    (3778503130403857207 / 25252525252525000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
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
  lower := (1102650192259942732862157188661774391 / 1035353535353504292929292929500000000)
  upper := (10470002439024402391 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 43) where
  node := ![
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
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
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
    (260937508630577644444570617650533979748787499959 / 1404569892474900000000000000000000000000)]
  mass := ![
    (84765875801041233513 / 10000000000000000000000),
    (16190282277997175601 / 250000000000000000000),
    (264469532499204648561 / 10000000000000000000000),
    (61031430576785688129 / 10000000000000000000000),
    (32550096307599033669 / 2000000000000000000000),
    (45773572932564266097 / 2500000000000000000000),
    (122062861153471376259 / 10000000000000000000000),
    (447563824229461712949 / 10000000000000000000000),
    (81375240768947584173 / 10000000000000000000000),
    (144949647619803509307 / 5000000000000000000000),
    (21456362312136374733 / 312500000000000000000),
    (45773572932564266097 / 1250000000000000000000),
    (386532393652776024819 / 10000000000000000000000),
    (1057878129996918594243 / 10000000000000000000000),
    (71203335672866636151 / 2500000000000000000000),
    (1302003852303861346761 / 10000000000000000000000),
    (20343810192261896043 / 1250000000000000000000),
    (788322644949673471671 / 5000000000000000000000),
    (41959108521508910589 / 1250000000000000000000),
    (374071809909981863493 / 2500000000000000000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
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
  lower := (-216631115868966402133558016216471600067 / 204999999999995900000000000000000000000)
  upper := (-166220526829267973 / 157296000000000000)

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
    upper.upper + lower.upper = (162439024390308157 / 19662000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((690918861788589193 / 655400000000000000), (1049500243902439037 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690918861788589193 / 655400000000000000) : ℚ) : ℝ) (((1049500243902439037 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (226595458389292721738879662115640307 / 521841826996358417945366400)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (3733123419116240183 / 50505050505050000000),
    (3082395483674024653 / 50505050505050000000),
    (2671409419183885339 / 101010101010100000000),
    (1130211677347378063 / 101010101010100000000),
    (2054930322449686469 / 50505050505050000000),
    (4109860644898362837 / 50505050505050000000),
    (2825529193367940107 / 50505050505050000000),
    (15233455346607869253 / 50505050505050000000),
    (2817502121795685571 / 12626262626262500000),
    (5866826070593354869 / 50505050505050000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (77878649171 / 156250000000001562500),
    (976502898993 / 2000000000000020000000),
    (4068762079137 / 10000000000000100000000),
    (7628928898383 / 10000000000000100000000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (561489166921 / 400000000000004000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (176424030761596129978865760888169129 / 165656565656565656565656565640000000)
  upper := (120344855620970083 / 113000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (21 / 5),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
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
    (42061781963766291750421386023097817211410344829 / 96866889136200000000000000000000000000)]
  mass := ![
    (84765875801041233513 / 10000000000000000000000),
    (149187941409820570983 / 2000000000000000000000),
    (136981655294483433357 / 2000000000000000000000),
    (3305869156241308107 / 500000000000000000000),
    (762892882209371101617 / 10000000000000000000000),
    (21456362312136374733 / 312500000000000000000),
    (279727390143426070593 / 5000000000000000000000),
    (1508112079314179056047 / 5000000000000000000000),
    (278932710057772871529 / 1250000000000000000000),
    (580815780988742132031 / 5000000000000000000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (77878649171 / 156250000000001562500),
    (976502898993 / 2000000000000020000000),
    (4068762079137 / 10000000000000100000000),
    (7628928898383 / 10000000000000100000000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (561489166921 / 400000000000004000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (-433262231737945342134067233778928399979 / 410000000000004100000000000000000000000)
  upper := (-166220526829267973 / 157296000000000000)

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
    upper.upper + lower.upper = (162439024390297817 / 19662000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((690918861788589193 / 655400000000000000), (1049500243902439037 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690918861788589193 / 655400000000000000) : ℚ) : ℝ) (((1049500243902439037 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget2.chosen strikes bid ask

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
    (17859195843644058833509622302725288467 / 77493511308960000000000000000)]
  mass := ![
    (83722603483473956793 / 10000000000000000000000),
    (410788475035815208563 / 5000000000000000000000),
    (45773572932564266097 / 1250000000000000000000),
    (132234766249552324281 / 10000000000000000000000),
    (32550096307599033669 / 1000000000000000000000),
    (71203335672866636151 / 2500000000000000000000),
    (203438101922518960431 / 10000000000000000000000),
    (406876203844937920863 / 5000000000000000000000),
    (268538294537717027769 / 2000000000000000000000),
    (498423349710066453057 / 5000000000000000000000),
    (338215844446141521717 / 2500000000000000000000),
    (996846699420232906113 / 10000000000000000000000),
    (2279523932041460451633 / 10000000000000000000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (673888719357 / 2500000000000025000000),
    (1118909571763 / 5000000000000050000000),
    (3865323975181 / 10000000000000100000000),
    (976502898993 / 2000000000000020000000),
    (4068762079137 / 10000000000000100000000),
    (7628928898383 / 10000000000000100000000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (561489166921 / 400000000000004000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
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
  lower := (436649476134955431697686203879485311729 / 410000000000004100000000000000000000000)
  upper := (120344855620970083 / 113000000000000000)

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
    (223239948047998524546691097844829 / 968668891362000000000000)]
  mass := ![
    (828936668153207493 / 99009900990100000000),
    (4067212624116982263 / 49504950495050000000),
    (704983521513531051 / 99009900990100000000),
    (3222781812632577591 / 99009900990100000000),
    (845980225816435281 / 19801980198020000000),
    (144773401739394681 / 6188118811881250000),
    (472087179585068751 / 12376237623762500000),
    (212439230813231433 / 3094059405940625000),
    (2658794995422940869 / 19801980198020000000),
    (4934884650594717357 / 49504950495050000000),
    (3348671727189520017 / 24752475247525000000),
    (9869769301190424813 / 99009900990100000000),
    (22569543881598618333 / 99009900990100000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (673888719357 / 2500000000000025000000),
    (1118909571763 / 5000000000000050000000),
    (3865323975181 / 10000000000000100000000),
    (976502898993 / 2000000000000020000000),
    (4068762079137 / 10000000000000100000000),
    (7628928898383 / 10000000000000100000000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (561489166921 / 400000000000004000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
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
  lower := (-3643921208897780651907 / 3448275862069000000000)
  upper := (-166220526829267973 / 157296000000000000)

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
    upper.upper + lower.upper = (162439024390297817 / 19662000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((690918861788589193 / 655400000000000000), (1049500243902439037 / 983100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690918861788589193 / 655400000000000000) : ℚ) : ℝ) (((1049500243902439037 / 983100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget10.chosen strikes bid ask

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
    (21904227644647974433438890919431818327974298539 / 50444709942981313734718752000000000000)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (163538204828254299 / 2525252525252500000),
    (2465916386939825783 / 101010101010100000000),
    (3493381548164163967 / 101010101010100000000),
    (821972128979268527 / 101010101010100000000),
    (1387077967653462609 / 101010101010100000000),
    (7449122418879482137 / 101010101010100000000),
    (128433145153042273 / 12626262626262500000),
    (6575777031837178519 / 101010101010100000000),
    (2465916386939825783 / 101010101010100000000),
    (8630707354287875089 / 101010101010100000000),
    (2671409419183885339 / 101010101010100000000),
    (18879672337503274737 / 101010101010100000000),
    (7115196241481370207 / 101010101010100000000),
    (15720216966738232801 / 101010101010100000000),
    (793716837045659833 / 25252525252525000000),
    (5866826070593354869 / 50505050505050000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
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
  lower := (14310021139915596089060089455415923 / 252525252525244949494949495000000000)
  upper := (1114200000000033251 / 19662000000000000000)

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
    (39033333662375388444268328966666827 / 89892473118393600000000000)]
  mass := ![
    (84765875801041233513 / 9999999999999800000000),
    (16190282277997175601 / 249999999999995000000),
    (244125722307042752517 / 9999999999999800000000),
    (345844773268252232733 / 9999999999999800000000),
    (81375240768947584173 / 9999999999999800000000),
    (122062861153471376259 / 9999999999999800000000),
    (20343810192261896043 / 4999999999999900000000),
    (71203335672866636151 / 999999999999980000000),
    (12714881370151185027 / 1249999999999975000000),
    (651001926151880673381 / 9999999999999800000000),
    (244125722307042752517 / 9999999999999800000000),
    (854440028074499633811 / 9999999999999800000000),
    (264469532499204648561 / 9999999999999800000000),
    (45531384715986148287 / 285714285714280000000),
    (440782554165274414269 / 9999999999999800000000),
    (269555485047345122571 / 4999999999999900000000),
    (1556301479707085047299 / 9999999999999800000000),
    (78577966867520323467 / 2499999999999950000000),
    (580815780988742132031 / 4999999999999900000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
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
  lower := (-6347268885871044675009 / 249999999999995000000000)
  upper := (-499199999999992249 / 19662000000000000000)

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
    upper.upper + lower.upper = (307500000000020501 / 9831000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((69085714285583343 / 3277000000000000000), (620400000000004661 / 9831000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((69085714285583343 / 3277000000000000000) : ℚ) : ℝ) (((620400000000004661 / 9831000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (837037057756521325834302579942607177 / 3632019115894654588899750144)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (6747021225375241617 / 101010101010100000000),
    (719225612857238749 / 50505050505050000000),
    (719225612857238749 / 12626262626262500000),
    (198153995379066087 / 2525252525252500000),
    (9217830303558059679 / 101010101010100000000),
    (2595266911700865977 / 25252525252525000000),
    (6398722767448125221 / 25252525252525000000),
    (10069158580002352587 / 101010101010100000000),
    (23025494263045055067 / 101010101010100000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (77878649171 / 156250000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (561489166921 / 400000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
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
  lower := (796799237060871425577075900907149 / 12626262626262500000000000000000000)
  upper := (620400000000004661 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (41433334357834441116107791509554610523 / 179784946236783604301075264256)]
  mass := ![
    (84765875801041233513 / 9999999999999800000000),
    (667955101312148920083 / 9999999999999800000000),
    (71203335672866636151 / 4999999999999900000000),
    (71203335672866636151 / 1249999999999975000000),
    (214336571668334261883 / 2499999999999950000000),
    (109607467158225317457 / 1428571428571400000000),
    (29607509476224902277 / 1249999999999975000000),
    (150544195422658030719 / 1999999999999960000000),
    (330586915624030810701 / 1249999999999975000000),
    (996846699420232906113 / 9999999999999800000000),
    (2279523932041460451633 / 9999999999999800000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (77878649171 / 156250000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (561489166921 / 400000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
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
  lower := (-13176250147020509067520514189807751 / 624999999999987500000000000000000000)
  upper := (-690857142857116999 / 32770000000000000000)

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
    upper.upper + lower.upper = (4131428571428695613 / 98310000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((690857142857116999 / 32770000000000000000), (620400000000004661 / 9831000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690857142857116999 / 32770000000000000000) : ℚ) : ℝ) (((620400000000004661 / 9831000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (19516666831496004229319348701783813934955363487967 / 44946236559196800000000000000000000000000)]
  mass := ![
    (83722603483473956793 / 10000000000000000000000),
    (395530617391593786531 / 5000000000000000000000),
    (61031430576785688129 / 10000000000000000000000),
    (20343810192261896043 / 10000000000000000000000),
    (45773572932564266097 / 1250000000000000000000),
    (71203335672866636151 / 5000000000000000000000),
    (19617245542527542613 / 250000000000000000000),
    (1014284251013457388437 / 10000000000000000000000),
    (841240770271292213163 / 10000000000000000000000),
    (2618660091710498821029 / 10000000000000000000000),
    (410843246832467490591 / 2000000000000000000000),
    (1222154397299355904791 / 10000000000000000000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (1474926253687 / 4999999999999900000000),
    (77878649171 / 156249999999996875000),
    (6916895534533 / 9999999999999800000000),
    (301978435561 / 312499999999993750000),
    (533007832367 / 399999999999992000000),
    (15359576848743 / 9999999999999800000000),
    (561489166921 / 399999999999992000000),
    (5085952598921 / 4999999999999900000000),
    (1444457413233 / 1428571428571400000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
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
  lower := (788831244690246934696545910949618553 / 12499999999999750000000000000000000000)
  upper := (620400000000004661 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (49284512200011185889874377216575596880592159691 / 113500597371707955903117192000000000000)]
  mass := ![
    (845682863469433907 / 101010101010100000000),
    (3995258761531250369 / 50505050505050000000),
    (616479096735208971 / 101010101010100000000),
    (205493032245069657 / 101010101010100000000),
    (462359322551154203 / 12626262626262500000),
    (719225612857238749 / 50505050505050000000),
    (2165015875437719817 / 25252525252525000000),
    (7750022930379567901 / 101010101010100000000),
    (299065752285100023 / 12626262626262500000),
    (1520648438612707381 / 20202020202020000000),
    (3339261773980109199 / 12626262626262500000),
    (4149931786186540309 / 20202020202020000000),
    (12344993912114706109 / 101010101010100000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (1474926253687 / 4999999999999900000000),
    (77878649171 / 156249999999996875000),
    (6916895534533 / 9999999999999800000000),
    (301978435561 / 312499999999993750000),
    (533007832367 / 399999999999992000000),
    (15359576848743 / 9999999999999800000000),
    (561489166921 / 399999999999992000000),
    (5085952598921 / 4999999999999900000000),
    (1444457413233 / 1428571428571400000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (-66546717914243664356183345933913 / 3156565656565561868686868687500000)
  upper := (-690857142857116999 / 32770000000000000000)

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
    upper.upper + lower.upper = (4131428571428695613 / 98310000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((690857142857116999 / 32770000000000000000), (620400000000004661 / 9831000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690857142857116999 / 32770000000000000000) : ℚ) : ℝ) (((620400000000004661 / 9831000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget10.chosen strikes bid ask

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
    (21904227644647974433438890919431818327974298539 / 50444709942981313734718752000000000000)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (163538204828254299 / 2525252525252500000),
    (2465916386939825783 / 101010101010100000000),
    (3493381548164163967 / 101010101010100000000),
    (821972128979268527 / 101010101010100000000),
    (1387077967653462609 / 101010101010100000000),
    (7449122418879482137 / 101010101010100000000),
    (128433145153042273 / 12626262626262500000),
    (6575777031837178519 / 101010101010100000000),
    (2465916386939825783 / 101010101010100000000),
    (8630707354287875089 / 101010101010100000000),
    (2671409419183885339 / 101010101010100000000),
    (18879672337503274737 / 101010101010100000000),
    (7115196241481370207 / 101010101010100000000),
    (15720216966738232801 / 101010101010100000000),
    (793716837045659833 / 25252525252525000000),
    (5866826070593354869 / 50505050505050000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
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
  lower := (14310021139915596089060089455415923 / 252525252525244949494949495000000000)
  upper := (1114200000000033251 / 19662000000000000000)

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
    (39033333662375388444268328966666827 / 89892473118393600000000000)]
  mass := ![
    (84765875801041233513 / 9999999999999800000000),
    (16190282277997175601 / 249999999999995000000),
    (244125722307042752517 / 9999999999999800000000),
    (345844773268252232733 / 9999999999999800000000),
    (81375240768947584173 / 9999999999999800000000),
    (122062861153471376259 / 9999999999999800000000),
    (20343810192261896043 / 4999999999999900000000),
    (71203335672866636151 / 999999999999980000000),
    (12714881370151185027 / 1249999999999975000000),
    (651001926151880673381 / 9999999999999800000000),
    (244125722307042752517 / 9999999999999800000000),
    (854440028074499633811 / 9999999999999800000000),
    (264469532499204648561 / 9999999999999800000000),
    (45531384715986148287 / 285714285714280000000),
    (440782554165274414269 / 9999999999999800000000),
    (269555485047345122571 / 4999999999999900000000),
    (1556301479707085047299 / 9999999999999800000000),
    (78577966867520323467 / 2499999999999950000000),
    (580815780988742132031 / 4999999999999900000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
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
  lower := (-6347268885871044675009 / 249999999999995000000000)
  upper := (-499199999999992249 / 19662000000000000000)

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
    upper.upper + lower.upper = (307500000000020501 / 9831000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((690857142857116999 / 32770000000000000000), (620400000000004661 / 9831000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690857142857116999 / 32770000000000000000) : ℚ) : ℝ) (((620400000000004661 / 9831000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (837037057756521325834302579942607177 / 3632019115894654588899750144)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (6747021225375241617 / 101010101010100000000),
    (719225612857238749 / 50505050505050000000),
    (719225612857238749 / 12626262626262500000),
    (198153995379066087 / 2525252525252500000),
    (9217830303558059679 / 101010101010100000000),
    (2595266911700865977 / 25252525252525000000),
    (6398722767448125221 / 25252525252525000000),
    (10069158580002352587 / 101010101010100000000),
    (23025494263045055067 / 101010101010100000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (77878649171 / 156250000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (561489166921 / 400000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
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
  lower := (796799237060871425577075900907149 / 12626262626262500000000000000000000)
  upper := (620400000000004661 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (41433334357834441116107791509554610523 / 179784946236783604301075264256)]
  mass := ![
    (84765875801041233513 / 9999999999999800000000),
    (667955101312148920083 / 9999999999999800000000),
    (71203335672866636151 / 4999999999999900000000),
    (71203335672866636151 / 1249999999999975000000),
    (214336571668334261883 / 2499999999999950000000),
    (109607467158225317457 / 1428571428571400000000),
    (29607509476224902277 / 1249999999999975000000),
    (150544195422658030719 / 1999999999999960000000),
    (330586915624030810701 / 1249999999999975000000),
    (996846699420232906113 / 9999999999999800000000),
    (2279523932041460451633 / 9999999999999800000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (77878649171 / 156250000000000000000),
    (6916895534533 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (561489166921 / 400000000000000000000),
    (10171905197843 / 10000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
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
  lower := (-13176250147020509067520514189807751 / 624999999999987500000000000000000000)
  upper := (-690857142857116999 / 32770000000000000000)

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
    upper.upper + lower.upper = (4131428571428695613 / 98310000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((690857142857116999 / 32770000000000000000), (620400000000004661 / 9831000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690857142857116999 / 32770000000000000000) : ℚ) : ℝ) (((620400000000004661 / 9831000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (19516666831496004229319348701783813934955363487967 / 44946236559196800000000000000000000000000)]
  mass := ![
    (83722603483473956793 / 10000000000000000000000),
    (395530617391593786531 / 5000000000000000000000),
    (61031430576785688129 / 10000000000000000000000),
    (20343810192261896043 / 10000000000000000000000),
    (45773572932564266097 / 1250000000000000000000),
    (71203335672866636151 / 5000000000000000000000),
    (19617245542527542613 / 250000000000000000000),
    (1014284251013457388437 / 10000000000000000000000),
    (841240770271292213163 / 10000000000000000000000),
    (2618660091710498821029 / 10000000000000000000000),
    (410843246832467490591 / 2000000000000000000000),
    (1222154397299355904791 / 10000000000000000000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (1474926253687 / 4999999999999900000000),
    (77878649171 / 156249999999996875000),
    (6916895534533 / 9999999999999800000000),
    (301978435561 / 312499999999993750000),
    (533007832367 / 399999999999992000000),
    (15359576848743 / 9999999999999800000000),
    (561489166921 / 399999999999992000000),
    (5085952598921 / 4999999999999900000000),
    (1444457413233 / 1428571428571400000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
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
  lower := (788831244690246934696545910949618553 / 12499999999999750000000000000000000000)
  upper := (620400000000004661 / 9831000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (49284512200011185889874377216575596880592159691 / 113500597371707955903117192000000000000)]
  mass := ![
    (845682863469433907 / 101010101010100000000),
    (3995258761531250369 / 50505050505050000000),
    (616479096735208971 / 101010101010100000000),
    (205493032245069657 / 101010101010100000000),
    (462359322551154203 / 12626262626262500000),
    (719225612857238749 / 50505050505050000000),
    (2165015875437719817 / 25252525252525000000),
    (7750022930379567901 / 101010101010100000000),
    (299065752285100023 / 12626262626262500000),
    (1520648438612707381 / 20202020202020000000),
    (3339261773980109199 / 12626262626262500000),
    (4149931786186540309 / 20202020202020000000),
    (12344993912114706109 / 101010101010100000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (1474926253687 / 4999999999999900000000),
    (77878649171 / 156249999999996875000),
    (6916895534533 / 9999999999999800000000),
    (301978435561 / 312499999999993750000),
    (533007832367 / 399999999999992000000),
    (15359576848743 / 9999999999999800000000),
    (561489166921 / 399999999999992000000),
    (5085952598921 / 4999999999999900000000),
    (1444457413233 / 1428571428571400000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (-66546717914243664356183345933913 / 3156565656565561868686868687500000)
  upper := (-690857142857116999 / 32770000000000000000)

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
    upper.upper + lower.upper = (4131428571428695613 / 98310000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((690857142857116999 / 32770000000000000000), (620400000000004661 / 9831000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((690857142857116999 / 32770000000000000000) : ℚ) : ℝ) (((620400000000004661 / 9831000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (104 / 25),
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
    (347916678176922169648207759571560746876366666703 / 1872759856633237455197132664000000000000)]
  mass := ![
    (28255291933680411171 / 3333333333333400000000),
    (5396760759332391867 / 83333333333335000000),
    (88156510833068216187 / 3333333333333400000000),
    (20343810192261896043 / 3333333333333400000000),
    (20343810192261896043 / 3333333333333400000000),
    (23734445224288878717 / 833333333333350000000),
    (81375240769014250839 / 3333333333333400000000),
    (4238293790050395009 / 416666666666675000000),
    (30197843254121564439 / 416666666666675000000),
    (185637268004260634727 / 3333333333333400000000),
    (81375240769014250839 / 3333333333333400000000),
    (44502084795545814261 / 416666666666675000000),
    (45773572932564266097 / 1666666666666700000000),
    (84765875801041233513 / 1666666666666700000000),
    (576407955447020387889 / 3333333333333400000000),
    (17800833918224992371 / 416666666666675000000),
    (223781912114747523141 / 3333333333333400000000),
    (36618858346044746211 / 333333333333340000000),
    (315668121483085420269 / 3333333333333400000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133 / 100),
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
  lower := (1279431136000863910746204482427098026756337671651 / 2083333333333333333333333332500000000000000000000)
  upper := (603748200000000161 / 983100000000000000)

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
    (4732510442776181641640070794484377103299625887 / 25222354971490656867359376000000000000)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (163538204828254299 / 2525252525252500000),
    (2671409419183885339 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (195218380632664659 / 5050505050505000000),
    (1232958193469407841 / 101010101010100000000),
    (1232958193469407841 / 101010101010100000000),
    (328788851591909431 / 4040404040404000000),
    (3287888515918084209 / 101010101010100000000),
    (3904367612654303281 / 101010101010100000000),
    (1348548024107448917 / 12626262626262500000),
    (1387077967653462609 / 50505050505050000000),
    (2568662903061855561 / 50505050505050000000),
    (20164003789033697467 / 101010101010100000000),
    (13999212821687668363 / 101010101010100000000),
    (7531319631776701919 / 50505050505050000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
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
  lower := (-149827064796519140097329945026736615520258550411 / 252525252525244949494949495000000000000000000000)
  upper := (-291644074999999957 / 491550000000000000)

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
    upper.upper + lower.upper = (6820016666666749 / 327700000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((192748616666666411 / 327700000000000000), (1015778666666668977 / 1638500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((192748616666666411 / 327700000000000000) : ℚ) : ℝ) (((1015778666666668977 / 1638500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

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
    (43 / 10),
    (4459999999999 / 1000000000000),
    (231 / 50),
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
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (123435505994027577396888452973790428120345247217 / 344415605817593111687883648000000000000)]
  mass := ![
    (84765875801041233513 / 9999999999999800000000),
    (96972161916378371139 / 1999999999999960000000),
    (254297627403123700539 / 4999999999999900000000),
    (12714881370151185027 / 624999999999987500000),
    (14622113575678862781 / 312499999999993750000),
    (110195638541343603567 / 1249999999999975000000),
    (2966805653031943173 / 1249999999999975000000),
    (2477585455556045196681 / 9999999999999800000000),
    (11503940287260595977 / 1249999999999975000000),
    (1364972788613371977369 / 4999999999999900000000),
    (292224302118656949591 / 1428571428571400000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (3458447767267 / 10000000000000100000000),
    (3051571559353 / 10000000000000100000000),
    (5391109754857 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (561489166921 / 400000000000004000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1200000000000003 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
    (12857142857143 / 100000000000000),
    (-17142857142857 / 50000000000000),
    0,
    (21428571428571 / 100000000000000),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-148000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (61923542130058087808296391730345957989524406770129 / 99999999999998999999999999980000000000000000000000)
  upper := (12175406857142876773 / 19662000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (43 / 10),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (19 / 4),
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
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (2265954583950736225800378860172496988173511617 / 5218418269963584179453664000000000000)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (7260753805987410709 / 101010101010100000000),
    (205493032245069657 / 50505050505050000000),
    (423829379005140511 / 6313131313131250000),
    (147698116926049119 / 6313131313131250000),
    (1113087257993369733 / 12626262626262500000),
    (146627840716549861 / 25252525252525000000),
    (4636436540026543227 / 20202020202020000000),
    (2196206782117729939 / 10101010101010000000),
    (885064911536219483 / 6313131313131250000),
    (908825043389527253 / 6313131313131250000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (3458447767267 / 10000000000000100000000),
    (3051571559353 / 10000000000000100000000),
    (5391109754857 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (561489166921 / 400000000000004000000),
    (10171905197843 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-599999999999879 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (1499999999999 / 25000000000000),
    (57833333333333 / 50000000000000),
    (61458333333333 / 20000000000000),
    0,
    (-1961 / 4000),
    (-30850000000001 / 100000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-37333333333333 / 10000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-297365523709019333433296746971561462208059157643 / 505050505050505050505050505000000000000000000000)
  upper := (-1929444305555161703 / 3277000000000000000)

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
    upper.upper + lower.upper = (119748204762381311 / 3932400000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((192748616666666411 / 327700000000000000), (1015778666666668977 / 1638500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((192748616666666411 / 327700000000000000) : ℚ) : ℝ) (((1015778666666668977 / 1638500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (43 / 10),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (361578754932022867943543093300818159 / 1008894198859626274694375040)]
  mass := ![
    (848317389523896727 / 101010101010100000000),
    (3891194982381989181 / 50505050505050000000),
    (1130211677347378063 / 50505050505050000000),
    (128433145153042273 / 6313131313131250000),
    (147698116926049119 / 3156565656565625000),
    (1113087257993369733 / 12626262626262500000),
    (29967733869009527 / 12626262626262500000),
    (25026115712687325219 / 101010101010100000000),
    (116201417043036323 / 12626262626262500000),
    (13787603925387595731 / 50505050505050000000),
    (20662324392228269163 / 101010101010100000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (3458447767267 / 10000000000000000000000),
    (3051571559353 / 10000000000000000000000),
    (5391109754857 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (7018614586513 / 5000000000000000000000),
    (5085952598921 / 5000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(1200000000000003 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
    (12857142857143 / 100000000000000),
    (-17142857142857 / 50000000000000),
    0,
    (21428571428571 / 100000000000000),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-148000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (62549032454604126437247566342429042099 / 101010101010100000000000000000000000000)
  upper := (12175406857142876773 / 19662000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (43 / 10),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1314253658691314565393907888662019477 / 3026682596578878824083125120)]
  mass := ![
    (848317389523896727 / 101010101010100000000),
    (3891194982381989181 / 50505050505050000000),
    (328788851591909431 / 5050505050505000000),
    (51373258061014889 / 50505050505050000000),
    (147698116926049119 / 6313131313131250000),
    (1113087257993369733 / 12626262626262500000),
    (586511362865189343 / 101010101010100000000),
    (4636436540026543227 / 20202020202020000000),
    (2196206782117729939 / 10101010101010000000),
    (12873671440526920671 / 101010101010100000000),
    (3165713567657005421 / 20202020202020000000),
    (842442404847 / 10000000000000000000000),
    (7193362701449 / 10000000000000000000000),
    (1220628623741 / 10000000000000000000000),
    (1042620282779 / 5000000000000000000000),
    (3814464449191 / 10000000000000000000000),
    (3458447767267 / 10000000000000000000000),
    (3051571559353 / 10000000000000000000000),
    (5391109754857 / 10000000000000000000000),
    (301978435561 / 312500000000000000000),
    (533007832367 / 400000000000000000000),
    (15359576848743 / 10000000000000000000000),
    (7018614586513 / 5000000000000000000000),
    (5085952598921 / 5000000000000000000000),
    (10111201892631 / 10000000000000000000000),
    (4286145537 / 156250000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-14999999999999 / 25000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999999 / 100000000000000),
    (23133333333333 / 20000000000000),
    (61458333333333 / 20000000000000),
    0,
    (-1961 / 4000),
    (-30850000000001 / 100000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-37333333333333 / 10000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-59473104741803218420259085666312192099 / 101010101010100000000000000000000000000)
  upper := (-578833291666627247 / 983100000000000000)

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
    upper.upper + lower.upper = (199580341270110611 / 6554000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1927486166666659623 / 3277000000000000000), (1015778666666668977 / 1638500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1927486166666659623 / 3277000000000000000) : ℚ) : ℝ) (((1015778666666668977 / 1638500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (104 / 25),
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
    (347916678176922169648207759571560746876366666703 / 1872759856633237455197132664000000000000)]
  mass := ![
    (28255291933680411171 / 3333333333333400000000),
    (5396760759332391867 / 83333333333335000000),
    (88156510833068216187 / 3333333333333400000000),
    (20343810192261896043 / 3333333333333400000000),
    (20343810192261896043 / 3333333333333400000000),
    (23734445224288878717 / 833333333333350000000),
    (81375240769014250839 / 3333333333333400000000),
    (4238293790050395009 / 416666666666675000000),
    (30197843254121564439 / 416666666666675000000),
    (185637268004260634727 / 3333333333333400000000),
    (81375240769014250839 / 3333333333333400000000),
    (44502084795545814261 / 416666666666675000000),
    (45773572932564266097 / 1666666666666700000000),
    (84765875801041233513 / 1666666666666700000000),
    (576407955447020387889 / 3333333333333400000000),
    (17800833918224992371 / 416666666666675000000),
    (223781912114747523141 / 3333333333333400000000),
    (36618858346044746211 / 333333333333340000000),
    (315668121483085420269 / 3333333333333400000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133 / 100),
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
  lower := (1279431136000863910746204482427098026756337671651 / 2083333333333333333333333332500000000000000000000)
  upper := (603748200000000161 / 983100000000000000)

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
    (4732510442776181641640070794484377103299625887 / 25222354971490656867359376000000000000)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (163538204828254299 / 2525252525252500000),
    (2671409419183885339 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (616479096735208971 / 101010101010100000000),
    (195218380632664659 / 5050505050505000000),
    (1232958193469407841 / 101010101010100000000),
    (1232958193469407841 / 101010101010100000000),
    (328788851591909431 / 4040404040404000000),
    (3287888515918084209 / 101010101010100000000),
    (3904367612654303281 / 101010101010100000000),
    (1348548024107448917 / 12626262626262500000),
    (1387077967653462609 / 50505050505050000000),
    (2568662903061855561 / 50505050505050000000),
    (20164003789033697467 / 101010101010100000000),
    (13999212821687668363 / 101010101010100000000),
    (7531319631776701919 / 50505050505050000000),
    (842442404847 / 9999999999999800000000),
    (7193362701449 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1220628623741 / 9999999999999800000000),
    (1729223883633 / 9999999999999800000000),
    (65390819129 / 357142857142850000000),
    (1118909571763 / 4999999999999900000000),
    (146221137219 / 624999999999987500000),
    (3051571559353 / 9999999999999800000000),
    (419591089411 / 1249999999999975000000),
    (581251725591 / 1428571428571400000000),
    (4780795442987 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (6611738378599 / 9999999999999800000000),
    (1104378278623 / 1428571428571400000000),
    (7527209846403 / 9999999999999800000000),
    (7934086054319 / 9999999999999800000000),
    (7222052690469 / 9999999999999800000000),
    (712033363849 / 1249999999999975000000),
    (712033363849 / 1428571428571400000000),
    (2339538195503 / 4999999999999900000000),
    (971457962141 / 1249999999999975000000),
    (4286145537 / 156249999999996875000)]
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
  lower := (-149827064796519140097329945026736615520258550411 / 252525252525244949494949495000000000000000000000)
  upper := (-291644074999999957 / 491550000000000000)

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
    upper.upper + lower.upper = (6820016666666749 / 327700000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((240393076388888367 / 409625000000000000), (121694518095238369 / 196620000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((240393076388888367 / 409625000000000000) : ℚ) : ℝ) (((121694518095238369 / 196620000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (1110919553946485314140471921346471 / 3099740452358400000000000)]
  mass := ![
    (839266097040012213 / 99009900990100000000),
    (5836496229129096531 / 99009900990100000000),
    (592761654823868541 / 19801980198020000000),
    (255376683813559869 / 6188118811881250000),
    (2560960547539899219 / 99009900990100000000),
    (10502815728671841663 / 99009900990100000000),
    (2381117812459118667 / 9900990099010000000),
    (4518548718884809389 / 24752475247525000000),
    (10081983728585112201 / 99009900990100000000),
    (20253169453768303437 / 99009900990100000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (77878649171 / 156250000000001562500),
    (6916895534533 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (11189095717629 / 10000000000000100000000),
    (712033363849 / 1250000000000012500000),
    (7323771742447 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(300000000000001 / 500000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (21428571428571 / 100000000000000),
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
  lower := (61994425778404343022044438338868303 / 100000000000001000000000000000000000)
  upper := (1015778666666668977 / 1638500000000000000)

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
    (849732968981718030230682353761596338025940439 / 1956906851236344067295124000000000000)]
  mass := ![
    (856220967687285187 / 101010101010100000000),
    (7260753805987410709 / 101010101010100000000),
    (205493032245069657 / 50505050505050000000),
    (423829379005140511 / 6313131313131250000),
    (3801621096532273503 / 101010101010100000000),
    (4366726935204447383 / 50505050505050000000),
    (5522625241582837941 / 25252525252525000000),
    (11237900200894734241 / 50505050505050000000),
    (14006918810396467061 / 101010101010100000000),
    (14592573952293450937 / 101010101010100000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (77878649171 / 156250000000001562500),
    (6916895534533 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (533007832367 / 400000000000004000000),
    (15359576848743 / 10000000000000100000000),
    (11189095717629 / 10000000000000100000000),
    (712033363849 / 1250000000000012500000),
    (7323771742447 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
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
  lower := (-37132966973911302620943458799277866921236579327 / 63131313131313131313131313125000000000000000000)
  upper := (-5782458499998818539 / 9831000000000000000)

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
    upper.upper + lower.upper = (312213500001195323 / 9831000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((578064049999998779 / 983100000000000000), (1015790666666668977 / 1638500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((578064049999998779 / 983100000000000000) : ℚ) : ℝ) (((1015790666666668977 / 1638500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (361 / 9831),
    (457 / 9831),
    (586 / 9831),
    (757 / 9831),
    (34 / 339),
    (432 / 3277),
    (1715 / 9831),
    (2281 / 9831),
    (993 / 3277),
    (3806 / 9831)]
def ask : Fin 10 → ℚ := ![
    (364 / 9831),
    (154 / 3277),
    (197 / 3277),
    (763 / 9831),
    (331 / 3277),
    (434 / 3277),
    (1726 / 9831),
    (2294 / 9831),
    (3031 / 9831),
    (3871 / 9831)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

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
    (1184901415697503183839700033111 / 6378066774400000000000)]
  mass := ![
    (839266097040012213 / 99009900990100000000),
    (48257800579798227 / 618811881188125000),
    (1352417367801568761 / 24752475247525000000),
    (262570393216870299 / 12376237623762500000),
    (5611093334495996787 / 49504950495050000000),
    (1032297299359205121 / 4950495049505000000),
    (704983521513531051 / 24752475247525000000),
    (1208543179737340359 / 19801980198020000000),
    (219552010985667987 / 990099009901000000),
    (1087688861763705333 / 9900990099010000000),
    (9376280836131250107 / 99009900990100000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (77878649171 / 156250000000001562500),
    (6916895534533 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (4729935916997 / 5000000000000050000000),
    (7730647950361 / 10000000000000100000000),
    (11494252873563 / 10000000000000100000000),
    (11189095717629 / 10000000000000100000000),
    (712033363849 / 1250000000000012500000),
    (7323771742447 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-25107142857143 / 20000000000000),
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
  lower := (30915111083783339963618609017454989 / 50000000000000500000000000000000000)
  upper := (607852914285715373 / 983100000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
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
    (319923382242868508378009198850581 / 1722078029088000000000000)]
  mass := ![
    (839266097040012213 / 99009900990100000000),
    (1477108330790302683 / 19801980198020000000),
    (1356254012816667657 / 19801980198020000000),
    (3726341470858367097 / 99009900990100000000),
    (4280257094903369217 / 49504950495050000000),
    (1032297299359205121 / 4950495049505000000),
    (704983521513531051 / 24752475247525000000),
    (1235294786580715377 / 6188118811881250000),
    (13690528207965013581 / 99009900990100000000),
    (7397920828883167209 / 49504950495050000000),
    (842442404847 / 10000000000000100000000),
    (195091925333 / 250000000000002500000),
    (2695554877429 / 10000000000000100000000),
    (3814464449191 / 10000000000000100000000),
    (77878649171 / 156250000000001562500),
    (6916895534533 / 10000000000000100000000),
    (301978435561 / 312500000000003125000),
    (4729935916997 / 5000000000000050000000),
    (7730647950361 / 10000000000000100000000),
    (11494252873563 / 10000000000000100000000),
    (11189095717629 / 10000000000000100000000),
    (712033363849 / 1250000000000012500000),
    (7323771742447 / 10000000000000100000000),
    (10111201892631 / 10000000000000100000000),
    (4286145537 / 156250000000001562500)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-294164962942883546819270432124839797 / 500000000000005000000000000000000000)
  upper := (-361491968749974613 / 614437500000000000)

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
    upper.upper + lower.upper = (5080304187199309 / 169500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((48116448611111001 / 81925000000000000), (304474104761904971 / 491550000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((48116448611111001 / 81925000000000000) : ℚ) : ℝ) (((304474104761904971 / 491550000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row01.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row01
