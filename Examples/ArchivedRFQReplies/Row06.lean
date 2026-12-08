import Examples.ArchivedRFQRanking.Row06
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 6. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row06

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (93 / 20),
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
    (97 / 20),
    (39157081265462441139999822919 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (114808089951919089 / 57142857142856000000),
    (100457078708129202873 / 4999999999999900000000),
    (160731325932986724597 / 4999999999999900000000),
    (48219397779906017379 / 1999999999999960000000),
    (301371236124387608619 / 4999999999999900000000),
    (108493645004763539103 / 1999999999999960000000),
    (160731325932986724597 / 2499999999999950000000),
    (2692249709377502637 / 19999999999999600000),
    (442011146315788492641 / 4999999999999900000000),
    (1989050158420798216887 / 9999999999999800000000),
    (27266921363630783637 / 714285714285700000000),
    (887663861734661293887 / 4999999999999900000000),
    (345195636710743598373 / 4999999999999900000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(-399999999999939 / 400000000000000), (11764705882353 / 25000000000000), Sum.elim ![
    (3 / 100000000000000),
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
    (-3 / 50000000000000),
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2856420149153747449928410465158665679 / 2656249999999946875000000000000000000)
  upper := (42818611764712346741 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (47 / 10),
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
    (97 / 20),
    (964646455812739015247027056969695181 / 100550505050504045000000000)]
  mass := ![
    (130092047019281537 / 101010101010100000000),
    (1051143739913815021 / 50505050505050000000),
    (710302576724246889 / 50505050505050000000),
    (8117743733974077 / 4040404040404000000),
    (1014717966748779827 / 50505050505050000000),
    (1623548746797845703 / 50505050505050000000),
    (487064624039454721 / 20202020202020000000),
    (1014717966748779827 / 20202020202020000000),
    (7508912953940162639 / 101010101010100000000),
    (1095895404088520597 / 20202020202020000000),
    (27194441508863663 / 202020202020200000),
    (4464759053694833259 / 50505050505050000000),
    (20091415741624224413 / 101010101010100000000),
    (1927964136822378641 / 50505050505050000000),
    (10451595057511321107 / 50505050505050000000),
    (2001531189411960633 / 50505050505050000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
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
  lower := (-57618508912886347828642908738976421 / 53661616161615625000000000000000000)
  upper := (-726819599999999401 / 676906000000000000)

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
    upper.upper + lower.upper = (1096800000110493597 / 676906000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((10685935294117215359 / 9954500000000000000), (727916400000001456497 / 676906000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10685935294117215359 / 9954500000000000000) : ℚ) : ℝ) (((727916400000001456497 / 676906000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (93 / 20),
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
    (3102937723985925569249522183 / 394237623762380180000000000)]
  mass := ![
    (2652332111100441 / 1980198019802000000),
    (1127241147219667623 / 49504950495050000000),
    (2685486262494642057 / 99009900990100000000),
    (2735217489577527801 / 49504950495050000000),
    (2983873624993936719 / 49504950495050000000),
    (994624541664645573 / 19801980198020000000),
    (14819905670801931909 / 99009900990100000000),
    (44559179466573547413 / 99009900990100000000),
    (33016872480722361 / 309405940594062500),
    (261431916166868931 / 3414134516900000000),
    (43636804469 / 3333333333333400000000),
    (2575714555201 / 10000000000000200000000),
    (120834304837 / 500000000000010000000),
    (2555611153247 / 5000000000000100000000),
    (1264615967653 / 2000000000000040000000),
    (2147332750683 / 3333333333333400000000),
    (12899175880253 / 10000000000000200000000),
    (92417673937 / 37453183520600000000),
    (5067254197601 / 2000000000000040000000),
    (5327972233657 / 5000000000000100000000),
    (52916926767 / 166666666666670000000),
    (3432835401 / 133333333333336000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-99999999999999 / 100000000000000), (11764705882353 / 25000000000000), Sum.elim ![
    (1 / 100000000000000),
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
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (452502201845554828576455567682649819 / 420792079207933415841584158500000000)
  upper := (10704652941176670789 / 9954500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (91 / 20),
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
    (47 / 10),
    (24 / 5),
    (19605115007482750172300060777 / 2488625000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (113851355869186429923 / 5000000000000000000000),
    (271234112511958847757 / 10000000000000000000000),
    (276256966447330307901 / 5000000000000000000000),
    (100457078708129202873 / 2000000000000000000000),
    (703199550956904420111 / 10000000000000000000000),
    (21818021781919779999 / 156250000000000000000),
    (261188404641015927471 / 10000000000000000000000),
    (994525079210449108443 / 2500000000000000000000),
    (1808227416746025651717 / 10000000000000000000000),
    (148174191094558074237 / 10000000000000000000000),
    (1075204670547953187 / 78125000000000000000),
    (43636804469 / 3333333333333400000000),
    (2575714555201 / 10000000000000200000000),
    (120834304837 / 500000000000010000000),
    (2555611153247 / 5000000000000100000000),
    (1264615967653 / 2000000000000040000000),
    (2147332750683 / 3333333333333400000000),
    (12899175880253 / 10000000000000200000000),
    (92417673937 / 37453183520600000000),
    (5067254197601 / 2000000000000040000000),
    (5327972233657 / 5000000000000100000000),
    (52916926767 / 166666666666670000000),
    (3432835401 / 133333333333336000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-2376470588234949 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (4705882352941 / 20000000000000),
    (11764705882353 / 50000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-9411764705883 / 20000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-22811404390144123578532287206822005123 / 21250000000000425000000000000000000000)
  upper := (-42743741176463821961 / 39818000000000000000)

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
    upper.upper + lower.upper = (14974117648572239 / 7963600000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((72664359999999967189 / 67690600000000000000), (10704652941176548117 / 9954500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((72664359999999967189 / 67690600000000000000) : ℚ) : ℝ) (((10704652941176548117 / 9954500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (93 / 20),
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
    (39032650000779553640000141463 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (15068561806214380431 / 1249999999999975000000),
    (72831382063386172083 / 624999999999987500000),
    (114808089951919089 / 57142857142856000000),
    (100457078708129202873 / 1999999999999960000000),
    (21818021781919779999 / 78124999999998437500),
    (647948157667418358531 / 4999999999999900000000),
    (698678982415110105981 / 9999999999999800000000),
    (528203319847266748707 / 1999999999999960000000),
    (100457078708129202873 / 2499999999999950000000),
    (6591174369 / 500000000000000000000),
    (1003506248173 / 5000000000000000000000),
    (957528544879 / 10000000000000000000000),
    (2080361364207 / 10000000000000000000000),
    (5057807479031 / 10000000000000000000000),
    (790384979783 / 1250000000000000000000),
    (1288399650409 / 2000000000000000000000),
    (201549623129 / 156250000000000000000),
    (12551418780451 / 5000000000000000000000),
    (59913226041 / 25000000000000000000),
    (1581262253251 / 1250000000000000000000),
    (198796965569 / 1250000000000000000000),
    (79161092973 / 1000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-33999999999998791 / 34000000000000000), (47058823529411 / 100000000000000), Sum.elim ![
    0,
    0,
    0,
    0,
    (-1 / 50000000000000),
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
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (11425680596599247034381217175639969363 / 10624999999999787500000000000000000000)
  upper := (727916400000001309617 / 676906000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (19 / 4),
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
    (788823863649265440808082237 / 100550505050504045000000000)]
  mass := ![
    (2705914577991359 / 2020202020202000000),
    (845598305623814839 / 50505050505050000000),
    (456623085036799407 / 25252525252525000000),
    (152207695012266469 / 12626262626262500000),
    (5682420613792965011 / 50505050505050000000),
    (3348569290270872419 / 50505050505050000000),
    (13089861771057946637 / 50505050505050000000),
    (2820915947561547313 / 20202020202020000000),
    (11770728414285643973 / 101010101010100000000),
    (5783892410467135923 / 25252525252525000000),
    (561265875358048261 / 25252525252525000000),
    (641809113968777483 / 101010101010100000000),
    (6591174369 / 500000000000000000000),
    (1003506248173 / 5000000000000000000000),
    (957528544879 / 10000000000000000000000),
    (2080361364207 / 10000000000000000000000),
    (5057807479031 / 10000000000000000000000),
    (790384979783 / 1250000000000000000000),
    (1288399650409 / 2000000000000000000000),
    (201549623129 / 156250000000000000000),
    (12551418780451 / 5000000000000000000000),
    (59913226041 / 25000000000000000000),
    (1581262253251 / 1250000000000000000000),
    (198796965569 / 1250000000000000000000),
    (79161092973 / 1000000000000000000000),
    (1 / 10000000000000)]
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
    (11764705882353 / 50000000000000),
    (11764705882353 / 50000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-230418226163056157609290325006464337 / 214646464646462500000000000000000000)
  upper := (-1816608999999999029 / 1692265000000000000)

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
    upper.upper + lower.upper = (74870588235394001 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1816608999999999029 / 1692265000000000000), (10704652941176552617 / 9954500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1816608999999999029 / 1692265000000000000) : ℚ) : ℝ) (((10704652941176552617 / 9954500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (93 / 20),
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
    (97 / 20),
    (39157081265462441139999822919 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (114808089951919089 / 57142857142856000000),
    (100457078708129202873 / 4999999999999900000000),
    (160731325932986724597 / 4999999999999900000000),
    (48219397779906017379 / 1999999999999960000000),
    (301371236124387608619 / 4999999999999900000000),
    (108493645004763539103 / 1999999999999960000000),
    (160731325932986724597 / 2499999999999950000000),
    (2692249709377502637 / 19999999999999600000),
    (442011146315788492641 / 4999999999999900000000),
    (1989050158420798216887 / 9999999999999800000000),
    (27266921363630783637 / 714285714285700000000),
    (887663861734661293887 / 4999999999999900000000),
    (345195636710743598373 / 4999999999999900000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(-399999999999939 / 400000000000000), (11764705882353 / 25000000000000), Sum.elim ![
    (3 / 100000000000000),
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
    (-3 / 50000000000000),
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2856420149153747449928410465158665679 / 2656249999999946875000000000000000000)
  upper := (42818611764712346741 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (47 / 10),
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
    (97 / 20),
    (964646455812739015247027056969695181 / 100550505050504045000000000)]
  mass := ![
    (130092047019281537 / 101010101010100000000),
    (1051143739913815021 / 50505050505050000000),
    (710302576724246889 / 50505050505050000000),
    (8117743733974077 / 4040404040404000000),
    (1014717966748779827 / 50505050505050000000),
    (1623548746797845703 / 50505050505050000000),
    (487064624039454721 / 20202020202020000000),
    (1014717966748779827 / 20202020202020000000),
    (7508912953940162639 / 101010101010100000000),
    (1095895404088520597 / 20202020202020000000),
    (27194441508863663 / 202020202020200000),
    (4464759053694833259 / 50505050505050000000),
    (20091415741624224413 / 101010101010100000000),
    (1927964136822378641 / 50505050505050000000),
    (10451595057511321107 / 50505050505050000000),
    (2001531189411960633 / 50505050505050000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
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
  lower := (-57618508912886347828642908738976421 / 53661616161615625000000000000000000)
  upper := (-726819599999999401 / 676906000000000000)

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
    upper.upper + lower.upper = (1096800000110493597 / 676906000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((2271311249999998789 / 2115331250000000000), (2140998823529416497 / 1990900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2271311249999998789 / 2115331250000000000) : ℚ) : ℝ) (((2140998823529416497 / 1990900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (93 / 20),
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
    (3102937723985925569249522183 / 394237623762380180000000000)]
  mass := ![
    (2652332111100441 / 1980198019802000000),
    (1127241147219667623 / 49504950495050000000),
    (2685486262494642057 / 99009900990100000000),
    (2735217489577527801 / 49504950495050000000),
    (2983873624993936719 / 49504950495050000000),
    (994624541664645573 / 19801980198020000000),
    (14819905670801931909 / 99009900990100000000),
    (44559179466573547413 / 99009900990100000000),
    (33016872480722361 / 309405940594062500),
    (261431916166868931 / 3414134516900000000),
    (43636804469 / 3333333333333400000000),
    (2575714555201 / 10000000000000200000000),
    (120834304837 / 500000000000010000000),
    (2555611153247 / 5000000000000100000000),
    (1264615967653 / 2000000000000040000000),
    (2147332750683 / 3333333333333400000000),
    (12899175880253 / 10000000000000200000000),
    (92417673937 / 37453183520600000000),
    (5067254197601 / 2000000000000040000000),
    (5327972233657 / 5000000000000100000000),
    (52916926767 / 166666666666670000000),
    (3432835401 / 133333333333336000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-99999999999999 / 100000000000000), (11764705882353 / 25000000000000), Sum.elim ![
    (1 / 100000000000000),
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
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (452502201845554828576455567682649819 / 420792079207933415841584158500000000)
  upper := (10704652941176670789 / 9954500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (91 / 20),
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
    (47 / 10),
    (24 / 5),
    (19605115007482750172300060777 / 2488625000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (113851355869186429923 / 5000000000000000000000),
    (271234112511958847757 / 10000000000000000000000),
    (276256966447330307901 / 5000000000000000000000),
    (100457078708129202873 / 2000000000000000000000),
    (703199550956904420111 / 10000000000000000000000),
    (21818021781919779999 / 156250000000000000000),
    (261188404641015927471 / 10000000000000000000000),
    (994525079210449108443 / 2500000000000000000000),
    (1808227416746025651717 / 10000000000000000000000),
    (148174191094558074237 / 10000000000000000000000),
    (1075204670547953187 / 78125000000000000000),
    (43636804469 / 3333333333333400000000),
    (2575714555201 / 10000000000000200000000),
    (120834304837 / 500000000000010000000),
    (2555611153247 / 5000000000000100000000),
    (1264615967653 / 2000000000000040000000),
    (2147332750683 / 3333333333333400000000),
    (12899175880253 / 10000000000000200000000),
    (92417673937 / 37453183520600000000),
    (5067254197601 / 2000000000000040000000),
    (5327972233657 / 5000000000000100000000),
    (52916926767 / 166666666666670000000),
    (3432835401 / 133333333333336000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-2376470588234949 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (4705882352941 / 20000000000000),
    (11764705882353 / 50000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-9411764705883 / 20000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-22811404390144123578532287206822005123 / 21250000000000425000000000000000000000)
  upper := (-42743741176463821961 / 39818000000000000000)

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
    upper.upper + lower.upper = (14974117648572239 / 7963600000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((72664359999999967189 / 67690600000000000000), (10704652941176548117 / 9954500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((72664359999999967189 / 67690600000000000000) : ℚ) : ℝ) (((10704652941176548117 / 9954500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (79 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (93 / 20),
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
    (24 / 5),
    (156983484980091 / 19909000000000)]
  mass := ![
    (2705914577991359 / 2020202020202000000),
    (4893195528543801801 / 101010101010100000000),
    (2863759595046242147 / 25252525252525000000),
    (360788610399184567 / 101010101010100000000),
    (1014717966748779827 / 20202020202020000000),
    (220384058403230101 / 789141414141406250),
    (6544930885529478369 / 50505050505050000000),
    (7057363458736465717 / 101010101010100000000),
    (6669233836456145817 / 25252525252525000000),
    (4058871866994109207 / 101010101010100000000),
    (2197058123 / 166666666666665000000),
    (497155353757 / 1999999999999980000000),
    (2559125636647 / 9999999999999900000000),
    (561978608781 / 1111111111111100000000),
    (790384979783 / 1249999999999987500000),
    (6441998252047 / 9999999999999900000000),
    (12721126455371 / 9999999999999900000000),
    (252844624151 / 101010101010100000000),
    (2795357951457 / 1111111111111100000000),
    (407974647601 / 454545454545450000000),
    (1089336674369 / 2499999999999975000000),
    (188908445929 / 2499999999999975000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-33999999999998791 / 34000000000000000), (47058823529411 / 100000000000000), Sum.elim ![
    0,
    0,
    0,
    0,
    (-1 / 50000000000000),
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
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (228513611932836219268927 / 212499999999997875000000)
  upper := (727916400000001309617 / 676906000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (93 / 20),
    (24 / 5),
    (1604690939892965987149998537 / 197118811881190090000000000)]
  mass := ![
    (127515966880285863 / 99009900990100000000),
    (4935718024705195497 / 99009900990100000000),
    (10706240579251454523 / 99009900990100000000),
    (6709040070783856047 / 99009900990100000000),
    (12830656587472640763 / 49504950495050000000),
    (2765056225827655287 / 19801980198020000000),
    (1031922961976809881 / 12376237623762500000),
    (13526893766638981773 / 49504950495050000000),
    (69934538085803127 / 12376237623762500000),
    (588071760258886299 / 49504950495050000000),
    (2197058123 / 166666666666665000000),
    (497155353757 / 1999999999999980000000),
    (2559125636647 / 9999999999999900000000),
    (561978608781 / 1111111111111100000000),
    (790384979783 / 1249999999999987500000),
    (6441998252047 / 9999999999999900000000),
    (12721126455371 / 9999999999999900000000),
    (252844624151 / 101010101010100000000),
    (2795357951457 / 1111111111111100000000),
    (407974647601 / 454545454545450000000),
    (1089336674369 / 2499999999999975000000),
    (188908445929 / 2499999999999975000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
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
  lower := (-112955096680973343556004563260354197 / 105198019801980198019801980187500000)
  upper := (-726819599999999401 / 676906000000000000)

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
    upper.upper + lower.upper = (64517647058935801 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((9085244999999989869 / 8461325000000000000), (10704994117649104363 / 9954500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((9085244999999989869 / 8461325000000000000) : ℚ) : ℝ) (((10704994117649104363 / 9954500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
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
    (23 / 5),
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
    (97 / 20),
    (63249999406629043765742816139999822919 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (15068561806214380431 / 2499999999999950000000),
    (15068561806214380431 / 1249999999999975000000),
    (51663640478463590049 / 1428571428571400000000),
    (48219397779906017379 / 1999999999999960000000),
    (301371236124387608619 / 4999999999999900000000),
    (108493645004763539103 / 1999999999999960000000),
    (306394090059759068763 / 9999999999999800000000),
    (2692249709377502637 / 15999999999999680000),
    (1105027865789421231603 / 9999999999999800000000),
    (212969006861209910091 / 1999999999999960000000),
    (413883164277468315837 / 1999999999999960000000),
    (72831382063386172083 / 499999999999990000000),
    (1538249017717509669 / 624999999999987500000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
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
  lower := (43907725147401314128481529012047544361 / 40999999999999180000000000000000000000)
  upper := (21320948780487818869 / 19909000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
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
    (23 / 5),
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
    (97 / 20),
    (1277777765941795099815045574646527681 / 100550505050504045000000000)]
  mass := ![
    (2705914577991359 / 2020202020202000000),
    (845598305623814839 / 50505050505050000000),
    (456623085036799407 / 25252525252525000000),
    (152207695012266469 / 25252525252525000000),
    (456623085036799407 / 25252525252525000000),
    (152207695012266469 / 6313131313131250000),
    (3044153900246339481 / 101010101010100000000),
    (3044153900246339481 / 50505050505050000000),
    (4261815460344471233 / 101010101010100000000),
    (145865707720130787 / 2525252525252500000),
    (3094889798583424937 / 20202020202020000000),
    (11161897634236578097 / 101010101010100000000),
    (5378005223768432073 / 50505050505050000000),
    (4180638023004730463 / 20202020202020000000),
    (735670525892789617 / 5050505050505000000),
    (15537868865833431 / 6313131313131250000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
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
  lower := (-873026716101263377811392717293409539 / 828282828282820000000000000000000000)
  upper := (-8393794146341448643 / 7963600000000000000)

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
    upper.upper + lower.upper = (672926829268394523 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((4174897073170556159 / 3981800000000000000), (1072797439024390247 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4174897073170556159 / 3981800000000000000) : ℚ) : ℝ) (((1072797439024390247 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (25299999762702420304551857 / 1990900000000000)]
  mass := ![
    (2652332111100441 / 1980198019802000000),
    (2055557386106802171 / 99009900990100000000),
    (397849816666056249 / 99009900990100000000),
    (994624541664645573 / 19801980198020000000),
    (2983873624993936719 / 99009900990100000000),
    (8454308604148992321 / 99009900990100000000),
    (13593202069415502699 / 49504950495050000000),
    (15781376061078317019 / 99009900990100000000),
    (1615767567934403367 / 49504950495050000000),
    (33520836303178762329 / 99009900990100000000),
    (73104903812515311 / 24752475247525000000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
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
  lower := (2209287005531369956140349 / 2050000000000020500000000)
  upper := (21455948780487821029 / 19909000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (632499994211081661178581783953405910421550000447 / 49772500000000000000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (207611295996787019271 / 10000000000000000000000),
    (40182831483271681149 / 10000000000000000000000),
    (562559640765503536089 / 10000000000000000000000),
    (105479932643500663017 / 5000000000000000000000),
    (884022292631476985283 / 10000000000000000000000),
    (72831382063386172083 / 250000000000000000000),
    (331508359736816369481 / 2500000000000000000000),
    (426842127430878683007 / 10000000000000000000000),
    (3385604466621054995229 / 10000000000000000000000),
    (7383595285064046411 / 2500000000000000000000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (-107470729331066607268691636917968160091 / 102500000000001025000000000000000000000)
  upper := (-52186213414634120741 / 49772500000000000000)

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
    upper.upper + lower.upper = (2907317073170863663 / 99545000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((4174897073170556159 / 3981800000000000000), (1072797439024390247 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4174897073170556159 / 3981800000000000000) : ℚ) : ℝ) (((1072797439024390247 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (505999995260022449919536185164900148351 / 39818000000000000000000000000)]
  mass := ![
    (12879112654908872163 / 10000000000000000000000),
    (248309291986207055307 / 10000000000000000000000),
    (15068561806214380431 / 2500000000000000000000),
    (100457078708129202873 / 10000000000000000000000),
    (15068561806214380431 / 1250000000000000000000),
    (26118840464111592747 / 250000000000000000000),
    (331508359736816369481 / 10000000000000000000000),
    (1647496090813138927119 / 5000000000000000000000),
    (1044753618564563709879 / 10000000000000000000000),
    (163192524361374740067 / 5000000000000000000000),
    (3385604466621054995229 / 10000000000000000000000),
    (7383595285064046411 / 2500000000000000000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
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
  lower := (36821450092184188152220052689043127893 / 34166666666666325000000000000000000000)
  upper := (21455948780487821029 / 19909000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (9 / 2),
    (91 / 20),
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
    (6324999942208885234408111550000447 / 497725000000000000000000)]
  mass := ![
    (130092047019281537 / 101010101010100000000),
    (2508174666527343993 / 101010101010100000000),
    (152207695012266469 / 25252525252525000000),
    (1014717966748779827 / 101010101010100000000),
    (456623085036799407 / 25252525252525000000),
    (2181643628509826123 / 25252525252525000000),
    (4566230850369004171 / 101010101010100000000),
    (735670525892789617 / 2525252525252500000),
    (3348569290270872419 / 25252525252525000000),
    (4311536640715946293 / 101010101010100000000),
    (3419802491536318177 / 10101010101010000000),
    (74581770556202489 / 25252525252525000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-1432943057747341351393931 / 1366666666666653000000000)
  upper := (-52186213414634120741 / 49772500000000000000)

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
    upper.upper + lower.upper = (2907317073170863663 / 99545000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((52186213414634120741 / 49772500000000000000), (1072797439024390247 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((52186213414634120741 / 49772500000000000000) : ℚ) : ℝ) (((1072797439024390247 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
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
    (23 / 5),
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
    (97 / 20),
    (63249999406629043765742816139999822919 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (15068561806214380431 / 2499999999999950000000),
    (15068561806214380431 / 1249999999999975000000),
    (51663640478463590049 / 1428571428571400000000),
    (48219397779906017379 / 1999999999999960000000),
    (301371236124387608619 / 4999999999999900000000),
    (108493645004763539103 / 1999999999999960000000),
    (306394090059759068763 / 9999999999999800000000),
    (2692249709377502637 / 15999999999999680000),
    (1105027865789421231603 / 9999999999999800000000),
    (212969006861209910091 / 1999999999999960000000),
    (413883164277468315837 / 1999999999999960000000),
    (72831382063386172083 / 499999999999990000000),
    (1538249017717509669 / 624999999999987500000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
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
  lower := (43907725147401314128481529012047544361 / 40999999999999180000000000000000000000)
  upper := (21320948780487818869 / 19909000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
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
    (23 / 5),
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
    (97 / 20),
    (1277777765941795099815045574646527681 / 100550505050504045000000000)]
  mass := ![
    (2705914577991359 / 2020202020202000000),
    (845598305623814839 / 50505050505050000000),
    (456623085036799407 / 25252525252525000000),
    (152207695012266469 / 25252525252525000000),
    (456623085036799407 / 25252525252525000000),
    (152207695012266469 / 6313131313131250000),
    (3044153900246339481 / 101010101010100000000),
    (3044153900246339481 / 50505050505050000000),
    (4261815460344471233 / 101010101010100000000),
    (145865707720130787 / 2525252525252500000),
    (3094889798583424937 / 20202020202020000000),
    (11161897634236578097 / 101010101010100000000),
    (5378005223768432073 / 50505050505050000000),
    (4180638023004730463 / 20202020202020000000),
    (735670525892789617 / 5050505050505000000),
    (15537868865833431 / 6313131313131250000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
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
  lower := (-873026716101263377811392717293409539 / 828282828282820000000000000000000000)
  upper := (-8393794146341448643 / 7963600000000000000)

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
    upper.upper + lower.upper = (672926829268394523 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((4174897073170556159 / 3981800000000000000), (1072797439024390247 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4174897073170556159 / 3981800000000000000) : ℚ) : ℝ) (((1072797439024390247 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (25299999762702420304551857 / 1990900000000000)]
  mass := ![
    (2652332111100441 / 1980198019802000000),
    (2055557386106802171 / 99009900990100000000),
    (397849816666056249 / 99009900990100000000),
    (994624541664645573 / 19801980198020000000),
    (2983873624993936719 / 99009900990100000000),
    (8454308604148992321 / 99009900990100000000),
    (13593202069415502699 / 49504950495050000000),
    (15781376061078317019 / 99009900990100000000),
    (1615767567934403367 / 49504950495050000000),
    (33520836303178762329 / 99009900990100000000),
    (73104903812515311 / 24752475247525000000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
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
  lower := (2209287005531369956140349 / 2050000000000020500000000)
  upper := (21455948780487821029 / 19909000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (632499994211081661178581783953405910421550000447 / 49772500000000000000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (207611295996787019271 / 10000000000000000000000),
    (40182831483271681149 / 10000000000000000000000),
    (562559640765503536089 / 10000000000000000000000),
    (105479932643500663017 / 5000000000000000000000),
    (884022292631476985283 / 10000000000000000000000),
    (72831382063386172083 / 250000000000000000000),
    (331508359736816369481 / 2500000000000000000000),
    (426842127430878683007 / 10000000000000000000000),
    (3385604466621054995229 / 10000000000000000000000),
    (7383595285064046411 / 2500000000000000000000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (-107470729331066607268691636917968160091 / 102500000000001025000000000000000000000)
  upper := (-52186213414634120741 / 49772500000000000000)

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
    upper.upper + lower.upper = (2907317073170863663 / 99545000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((4174897073170556159 / 3981800000000000000), (1072797439024390247 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4174897073170556159 / 3981800000000000000) : ℚ) : ℝ) (((1072797439024390247 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (505999995260022449919536185164900148351 / 39818000000000000000000000000)]
  mass := ![
    (12879112654908872163 / 10000000000000000000000),
    (248309291986207055307 / 10000000000000000000000),
    (15068561806214380431 / 2500000000000000000000),
    (100457078708129202873 / 10000000000000000000000),
    (15068561806214380431 / 1250000000000000000000),
    (26118840464111592747 / 250000000000000000000),
    (331508359736816369481 / 10000000000000000000000),
    (1647496090813138927119 / 5000000000000000000000),
    (1044753618564563709879 / 10000000000000000000000),
    (163192524361374740067 / 5000000000000000000000),
    (3385604466621054995229 / 10000000000000000000000),
    (7383595285064046411 / 2500000000000000000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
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
  lower := (36821450092184188152220052689043127893 / 34166666666666325000000000000000000000)
  upper := (21455948780487821029 / 19909000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (9 / 2),
    (91 / 20),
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
    (6324999942208885234408111550000447 / 497725000000000000000000)]
  mass := ![
    (130092047019281537 / 101010101010100000000),
    (2508174666527343993 / 101010101010100000000),
    (152207695012266469 / 25252525252525000000),
    (1014717966748779827 / 101010101010100000000),
    (456623085036799407 / 25252525252525000000),
    (2181643628509826123 / 25252525252525000000),
    (4566230850369004171 / 101010101010100000000),
    (735670525892789617 / 2525252525252500000),
    (3348569290270872419 / 25252525252525000000),
    (4311536640715946293 / 101010101010100000000),
    (3419802491536318177 / 10101010101010000000),
    (74581770556202489 / 25252525252525000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-1432943057747341351393931 / 1366666666666653000000000)
  upper := (-52186213414634120741 / 49772500000000000000)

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
    upper.upper + lower.upper = (2907317073170863663 / 99545000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((52186213414634120741 / 49772500000000000000), (1072797439024390247 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((52186213414634120741 / 49772500000000000000) : ℚ) : ℝ) (((1072797439024390247 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (4569999999999 / 1000000000000),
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
    (97 / 20),
    (63249999418509020896942282815007431169 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (114808089951919089 / 57142857142856000000),
    (26118840464111592747 / 999999999999980000000),
    (100457078708129202873 / 4999999999999900000000),
    (303882663092073338691 / 9999999999999800000000),
    (621578174506518192777 / 4999999999999900000000),
    (108493645004763539103 / 1999999999999960000000),
    (2692249709377502637 / 19999999999999600000),
    (442011146315788492641 / 4999999999999900000000),
    (1989050158420798216887 / 9999999999999800000000),
    (27266921363630783637 / 714285714285700000000),
    (55251393289586061579 / 9999999999999800000000),
    (2385855619317743568237 / 9999999999999800000000),
    (1538249017717509669 / 624999999999987500000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    0,
    (-2 / 5),
    0,
    0,
    (2 / 5)] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (662074939901555793861939183095926467 / 6249999999999875000000000000000000000)
  upper := (4218000000000015149 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (97 / 20),
    (63249999412800687620693156748332025169 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (114808089951919089 / 57142857142856000000),
    (26118840464111592747 / 999999999999980000000),
    (100457078708129202873 / 4999999999999900000000),
    (301371236124387608619 / 9999999999999800000000),
    (38269363317306363 / 57142857142856000000),
    (1238970637400193502101 / 9999999999999800000000),
    (108493645004763539103 / 1999999999999960000000),
    (2692249709377502637 / 19999999999999600000),
    (442011146315788492641 / 4999999999999900000000),
    (1989050158420798216887 / 9999999999999800000000),
    (79504602291853969131 / 1999999999999960000000),
    (2425320900238890755079 / 9999999999999800000000),
    (1538249017717509669 / 624999999999987500000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-188571428571427 / 100000000000000),
    0,
    0,
    (17142857142857 / 100000000000000)] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-386939146207661258314464183095926467 / 6249999999999875000000000000000000000)
  upper := (-15407142857142289 / 248862500000000000)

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
    upper.upper + lower.upper = (1752857142857248909 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((6082285714285473 / 99545000000000000), (107280000000000099 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((6082285714285473 / 99545000000000000) : ℚ) : ℝ) (((107280000000000099 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (47 / 10),
    (24 / 5),
    (252999997674372082143466586385731879 / 19909000000000000000000000)]
  mass := ![
    (2652332111100441 / 1980198019802000000),
    (2055557386106802171 / 99009900990100000000),
    (397849816666056249 / 99009900990100000000),
    (5569897433321817189 / 99009900990100000000),
    (422715430207499121 / 24752475247525000000),
    (13640565142829000673 / 99009900990100000000),
    (4728729249513697131 / 19801980198020000000),
    (28474679735656170093 / 99009900990100000000),
    (23160542898759915231 / 99009900990100000000),
    (15230188294232769 / 6188118811881250000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-2 / 5),
    0,
    0,
    (2 / 5)] ![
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
  lower := (13471294354224277645779 / 125000000000001250000000)
  upper := (107280000000000099 / 995450000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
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
    (47 / 10),
    (24 / 5),
    (12649999882837507644555815676382948950369385715149 / 995450000000000000000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (207611295996787019271 / 10000000000000000000000),
    (40182831483271681149 / 10000000000000000000000),
    (562559640765503536089 / 10000000000000000000000),
    (42694258450957411221 / 2500000000000000000000),
    (731901573444884192361 / 5000000000000000000000),
    (2296161799042681779957 / 10000000000000000000000),
    (11480808995291908899 / 10000000000000000000000),
    (696024045334859477049 / 2500000000000000000000),
    (2425320900238890755079 / 10000000000000000000000),
    (1538249017717509669 / 625000000000000000000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-188571428571427 / 100000000000000),
    0,
    0,
    (17142857142857 / 100000000000000)] ![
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
  lower := (-381880414176560765608042033058697789 / 6250000000000062500000000000000000000)
  upper := (-6082285714285473 / 99545000000000000)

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
    upper.upper + lower.upper = (46457142857145369 / 995450000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((6082285714285473 / 99545000000000000), (107280000000000099 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((6082285714285473 / 99545000000000000) : ℚ) : ℝ) (((107280000000000099 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (49 / 10),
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
    (25299999767903357175525734840184993027803957132189 / 1990900000000000000000000000000000000000)]
  mass := ![
    (12879112654908872163 / 10000000000000000000000),
    (248309291986207055307 / 10000000000000000000000),
    (15068561806214380431 / 2500000000000000000000),
    (15068561806214380431 / 2500000000000000000000),
    (26118840464111592747 / 1000000000000000000000),
    (43949971934800276257 / 1250000000000000000000),
    (1377697079425729067973 / 10000000000000000000000),
    (2491335551961344231253 / 10000000000000000000000),
    (2686509304880206682547 / 10000000000000000000000),
    (2425320900238890755079 / 10000000000000000000000),
    (1538249017717509669 / 625000000000000000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-2 / 5),
    0,
    0,
    (2 / 5)] ![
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
  lower := (74840524182270277805713624485771929 / 694444444444437500000000000000000000)
  upper := (107280000000000099 / 995450000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (49 / 10),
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
    (126499998829888496402483694385715149 / 9954500000000000000000000)]
  mass := ![
    (130092047019281537 / 101010101010100000000),
    (2508174666527343993 / 101010101010100000000),
    (152207695012266469 / 25252525252525000000),
    (152207695012266469 / 25252525252525000000),
    (263826671354662553 / 10101010101010000000),
    (443939110452528043 / 12626262626262500000),
    (7392945186311961539 / 50505050505050000000),
    (23193553525683654343 / 101010101010100000000),
    (115967767629211201 / 101010101010100000000),
    (7030545912473328051 / 25252525252525000000),
    (24498190911503947021 / 101010101010100000000),
    (15537868865833431 / 6313131313131250000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-188571428571427 / 100000000000000),
    0,
    0,
    (17142857142857 / 100000000000000)] ![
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
  lower := (-848623142457294000919 / 13888888888888750000000)
  upper := (-6082285714285473 / 99545000000000000)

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
    upper.upper + lower.upper = (46457142857145369 / 995450000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((6082285714285473 / 99545000000000000), (107280000000000099 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((6082285714285473 / 99545000000000000) : ℚ) : ℝ) (((107280000000000099 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (4569999999999 / 1000000000000),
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
    (97 / 20),
    (63249999418509020896942282815007431169 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (114808089951919089 / 57142857142856000000),
    (26118840464111592747 / 999999999999980000000),
    (100457078708129202873 / 4999999999999900000000),
    (303882663092073338691 / 9999999999999800000000),
    (621578174506518192777 / 4999999999999900000000),
    (108493645004763539103 / 1999999999999960000000),
    (2692249709377502637 / 19999999999999600000),
    (442011146315788492641 / 4999999999999900000000),
    (1989050158420798216887 / 9999999999999800000000),
    (27266921363630783637 / 714285714285700000000),
    (55251393289586061579 / 9999999999999800000000),
    (2385855619317743568237 / 9999999999999800000000),
    (1538249017717509669 / 624999999999987500000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    0,
    (-2 / 5),
    0,
    0,
    (2 / 5)] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (662074939901555793861939183095926467 / 6249999999999875000000000000000000000)
  upper := (4218000000000015149 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (97 / 20),
    (63249999412800687620693156748332025169 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (114808089951919089 / 57142857142856000000),
    (26118840464111592747 / 999999999999980000000),
    (100457078708129202873 / 4999999999999900000000),
    (301371236124387608619 / 9999999999999800000000),
    (38269363317306363 / 57142857142856000000),
    (1238970637400193502101 / 9999999999999800000000),
    (108493645004763539103 / 1999999999999960000000),
    (2692249709377502637 / 19999999999999600000),
    (442011146315788492641 / 4999999999999900000000),
    (1989050158420798216887 / 9999999999999800000000),
    (79504602291853969131 / 1999999999999960000000),
    (2425320900238890755079 / 9999999999999800000000),
    (1538249017717509669 / 624999999999987500000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-188571428571427 / 100000000000000),
    0,
    0,
    (17142857142857 / 100000000000000)] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-386939146207661258314464183095926467 / 6249999999999875000000000000000000000)
  upper := (-15407142857142289 / 248862500000000000)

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
    upper.upper + lower.upper = (1752857142857248909 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((6082285714285473 / 99545000000000000), (107280000000000099 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((6082285714285473 / 99545000000000000) : ℚ) : ℝ) (((107280000000000099 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (47 / 10),
    (24 / 5),
    (252999997674372082143466586385731879 / 19909000000000000000000000)]
  mass := ![
    (2652332111100441 / 1980198019802000000),
    (2055557386106802171 / 99009900990100000000),
    (397849816666056249 / 99009900990100000000),
    (5569897433321817189 / 99009900990100000000),
    (422715430207499121 / 24752475247525000000),
    (13640565142829000673 / 99009900990100000000),
    (4728729249513697131 / 19801980198020000000),
    (28474679735656170093 / 99009900990100000000),
    (23160542898759915231 / 99009900990100000000),
    (15230188294232769 / 6188118811881250000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-2 / 5),
    0,
    0,
    (2 / 5)] ![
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
  lower := (13471294354224277645779 / 125000000000001250000000)
  upper := (107280000000000099 / 995450000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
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
    (47 / 10),
    (24 / 5),
    (12649999882837507644555815676382948950369385715149 / 995450000000000000000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (207611295996787019271 / 10000000000000000000000),
    (40182831483271681149 / 10000000000000000000000),
    (562559640765503536089 / 10000000000000000000000),
    (42694258450957411221 / 2500000000000000000000),
    (731901573444884192361 / 5000000000000000000000),
    (2296161799042681779957 / 10000000000000000000000),
    (11480808995291908899 / 10000000000000000000000),
    (696024045334859477049 / 2500000000000000000000),
    (2425320900238890755079 / 10000000000000000000000),
    (1538249017717509669 / 625000000000000000000),
    (1296142707 / 99009900990100000000),
    (86014604409 / 400000000000004000000),
    (17013977799 / 200000000000002000000),
    (1937921824301 / 10000000000000100000000),
    (5289271731377 / 10000000000000100000000),
    (2310348735497 / 2500000000000025000000),
    (16405054086089 / 10000000000000100000000),
    (24568689286257 / 10000000000000100000000),
    (6334067746997 / 2500000000000025000000),
    (2131188893467 / 2000000000000020000000),
    (1587507802999 / 5000000000000050000000),
    (128731327543 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-188571428571427 / 100000000000000),
    0,
    0,
    (17142857142857 / 100000000000000)] ![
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
  lower := (-381880414176560765608042033058697789 / 6250000000000062500000000000000000000)
  upper := (-6082285714285473 / 99545000000000000)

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
    upper.upper + lower.upper = (46457142857145369 / 995450000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((6082285714285473 / 99545000000000000), (107280000000000099 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((6082285714285473 / 99545000000000000) : ℚ) : ℝ) (((107280000000000099 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (49 / 10),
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
    (25299999767903357175525734840184993027803957132189 / 1990900000000000000000000000000000000000)]
  mass := ![
    (12879112654908872163 / 10000000000000000000000),
    (248309291986207055307 / 10000000000000000000000),
    (15068561806214380431 / 2500000000000000000000),
    (15068561806214380431 / 2500000000000000000000),
    (26118840464111592747 / 1000000000000000000000),
    (43949971934800276257 / 1250000000000000000000),
    (1377697079425729067973 / 10000000000000000000000),
    (2491335551961344231253 / 10000000000000000000000),
    (2686509304880206682547 / 10000000000000000000000),
    (2425320900238890755079 / 10000000000000000000000),
    (1538249017717509669 / 625000000000000000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-2 / 5),
    0,
    0,
    (2 / 5)] ![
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
  lower := (74840524182270277805713624485771929 / 694444444444437500000000000000000000)
  upper := (107280000000000099 / 995450000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (49 / 10),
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
    (126499998829888496402483694385715149 / 9954500000000000000000000)]
  mass := ![
    (130092047019281537 / 101010101010100000000),
    (2508174666527343993 / 101010101010100000000),
    (152207695012266469 / 25252525252525000000),
    (152207695012266469 / 25252525252525000000),
    (263826671354662553 / 10101010101010000000),
    (443939110452528043 / 12626262626262500000),
    (7392945186311961539 / 50505050505050000000),
    (23193553525683654343 / 101010101010100000000),
    (115967767629211201 / 101010101010100000000),
    (7030545912473328051 / 25252525252525000000),
    (24498190911503947021 / 101010101010100000000),
    (15537868865833431 / 6313131313131250000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1241094841529 / 9999999999999900000000),
    (419633261339 / 2499999999999975000000),
    (857952145261 / 1999999999999980000000),
    (2323702442363 / 2499999999999975000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨0, 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-188571428571427 / 100000000000000),
    0,
    0,
    (17142857142857 / 100000000000000)] ![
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
  lower := (-848623142457294000919 / 13888888888888750000000)
  upper := (-6082285714285473 / 99545000000000000)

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
    upper.upper + lower.upper = (46457142857145369 / 995450000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((6082285714285473 / 99545000000000000), (107280000000000099 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((6082285714285473 / 99545000000000000) : ℚ) : ℝ) (((107280000000000099 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 35) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (104 / 25),
    (21 / 5),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (97 / 20),
    (102647674287588511870004009257 / 9954499999999701365000000000)]
  mass := ![
    (267885543221144541 / 199999999999994000000),
    (83714232256757669061 / 4999999999999850000000),
    (45205685418643141293 / 2499999999999925000000),
    (15068561806214380431 / 2499999999999925000000),
    (45205685418643141293 / 2499999999999925000000),
    (45205685418643141293 / 2499999999999925000000),
    (627856741925732517957 / 9999999999999700000000),
    (155708471997615264453 / 9999999999999700000000),
    (684363848699061444573 / 4999999999999850000000),
    (335903356930266397107 / 2499999999999925000000),
    (442011146315788492641 / 4999999999999850000000),
    (2486312698025972771109 / 9999999999999700000000),
    (89406800050231990557 / 1999999999999940000000),
    (515057793547722013017 / 9999999999999700000000),
    (694050781288792117707 / 4999999999999850000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 35) where
  hedge := ⟨(-2566799999999999 / 2000000000000000), (41 / 100), Sum.elim ![
    0,
    0,
    (3 / 100),
    (8 / 5),
    0,
    (13 / 40),
    (162499999999999 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (-9 / 50),
    (-8 / 5),
    0,
    (-194999999999999 / 100000000000000),
    (1 / 2),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (6369256817056994094115299580709363346527 / 9999999999999700000000000000000000000000)
  upper := (25361106800000005669 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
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
    (23 / 5),
    (4619999999999 / 1000000000000),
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
    (97 / 20),
    (50935664731009631056669565419 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (15068561806214380431 / 2499999999999950000000),
    (15068561806214380431 / 1249999999999975000000),
    (51663640478463590049 / 1428571428571400000000),
    (160731325932986724597 / 4999999999999900000000),
    (6099179778708201603 / 178571428571425000000),
    (1372913409010965772599 / 9999999999999800000000),
    (26654611550553881829 / 199999999999996000000),
    (890719431212105598807 / 9999999999999800000000),
    (355187528289424681587 / 1428571428571400000000),
    (12772400007175998651 / 285714285714280000000),
    (51663640478463590049 / 1428571428571400000000),
    (536943085694869089357 / 9999999999999800000000),
    (1004570787081192028731 / 9999999999999800000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(-396639999999983 / 400000000000000), (9 / 100), Sum.elim ![
    0,
    0,
    0,
    (109666666666663 / 100000000000000),
    (33333333333333 / 12500000000000),
    (130000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-23333333333333 / 6250000000000),
    0,
    (-130000000000001 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-3024057395350301762614379244821047695509 / 4999999999999900000000000000000000000000)
  upper := (-192659067733319987 / 318544000000000000)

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
    upper.upper + lower.upper = (639361666667503647 / 19909000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((147259611111110827 / 248862500000000000), (644127571428571761 / 995450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((147259611111110827 / 248862500000000000) : ℚ) : ℝ) (((644127571428571761 / 995450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (89 / 20),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    0,
    (39 / 10),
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
    (247499997745766697403545214900013551 / 19909000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (113851355869186429923 / 5000000000000000000000),
    (301371236124387608619 / 5000000000000000000000),
    (21818021781919779999 / 625000000000000000000),
    (9895022252749776483 / 40000000000000000000),
    (1928775911196140695161 / 10000000000000000000000),
    (3214626518659834491939 / 10000000000000000000000),
    (1121770712240392765419 / 10000000000000000000000),
    (13394277161357227047 / 10000000000000000000000),
    (27374553947954457783 / 5000000000000000000000),
    (130910413407 / 10000000000000000000000),
    (1609821597 / 6250000000000000000),
    (590817817319 / 2500000000000000000000),
    (3368498457983 / 10000000000000000000000),
    (3841546546787 / 10000000000000000000000),
    (3660310834297 / 5000000000000000000000),
    (16405054086089 / 10000000000000000000000),
    (24568689286257 / 10000000000000000000000),
    (6334067746997 / 2500000000000000000000),
    (2131188893467 / 2000000000000000000000),
    (1587507802999 / 5000000000000000000000),
    (128731327543 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(1200000000000087 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (-22072916666667 / 25000000000000),
    (163 / 800),
    (-3 / 10),
    (3 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    (52916666666667 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (646826937294753079139575138510427451 / 1000000000000000000000000000000000000)
  upper := (25755355000001711763 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (97 / 20),
    0,
    (39 / 10),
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
    (247499997753484273993038594033322093 / 19909000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (113851355869186429923 / 5000000000000000000000),
    (301371236124387608619 / 5000000000000000000000),
    (21818021781919779999 / 625000000000000000000),
    (9895022252749776483 / 40000000000000000000),
    (323695031392949653701 / 10000000000000000000000),
    (2408179414586305613319 / 5000000000000000000000),
    (1138513558692164299227 / 10000000000000000000000),
    (27374553947954457783 / 5000000000000000000000),
    (130910413407 / 10000000000000000000000),
    (1609821597 / 6250000000000000000),
    (590817817319 / 2500000000000000000000),
    (3368498457983 / 10000000000000000000000),
    (3841546546787 / 10000000000000000000000),
    (3660310834297 / 5000000000000000000000),
    (16405054086089 / 10000000000000000000000),
    (24568689286257 / 10000000000000000000000),
    (6334067746997 / 2500000000000000000000),
    (2131188893467 / 2000000000000000000000),
    (1587507802999 / 5000000000000000000000),
    (128731327543 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (-627 / 800),
    (93979166666667 / 50000000000000),
    (-72222222222223 / 50000000000000),
    0,
    (24600000000001 / 100000000000000),
    (2511111111111 / 100000000000000),
    0] ![
    0,
    0,
    (11 / 80),
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-591735717236341224016280516475779793 / 1000000000000000000000000000000000000)
  upper := (-147260829861110827 / 248862500000000000)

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
    upper.upper + lower.upper = (2193622222223979443 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((23561537777777748793 / 39818000000000000000), (4025797321428580017 / 6221562500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((23561537777777748793 / 39818000000000000000) : ℚ) : ℝ) (((4025797321428580017 / 6221562500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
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
    (24749999778126820599620281371318016285866300009537 / 1990900000000000000000000000000000000000)]
  mass := ![
    (12879112654908872163 / 10000000000000000000000),
    (248309291986207055307 / 10000000000000000000000),
    (562559640765503536089 / 10000000000000000000000),
    (803656629663433623 / 400000000000000000000),
    (21818021781919779999 / 625000000000000000000),
    (9895022252749776483 / 40000000000000000000),
    (160731325932986724597 / 5000000000000000000000),
    (4821939777989901737907 / 10000000000000000000000),
    (560885356120246382709 / 5000000000000000000000),
    (13394277161357227047 / 10000000000000000000000),
    (27374553947954457783 / 5000000000000000000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1013473268371 / 4999999999999950000000),
    (47526573409 / 138888888888887500000),
    (403098581881 / 1111111111111100000000),
    (225074282531 / 303030303030300000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (-88291666666667 / 100000000000000),
    (163 / 800),
    (-3 / 10),
    (3 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    (52916666666667 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (64682693729408462836927424213349317540020884358837 / 99999999999999000000000000000000000000000000000000)
  upper := (25755355000000016549 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (4619999999999 / 1000000000000),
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
    (24749999775736405390191141308803273577505966677907 / 1990900000000000000000000000000000000000)]
  mass := ![
    (12879112654908872163 / 10000000000000000000000),
    (248309291986207055307 / 10000000000000000000000),
    (562559640765503536089 / 10000000000000000000000),
    (803656629663433623 / 400000000000000000000),
    (21818021781919779999 / 625000000000000000000),
    (9895022252749776483 / 40000000000000000000),
    (323695031392949653701 / 10000000000000000000000),
    (2408179414586305613319 / 5000000000000000000000),
    (1138513558692164299227 / 10000000000000000000000),
    (27374553947954457783 / 5000000000000000000000),
    (2197058123 / 166666666666665000000),
    (91227840743 / 454545454545450000000),
    (957528544879 / 9999999999999900000000),
    (1013473268371 / 4999999999999950000000),
    (47526573409 / 138888888888887500000),
    (403098581881 / 1111111111111100000000),
    (225074282531 / 303030303030300000000),
    (16405054086089 / 9999999999999900000000),
    (24996007905973 / 9999999999999900000000),
    (19971075347 / 8333333333333250000),
    (1581262253251 / 1249999999999987500000),
    (198796965569 / 1249999999999987500000),
    (8795676997 / 111111111111110000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (-627 / 800),
    (93979166666667 / 50000000000000),
    (-72222222222223 / 50000000000000),
    0,
    (24600000000001 / 100000000000000),
    (2511111111111 / 100000000000000),
    0] ![
    0,
    0,
    (11 / 80),
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-59173571723565932933884152375213123173323524220207 / 99999999999999000000000000000000000000000000000000)
  upper := (-147260829861110827 / 248862500000000000)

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
    upper.upper + lower.upper = (2193622222222284229 / 39818000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((117807688888888589 / 199090000000000000), (5153020571428907797 / 7963600000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((117807688888888589 / 199090000000000000) : ℚ) : ℝ) (((5153020571428907797 / 7963600000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 35) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (104 / 25),
    (21 / 5),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (97 / 20),
    (102647674287588511870004009257 / 9954499999999701365000000000)]
  mass := ![
    (267885543221144541 / 199999999999994000000),
    (83714232256757669061 / 4999999999999850000000),
    (45205685418643141293 / 2499999999999925000000),
    (15068561806214380431 / 2499999999999925000000),
    (45205685418643141293 / 2499999999999925000000),
    (45205685418643141293 / 2499999999999925000000),
    (627856741925732517957 / 9999999999999700000000),
    (155708471997615264453 / 9999999999999700000000),
    (684363848699061444573 / 4999999999999850000000),
    (335903356930266397107 / 2499999999999925000000),
    (442011146315788492641 / 4999999999999850000000),
    (2486312698025972771109 / 9999999999999700000000),
    (89406800050231990557 / 1999999999999940000000),
    (515057793547722013017 / 9999999999999700000000),
    (694050781288792117707 / 4999999999999850000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 35) where
  hedge := ⟨(-2566799999999999 / 2000000000000000), (41 / 100), Sum.elim ![
    0,
    0,
    (3 / 100),
    (8 / 5),
    0,
    (13 / 40),
    (162499999999999 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (-9 / 50),
    (-8 / 5),
    0,
    (-194999999999999 / 100000000000000),
    (1 / 2),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (6369256817056994094115299580709363346527 / 9999999999999700000000000000000000000000)
  upper := (25361106800000005669 / 39818000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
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
    (23 / 5),
    (4619999999999 / 1000000000000),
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
    (97 / 20),
    (50935664731009631056669565419 / 4977249999999900455000000000)]
  mass := ![
    (38269363317306363 / 28571428571428000000),
    (83714232256757669061 / 4999999999999900000000),
    (45205685418643141293 / 2499999999999950000000),
    (15068561806214380431 / 2499999999999950000000),
    (15068561806214380431 / 1249999999999975000000),
    (51663640478463590049 / 1428571428571400000000),
    (160731325932986724597 / 4999999999999900000000),
    (6099179778708201603 / 178571428571425000000),
    (1372913409010965772599 / 9999999999999800000000),
    (26654611550553881829 / 199999999999996000000),
    (890719431212105598807 / 9999999999999800000000),
    (355187528289424681587 / 1428571428571400000000),
    (12772400007175998651 / 285714285714280000000),
    (51663640478463590049 / 1428571428571400000000),
    (536943085694869089357 / 9999999999999800000000),
    (1004570787081192028731 / 9999999999999800000000),
    (130910413407 / 10000000000000000000000),
    (1075182555113 / 5000000000000000000000),
    (850698889949 / 10000000000000000000000),
    (1098655301623 / 10000000000000000000000),
    (892681350143 / 5000000000000000000000),
    (1157786312723 / 5000000000000000000000),
    (1974188100859 / 5000000000000000000000),
    (2067616213773 / 5000000000000000000000),
    (6370778482093 / 10000000000000000000000),
    (4042460706213 / 5000000000000000000000),
    (991338801547 / 1000000000000000000000),
    (12942471123613 / 10000000000000000000000),
    (14905883248781 / 10000000000000000000000),
    (2752026241901 / 2500000000000000000000),
    (2130477759807 / 2000000000000000000000),
    (6693893013207 / 10000000000000000000000),
    (95862338643 / 5000000000000000000000),
    (264863082023 / 1000000000000000000000),
    (85820885027 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(-396639999999983 / 400000000000000), (9 / 100), Sum.elim ![
    0,
    0,
    0,
    (109666666666663 / 100000000000000),
    (33333333333333 / 12500000000000),
    (130000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-23333333333333 / 6250000000000),
    0,
    (-130000000000001 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-3024057395350301762614379244821047695509 / 4999999999999900000000000000000000000000)
  upper := (-192659067733319987 / 318544000000000000)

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
    upper.upper + lower.upper = (639361666667503647 / 19909000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((147231111111110827 / 248862500000000000), (12880625714285731369 / 19909000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((147231111111110827 / 248862500000000000) : ℚ) : ℝ) (((12880625714285731369 / 19909000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (43 / 10),
    (89 / 20),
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
    (386718746421922601215570552297366351965262500613 / 31107812500000000000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (455405423476845719691 / 10000000000000000000000),
    (45205685418643141293 / 5000000000000000000000),
    (1007919356371506335493 / 10000000000000000000000),
    (1372913409010965772599 / 10000000000000000000000),
    (141477052513929460713 / 2500000000000000000000),
    (3897734653875353071473 / 10000000000000000000000),
    (43949971934800276257 / 312500000000000000000),
    (1121770712240392765419 / 10000000000000000000000),
    (13394277161357227047 / 10000000000000000000000),
    (27374553947954457783 / 5000000000000000000000),
    (43636804469 / 3333333333333400000000),
    (2575714555201 / 10000000000000200000000),
    (120834304837 / 500000000000010000000),
    (2555611153247 / 5000000000000100000000),
    (1264615967653 / 2000000000000040000000),
    (2147332750683 / 3333333333333400000000),
    (12899175880253 / 10000000000000200000000),
    (92417673937 / 37453183520600000000),
    (5067254197601 / 2000000000000040000000),
    (5327972233657 / 5000000000000100000000),
    (52916926767 / 166666666666670000000),
    (3432835401 / 133333333333336000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(600000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (66500000000001 / 50000000000000),
    0,
    0,
    (-3 / 10),
    (3 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-74000000000001 / 50000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (335434037228600123666474784046345708999088328771 / 520833333333343750000000000000000000000000000000)
  upper := (12822060000000016789 / 19909000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (223 / 50),
    (4619999999999 / 1000000000000),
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
    (6187499943290807114048774092666859074133299991917 / 497725000000000000000000000000000000000)]
  mass := ![
    (267885543221144541 / 200000000000000000000),
    (113851355869186429923 / 5000000000000000000000),
    (301371236124387608619 / 5000000000000000000000),
    (190868449545415485459 / 10000000000000000000000),
    (532422517153074775227 / 10000000000000000000000),
    (1372913409010965772599 / 10000000000000000000000),
    (2823960101460398703 / 100000000000000000000),
    (15358771144712287017 / 200000000000000000000),
    (2408179414586305613319 / 5000000000000000000000),
    (1138513558692164299227 / 10000000000000000000000),
    (27374553947954457783 / 5000000000000000000000),
    (43636804469 / 3333333333333400000000),
    (2575714555201 / 10000000000000200000000),
    (120834304837 / 500000000000010000000),
    (2555611153247 / 5000000000000100000000),
    (1264615967653 / 2000000000000040000000),
    (2147332750683 / 3333333333333400000000),
    (12899175880253 / 10000000000000200000000),
    (92417673937 / 37453183520600000000),
    (5067254197601 / 2000000000000040000000),
    (5327972233657 / 5000000000000100000000),
    (52916926767 / 166666666666670000000),
    (3432835401 / 133333333333336000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-1199999999999917 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (14458333333333 / 12500000000000),
    (33333333333333 / 12500000000000),
    (54166666666667 / 50000000000000),
    (-72222222222223 / 50000000000000),
    0,
    (24600000000001 / 100000000000000),
    (2511111111111 / 100000000000000),
    0] ![
    0,
    0,
    0,
    (-373333333333329 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-4978578459530215488542038211259445517269695107739 / 8333333333333500000000000000000000000000000000000)
  upper := (-23788444444442763353 / 39818000000000000000)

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
    upper.upper + lower.upper = (74227022222290809 / 1592720000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((11778488888888883131 / 19909000000000000000), (6440312857142873729 / 9954500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((11778488888888883131 / 19909000000000000000) : ℚ) : ℝ) (((6440312857142873729 / 9954500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (122 / 19909),
    (196 / 19909),
    (338 / 19909),
    (622 / 19909),
    (1152 / 19909),
    (2092 / 19909),
    (3554 / 19909),
    (5406 / 19909),
    (7374 / 19909),
    (9358 / 19909)]
def ask : Fin 10 → ℚ := ![
    (126 / 19909),
    (200 / 19909),
    (8 / 463),
    (632 / 19909),
    (1166 / 19909),
    (2114 / 19909),
    (3610 / 19909),
    (5466 / 19909),
    (7434 / 19909),
    (9418 / 19909)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (83 / 20),
    (427 / 100),
    (43 / 10),
    (22 / 5),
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
    (1249999988796826303013690257474700737 / 100550505050504045000000000)]
  mass := ![
    (130092047019281537 / 101010101010100000000),
    (2508174666527343993 / 101010101010100000000),
    (541182915599281901 / 20202020202020000000),
    (2097083797947343629 / 20202020202020000000),
    (11838376278734417847 / 101010101010100000000),
    (1873845845262551461 / 20202020202020000000),
    (1623548746797845703 / 50505050505050000000),
    (48706462403938401393 / 101010101010100000000),
    (11331017295357502681 / 101010101010100000000),
    (135295728902598253 / 101010101010100000000),
    (276510645938933917 / 50505050505050000000),
    (6591174369 / 500000000000000000000),
    (1003506248173 / 5000000000000000000000),
    (957528544879 / 10000000000000000000000),
    (2080361364207 / 10000000000000000000000),
    (5057807479031 / 10000000000000000000000),
    (790384979783 / 1250000000000000000000),
    (1288399650409 / 2000000000000000000000),
    (201549623129 / 156250000000000000000),
    (12551418780451 / 5000000000000000000000),
    (59913226041 / 25000000000000000000),
    (1581262253251 / 1250000000000000000000),
    (198796965569 / 1250000000000000000000),
    (79161092973 / 1000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133 / 100),
    0,
    0,
    (-3 / 10),
    (3 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-37 / 25),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (13010774777339629901240740155027870353 / 20202020202020000000000000000000000000)
  upper := (641103 / 995450)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (43 / 10),
    (22 / 5),
    (223 / 50),
    (4619999999999 / 1000000000000),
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
    (123749998867754794729666558299991917 / 9954500000000000000000000)]
  mass := ![
    (12879112654908872163 / 10000000000000000000000),
    (248309291986207055307 / 10000000000000000000000),
    (562559640765503536089 / 10000000000000000000000),
    (105479932643500663017 / 5000000000000000000000),
    (532422517153074775227 / 10000000000000000000000),
    (1372913409010965772599 / 10000000000000000000000),
    (26654611550553881829 / 400000000000000000000),
    (15358771144712287017 / 400000000000000000000),
    (2408179414586305613319 / 5000000000000000000000),
    (1138513558692164299227 / 10000000000000000000000),
    (27374553947954457783 / 5000000000000000000000),
    (6591174369 / 500000000000000000000),
    (1003506248173 / 5000000000000000000000),
    (957528544879 / 10000000000000000000000),
    (2080361364207 / 10000000000000000000000),
    (5057807479031 / 10000000000000000000000),
    (790384979783 / 1250000000000000000000),
    (1288399650409 / 2000000000000000000000),
    (201549623129 / 156250000000000000000),
    (12551418780451 / 5000000000000000000000),
    (59913226041 / 25000000000000000000),
    (1581262253251 / 1250000000000000000000),
    (198796965569 / 1250000000000000000000),
    (79161092973 / 1000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (14458333333333 / 12500000000000),
    (33333333333333 / 12500000000000),
    (54166666666667 / 50000000000000),
    (-72222222222223 / 50000000000000),
    0,
    (24600000000001 / 100000000000000),
    (2511111111111 / 100000000000000),
    0] ![
    0,
    0,
    0,
    (-23333333333333 / 6250000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-298714707571501015254733984085323217 / 500000000000000000000000000000000000)
  upper := (-148677777777777521 / 248862500000000000)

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
    upper.upper + lower.upper = (11597972222222479 / 248862500000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((588924444444442987 / 995450000000000000), (12880625714285731369 / 19909000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((588924444444442987 / 995450000000000000) : ℚ) : ℝ) (((12880625714285731369 / 19909000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row06.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row06
