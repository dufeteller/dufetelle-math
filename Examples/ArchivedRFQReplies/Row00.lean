import Examples.ArchivedRFQRanking.Row00
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 0. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row00

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget10.chosen strikes bid ask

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
    (47 / 10),
    (24 / 5),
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
    (663199997064794870933519 / 461935483868300)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 10000000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (151324084237059142497 / 5000000000000000000000),
    (80706178259838209331 / 10000000000000000000000),
    (464060524993694703657 / 10000000000000000000000),
    (32786884918031147541 / 1250000000000000000000),
    (322824713039052837327 / 10000000000000000000000),
    (216897854073121437579 / 2500000000000000000000),
    (15334173869358259773 / 400000000000000000000),
    (176544764943252332913 / 1250000000000000000000),
    (292559896191701008827 / 5000000000000000000000),
    (338965948691040479193 / 2000000000000000000000),
    (736443876620461160151 / 5000000000000000000000),
    (1228247150390828373267 / 10000000000000000000000),
    (136191675813383228247 / 10000000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(2376470588235301 / 2000000000000000), 0, Sum.elim ![
    0,
    (1 / 25000000000000),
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
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (469650693562572353846157 / 425000000000000000000000)
  upper := (8763129411764731577 / 7930000000000000000)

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
    (656633660457591507881020232513573729 / 457361865216143187480038300)]
  mass := ![
    (34895331263917971 / 12376237623762500000),
    (3915960477253266123 / 99009900990100000000),
    (139837437578853333 / 9900990099010000000),
    (199767767969649033 / 99009900990100000000),
    (68885437230947601 / 3414134516900000000),
    (1498258259772862797 / 49504950495050000000),
    (799071071879586231 / 99009900990100000000),
    (3196284287515374627 / 99009900990100000000),
    (5393729735182504089 / 99009900990100000000),
    (449477477931957849 / 24752475247525000000),
    (2147503505674469679 / 24752475247525000000),
    (151823503657012473 / 3960396039604000000),
    (1747967969735171613 / 12376237623762500000),
    (2896632635561396127 / 49504950495050000000),
    (156617930088276129 / 792079207920800000),
    (5193961967211864957 / 99009900990100000000),
    (3331127530895655051 / 19801980198020000000),
    (3445993997477683443 / 99009900990100000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-1650470118544504760768984191997799 / 1497480708925000000000000000000000)
  upper := (-8740164705879395421 / 7930000000000000000)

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
    upper.upper + lower.upper = (5741176471334039 / 1982500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((18572849999999987597 / 16851250000000000000), (8763129411764735347 / 7930000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((18572849999999987597 / 16851250000000000000) : ℚ) : ℝ) (((8763129411764735347 / 7930000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (1866543039872648265232974997 / 233300749428432010426849150)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (1022283483687266071 / 25252525252525000000),
    (2853248726355391239 / 101010101010100000000),
    (4585578310213913409 / 101010101010100000000),
    (1120919142496869069 / 20202020202020000000),
    (4687480050441360643 / 50505050505050000000),
    (28124880302649173959 / 101010101010100000000),
    (6827416595207651547 / 50505050505050000000),
    (5247939621689290127 / 50505050505050000000),
    (1630427843632085037 / 20202020202020000000),
    (10049209948716990417 / 101010101010100000000),
    (3733000416982116669 / 101010101010100000000),
    (57166876839 / 2000000000000000000000),
    (1088692728037 / 2500000000000000000000),
    (514501891551 / 2000000000000000000000),
    (2042875157629 / 5000000000000000000000),
    (2925598991173 / 5000000000000000000000),
    (9230769230769 / 10000000000000000000000),
    (15182849936949 / 10000000000000000000000),
    (10643127364439 / 5000000000000000000000),
    (8070617906683 / 5000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (3606557377049 / 5000000000000000000000),
    (264817150063 / 625000000000000000000),
    (1660659805557 / 10000000000000000000000),
    (5825163731 / 2000000000000000000000)]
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
  lower := (29660492057656999324104771294279491 / 26830808080807812500000000000000000)
  upper := (2191582352941181589 / 1982500000000000000)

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
    (1866903494414498265232974997 / 233300749428432010426849150)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (1022283483687266071 / 25252525252525000000),
    (3260855687263159973 / 101010101010100000000),
    (3362757427490607207 / 101010101010100000000),
    (12432012307693006993 / 101010101010100000000),
    (993541967213065077 / 25252525252525000000),
    (3362757427490607207 / 12626262626262500000),
    (489128353089524501 / 2020202020202000000),
    (1732329583857512069 / 101010101010100000000),
    (2006812296093493 / 13207387684375000),
    (5159624780158297137 / 101010101010100000000),
    (57166876839 / 2000000000000000000000),
    (1088692728037 / 2500000000000000000000),
    (514501891551 / 2000000000000000000000),
    (2042875157629 / 5000000000000000000000),
    (2925598991173 / 5000000000000000000000),
    (9230769230769 / 10000000000000000000000),
    (15182849936949 / 10000000000000000000000),
    (10643127364439 / 5000000000000000000000),
    (8070617906683 / 5000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (3606557377049 / 5000000000000000000000),
    (264817150063 / 625000000000000000000),
    (1660659805557 / 10000000000000000000000),
    (5825163731 / 2000000000000000000000)]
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
  lower := (-29546489485778028842173521294279491 / 26830808080807812500000000000000000)
  upper := (-109157941176470409 / 99125000000000000)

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
    upper.upper + lower.upper = (8423529411773409 / 1982500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((713724999999999497 / 648125000000000000), (2191582352941181139 / 1982500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((713724999999999497 / 648125000000000000) : ℚ) : ℝ) (((2191582352941181139 / 1982500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget2.chosen strikes bid ask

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
    (915021218549580173965393476 / 114340466304035796870009575)]
  mass := ![
    (143423012901413421 / 49504950495050000000),
    (978349838005610433 / 99009900990100000000),
    (1211924459016398853 / 19801980198020000000),
    (4028649987389737347 / 49504950495050000000),
    (1098722723833564731 / 49504950495050000000),
    (18578402421185280861 / 99009900990100000000),
    (5060783455234739199 / 99009900990100000000),
    (18145572257250216207 / 49504950495050000000),
    (15378372488021224077 / 99009900990100000000),
    (1530408384930569463 / 24752475247525000000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (2042875157629 / 4999999999999950000000),
    (327868852459 / 833333333333325000000),
    (51113913409 / 133333333333332000000),
    (1828499369483 / 2499999999999975000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (3228247162673 / 1999999999999980000000),
    (3934426229509 / 4999999999999950000000),
    (327868852459 / 454545454545450000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (4696976633289050978490050818009323 / 4250425042504250425042504250000000)
  upper := (2190782352941186657 / 1982500000000000000)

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
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (3696151718945607 / 461935483868300)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (828278247485904311 / 101010101010100000000),
    (6521711374527330047 / 101010101010100000000),
    (7082170945775259531 / 101010101010100000000),
    (2318264590163818513 / 50505050505050000000),
    (16100474955862925599 / 101010101010100000000),
    (2700396116015230489 / 50505050505050000000),
    (45499127011349129377 / 101010101010100000000),
    (1885182194199693021 / 101010101010100000000),
    (3766543073139619397 / 50505050505050000000),
    (5230106817150446457 / 101010101010100000000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (2042875157629 / 4999999999999950000000),
    (327868852459 / 833333333333325000000),
    (51113913409 / 133333333333332000000),
    (1828499369483 / 2499999999999975000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (3228247162673 / 1999999999999980000000),
    (3934426229509 / 4999999999999950000000),
    (327868852459 / 454545454545450000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (-2365757193657104020979 / 2146464646464625000000)
  upper := (-1160803124999999109 / 1053203125000000000)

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
    upper.upper + lower.upper = (97600000000201681 / 33702500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((8740164705882023263 / 7930000000000000000), (438156470588236463 / 396500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((8740164705882023263 / 7930000000000000000) : ℚ) : ℝ) (((438156470588236463 / 396500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget10.chosen strikes bid ask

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
    (47 / 10),
    (24 / 5),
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
    (663199997064794870933519 / 461935483868300)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 10000000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (151324084237059142497 / 5000000000000000000000),
    (80706178259838209331 / 10000000000000000000000),
    (464060524993694703657 / 10000000000000000000000),
    (32786884918031147541 / 1250000000000000000000),
    (322824713039052837327 / 10000000000000000000000),
    (216897854073121437579 / 2500000000000000000000),
    (15334173869358259773 / 400000000000000000000),
    (176544764943252332913 / 1250000000000000000000),
    (292559896191701008827 / 5000000000000000000000),
    (338965948691040479193 / 2000000000000000000000),
    (736443876620461160151 / 5000000000000000000000),
    (1228247150390828373267 / 10000000000000000000000),
    (136191675813383228247 / 10000000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(2376470588235301 / 2000000000000000), 0, Sum.elim ![
    0,
    (1 / 25000000000000),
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
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (469650693562572353846157 / 425000000000000000000000)
  upper := (8763129411764731577 / 7930000000000000000)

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
    (656633660457591507881020232513573729 / 457361865216143187480038300)]
  mass := ![
    (34895331263917971 / 12376237623762500000),
    (3915960477253266123 / 99009900990100000000),
    (139837437578853333 / 9900990099010000000),
    (199767767969649033 / 99009900990100000000),
    (68885437230947601 / 3414134516900000000),
    (1498258259772862797 / 49504950495050000000),
    (799071071879586231 / 99009900990100000000),
    (3196284287515374627 / 99009900990100000000),
    (5393729735182504089 / 99009900990100000000),
    (449477477931957849 / 24752475247525000000),
    (2147503505674469679 / 24752475247525000000),
    (151823503657012473 / 3960396039604000000),
    (1747967969735171613 / 12376237623762500000),
    (2896632635561396127 / 49504950495050000000),
    (156617930088276129 / 792079207920800000),
    (5193961967211864957 / 99009900990100000000),
    (3331127530895655051 / 19801980198020000000),
    (3445993997477683443 / 99009900990100000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-1650470118544504760768984191997799 / 1497480708925000000000000000000000)
  upper := (-8740164705879395421 / 7930000000000000000)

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
    upper.upper + lower.upper = (5741176471334039 / 1982500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((4643212499999998187 / 4212812500000000000), (2190782352941181477 / 1982500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4643212499999998187 / 4212812500000000000) : ℚ) : ℝ) (((2190782352941181477 / 1982500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (1866543039872648265232974997 / 233300749428432010426849150)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (1022283483687266071 / 25252525252525000000),
    (2853248726355391239 / 101010101010100000000),
    (4585578310213913409 / 101010101010100000000),
    (1120919142496869069 / 20202020202020000000),
    (4687480050441360643 / 50505050505050000000),
    (28124880302649173959 / 101010101010100000000),
    (6827416595207651547 / 50505050505050000000),
    (5247939621689290127 / 50505050505050000000),
    (1630427843632085037 / 20202020202020000000),
    (10049209948716990417 / 101010101010100000000),
    (3733000416982116669 / 101010101010100000000),
    (57166876839 / 2000000000000000000000),
    (1088692728037 / 2500000000000000000000),
    (514501891551 / 2000000000000000000000),
    (2042875157629 / 5000000000000000000000),
    (2925598991173 / 5000000000000000000000),
    (9230769230769 / 10000000000000000000000),
    (15182849936949 / 10000000000000000000000),
    (10643127364439 / 5000000000000000000000),
    (8070617906683 / 5000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (3606557377049 / 5000000000000000000000),
    (264817150063 / 625000000000000000000),
    (1660659805557 / 10000000000000000000000),
    (5825163731 / 2000000000000000000000)]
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
  lower := (29660492057656999324104771294279491 / 26830808080807812500000000000000000)
  upper := (2191582352941181589 / 1982500000000000000)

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
    (1866903494414498265232974997 / 233300749428432010426849150)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (1022283483687266071 / 25252525252525000000),
    (3260855687263159973 / 101010101010100000000),
    (3362757427490607207 / 101010101010100000000),
    (12432012307693006993 / 101010101010100000000),
    (993541967213065077 / 25252525252525000000),
    (3362757427490607207 / 12626262626262500000),
    (489128353089524501 / 2020202020202000000),
    (1732329583857512069 / 101010101010100000000),
    (2006812296093493 / 13207387684375000),
    (5159624780158297137 / 101010101010100000000),
    (57166876839 / 2000000000000000000000),
    (1088692728037 / 2500000000000000000000),
    (514501891551 / 2000000000000000000000),
    (2042875157629 / 5000000000000000000000),
    (2925598991173 / 5000000000000000000000),
    (9230769230769 / 10000000000000000000000),
    (15182849936949 / 10000000000000000000000),
    (10643127364439 / 5000000000000000000000),
    (8070617906683 / 5000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (3606557377049 / 5000000000000000000000),
    (264817150063 / 625000000000000000000),
    (1660659805557 / 10000000000000000000000),
    (5825163731 / 2000000000000000000000)]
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
  lower := (-29546489485778028842173521294279491 / 26830808080807812500000000000000000)
  upper := (-109157941176470409 / 99125000000000000)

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
    upper.upper + lower.upper = (8423529411773409 / 1982500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((356862499999999859 / 324062500000000000), (2191582352941181139 / 1982500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((356862499999999859 / 324062500000000000) : ℚ) : ℝ) (((2191582352941181139 / 1982500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget2.chosen strikes bid ask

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
    (915021218549580173965393476 / 114340466304035796870009575)]
  mass := ![
    (143423012901413421 / 49504950495050000000),
    (978349838005610433 / 99009900990100000000),
    (1211924459016398853 / 19801980198020000000),
    (4028649987389737347 / 49504950495050000000),
    (1098722723833564731 / 49504950495050000000),
    (18578402421185280861 / 99009900990100000000),
    (5060783455234739199 / 99009900990100000000),
    (18145572257250216207 / 49504950495050000000),
    (15378372488021224077 / 99009900990100000000),
    (1530408384930569463 / 24752475247525000000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (2042875157629 / 4999999999999950000000),
    (327868852459 / 833333333333325000000),
    (51113913409 / 133333333333332000000),
    (1828499369483 / 2499999999999975000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (3228247162673 / 1999999999999980000000),
    (3934426229509 / 4999999999999950000000),
    (327868852459 / 454545454545450000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (4696976633289050978490050818009323 / 4250425042504250425042504250000000)
  upper := (2190782352941186657 / 1982500000000000000)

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
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (3696151718945607 / 461935483868300)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (828278247485904311 / 101010101010100000000),
    (6521711374527330047 / 101010101010100000000),
    (7082170945775259531 / 101010101010100000000),
    (2318264590163818513 / 50505050505050000000),
    (16100474955862925599 / 101010101010100000000),
    (2700396116015230489 / 50505050505050000000),
    (45499127011349129377 / 101010101010100000000),
    (1885182194199693021 / 101010101010100000000),
    (3766543073139619397 / 50505050505050000000),
    (5230106817150446457 / 101010101010100000000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (2042875157629 / 4999999999999950000000),
    (327868852459 / 833333333333325000000),
    (51113913409 / 133333333333332000000),
    (1828499369483 / 2499999999999975000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (3228247162673 / 1999999999999980000000),
    (3934426229509 / 4999999999999950000000),
    (327868852459 / 454545454545450000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (-2365757193657104020979 / 2146464646464625000000)
  upper := (-1160803124999999109 / 1053203125000000000)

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
    upper.upper + lower.upper = (97600000000201681 / 33702500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((874016470588233229 / 793000000000000000), (2190782352941183413 / 1982500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((874016470588233229 / 793000000000000000) : ℚ) : ℝ) (((2190782352941183413 / 1982500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget10.chosen strikes bid ask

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
    (184827938346790306516129053371 / 23096774193414538064516131700)]
  mass := ![
    (14485724303042755521 / 4999999999999900000000),
    (6684127071258728619 / 199999999999996000000),
    (201765445649445523329 / 9999999999999800000000),
    (2882363509276364619 / 357142857142850000000),
    (2882363509276364619 / 357142857142850000000),
    (363177802168921941993 / 9999999999999800000000),
    (80706178259838209331 / 9999999999999800000000),
    (464060524993694703657 / 9999999999999800000000),
    (32786884918031147541 / 1249999999999975000000),
    (26481714741482849937 / 2499999999999950000000),
    (216897854073121437579 / 1999999999999960000000),
    (605296336948336569987 / 9999999999999800000000),
    (176544764943252332913 / 2499999999999950000000),
    (2277067172329328049 / 14285714285714000000),
    (48423706955862925599 / 1999999999999960000000),
    (18519185547108142677 / 71428571428570000000),
    (433795708146342875157 / 9999999999999800000000),
    (218915508529544892813 / 9999999999999800000000),
    (520050436161395586381 / 9999999999999800000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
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
  lower := (44050970994768792326609018749054224453 / 40999999999999180000000000000000000000)
  upper := (4260051219512198789 / 3965000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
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
    (3674769745332999016672001729 / 457361865216143187480038300)]
  mass := ![
    (143423012901413421 / 49504950495050000000),
    (66179475953056719 / 1980198019802000000),
    (68885437230947601 / 3414134516900000000),
    (199767767969649033 / 24752475247525000000),
    (1598142143758182363 / 99009900990100000000),
    (68885437230947601 / 3414134516900000000),
    (1598142143758182363 / 99009900990100000000),
    (4594658663303907957 / 99009900990100000000),
    (139837437578853333 / 9900990099010000000),
    (1872822824716326021 / 49504950495050000000),
    (4619629634299742799 / 49504950495050000000),
    (206656311692842803 / 3414134516900000000),
    (1747967969735171613 / 24752475247525000000),
    (157816536696092043 / 990099009901000000),
    (479442643127355699 / 19801980198020000000),
    (1283507909205514839 / 4950495049505000000),
    (4295007011349929457 / 99009900990100000000),
    (2167480282470741513 / 99009900990100000000),
    (257450710971037419 / 4950495049505000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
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
  lower := (-863411783861528167705068923276690847 / 811881188118820000000000000000000000)
  upper := (-8433321951219496087 / 7930000000000000000)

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
    upper.upper + lower.upper = (86780487804901491 / 7930000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((4203727642276247743 / 3965000000000000000), (534181402439024393 / 495625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4203727642276247743 / 3965000000000000000) : ℚ) : ℝ) (((534181402439024393 / 495625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (3695289966953537 / 461935483868300)]
  mass := ![
    (14485724303042755521 / 4999999999999900000000),
    (101206064885039341029 / 2499999999999950000000),
    (282471623909183732661 / 4999999999999900000000),
    (17150062880199369483 / 499999999999990000000),
    (26481714741482849937 / 2499999999999950000000),
    (110970995107190037831 / 1999999999999960000000),
    (216897854073121437579 / 1999999999999960000000),
    (958385866834841235813 / 9999999999999800000000),
    (4338839805287501513241 / 9999999999999800000000),
    (161576290944137074401 / 999999999999980000000),
    (57166876839 / 1999999999999960000000),
    (1088692728037 / 2499999999999950000000),
    (514501891551 / 1999999999999960000000),
    (2042875157629 / 4999999999999900000000),
    (2925598991173 / 4999999999999900000000),
    (6355611601513 / 9999999999999800000000),
    (5750315258511 / 9999999999999800000000),
    (12307692307693 / 9999999999999800000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (1101274274869221208165203 / 1024999999999979500000000)
  upper := (852010243902439577 / 793000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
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
    (4638716113495882777774519222285699999693 / 577419354835375000000000000000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (101206064885039341029 / 2500000000000000000000),
    (645649426078205674653 / 10000000000000000000000),
    (98360654754093442623 / 10000000000000000000000),
    (61002521458074779319 / 625000000000000000000),
    (466582593064274022699 / 5000000000000000000000),
    (958385866834841235813 / 10000000000000000000000),
    (4338839805287501513241 / 10000000000000000000000),
    (161576290944137074401 / 1000000000000000000000),
    (57166876839 / 1999999999999960000000),
    (1088692728037 / 2499999999999950000000),
    (514501891551 / 1999999999999960000000),
    (2042875157629 / 4999999999999900000000),
    (2925598991173 / 4999999999999900000000),
    (6355611601513 / 9999999999999800000000),
    (5750315258511 / 9999999999999800000000),
    (12307692307693 / 9999999999999800000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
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
  lower := (-218011475425029527116017505576981967181 / 204999999999995900000000000000000000000)
  upper := (-8433321951219496087 / 7930000000000000000)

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
    upper.upper + lower.upper = (86780487804899683 / 7930000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((420372764227642011 / 396500000000000000), (534181402439024393 / 495625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((420372764227642011 / 396500000000000000) : ℚ) : ℝ) (((534181402439024393 / 495625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget2.chosen strikes bid ask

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
    (19 / 4),
    (24 / 5),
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
    (3694010618964639 / 461935483868300)]
  mass := ![
    (35600287451067829 / 12626262626262500000),
    (4708382971513139511 / 101010101010100000000),
    (154890645145032927 / 4040404040404000000),
    (331180655737688359 / 25252525252525000000),
    (1630427843632085037 / 50505050505050000000),
    (993541967213065077 / 25252525252525000000),
    (2802297856242677723 / 101010101010100000000),
    (2190887414880014521 / 20202020202020000000),
    (11005387944514806323 / 50505050505050000000),
    (7235023556115420281 / 50505050505050000000),
    (21501267187893386577 / 101010101010100000000),
    (234374002521916517 / 50505050505050000000),
    (711083081021492351 / 6313131313131250000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (32672245787 / 113636363636362500000),
    (484237074401 / 1999999999999980000000),
    (4640605296343 / 9999999999999900000000),
    (6355611601513 / 9999999999999900000000),
    (1916771752837 / 3333333333333300000000),
    (12307692307693 / 9999999999999900000000),
    (10643127364439 / 4999999999999950000000),
    (17845032927 / 8888888888888800000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (4405097099476935232660759 / 4099999999999959000000000)
  upper := (852010243902439577 / 793000000000000000)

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
    (19 / 4),
    (24 / 5),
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
    (9270942717052247633476086428010699999693 / 1154838709670726903225806585000000000000)]
  mass := ![
    (503489779665102153 / 178571428571425000000),
    (466129914179800811589 / 9999999999999800000000),
    (30264816847451828499 / 9999999999999800000000),
    (403530891298791046659 / 9999999999999800000000),
    (201765445649445523329 / 4999999999999900000000),
    (332912985321570113493 / 9999999999999800000000),
    (489281205699887894073 / 9999999999999800000000),
    (466582593064274022699 / 4999999999999900000000),
    (1089533406506965825977 / 4999999999999900000000),
    (716267332055426607819 / 4999999999999900000000),
    (2128625451601445271123 / 9999999999999800000000),
    (9281210499887894073 / 1999999999999960000000),
    (32181588581084110971 / 285714285714280000000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (32672245787 / 113636363636362500000),
    (484237074401 / 1999999999999980000000),
    (4640605296343 / 9999999999999900000000),
    (6355611601513 / 9999999999999900000000),
    (1916771752837 / 3333333333333300000000),
    (12307692307693 / 9999999999999900000000),
    (10643127364439 / 4999999999999950000000),
    (17845032927 / 8888888888888800000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (-7786124122322432222527303448921860927 / 7321428571428351785714285715750000000)
  upper := (-8433321951219496087 / 7930000000000000000)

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
    upper.upper + lower.upper = (86780487804899683 / 7930000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((4203727642276247743 / 3965000000000000000), (534181402439024393 / 495625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4203727642276247743 / 3965000000000000000) : ℚ) : ℝ) (((534181402439024393 / 495625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget10.chosen strikes bid ask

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
    (184827938346790306516129053371 / 23096774193414538064516131700)]
  mass := ![
    (14485724303042755521 / 4999999999999900000000),
    (6684127071258728619 / 199999999999996000000),
    (201765445649445523329 / 9999999999999800000000),
    (2882363509276364619 / 357142857142850000000),
    (2882363509276364619 / 357142857142850000000),
    (363177802168921941993 / 9999999999999800000000),
    (80706178259838209331 / 9999999999999800000000),
    (464060524993694703657 / 9999999999999800000000),
    (32786884918031147541 / 1249999999999975000000),
    (26481714741482849937 / 2499999999999950000000),
    (216897854073121437579 / 1999999999999960000000),
    (605296336948336569987 / 9999999999999800000000),
    (176544764943252332913 / 2499999999999950000000),
    (2277067172329328049 / 14285714285714000000),
    (48423706955862925599 / 1999999999999960000000),
    (18519185547108142677 / 71428571428570000000),
    (433795708146342875157 / 9999999999999800000000),
    (218915508529544892813 / 9999999999999800000000),
    (520050436161395586381 / 9999999999999800000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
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
  lower := (44050970994768792326609018749054224453 / 40999999999999180000000000000000000000)
  upper := (4260051219512198789 / 3965000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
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
    (3674769745332999016672001729 / 457361865216143187480038300)]
  mass := ![
    (143423012901413421 / 49504950495050000000),
    (66179475953056719 / 1980198019802000000),
    (68885437230947601 / 3414134516900000000),
    (199767767969649033 / 24752475247525000000),
    (1598142143758182363 / 99009900990100000000),
    (68885437230947601 / 3414134516900000000),
    (1598142143758182363 / 99009900990100000000),
    (4594658663303907957 / 99009900990100000000),
    (139837437578853333 / 9900990099010000000),
    (1872822824716326021 / 49504950495050000000),
    (4619629634299742799 / 49504950495050000000),
    (206656311692842803 / 3414134516900000000),
    (1747967969735171613 / 24752475247525000000),
    (157816536696092043 / 990099009901000000),
    (479442643127355699 / 19801980198020000000),
    (1283507909205514839 / 4950495049505000000),
    (4295007011349929457 / 99009900990100000000),
    (2167480282470741513 / 99009900990100000000),
    (257450710971037419 / 4950495049505000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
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
  lower := (-863411783861528167705068923276690847 / 811881188118820000000000000000000000)
  upper := (-8433321951219496087 / 7930000000000000000)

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
    upper.upper + lower.upper = (86780487804901491 / 7930000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((4203727642276247743 / 3965000000000000000), (534181402439024393 / 495625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4203727642276247743 / 3965000000000000000) : ℚ) : ℝ) (((534181402439024393 / 495625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (3695289966953537 / 461935483868300)]
  mass := ![
    (14485724303042755521 / 4999999999999900000000),
    (101206064885039341029 / 2499999999999950000000),
    (282471623909183732661 / 4999999999999900000000),
    (17150062880199369483 / 499999999999990000000),
    (26481714741482849937 / 2499999999999950000000),
    (110970995107190037831 / 1999999999999960000000),
    (216897854073121437579 / 1999999999999960000000),
    (958385866834841235813 / 9999999999999800000000),
    (4338839805287501513241 / 9999999999999800000000),
    (161576290944137074401 / 999999999999980000000),
    (57166876839 / 1999999999999960000000),
    (1088692728037 / 2499999999999950000000),
    (514501891551 / 1999999999999960000000),
    (2042875157629 / 4999999999999900000000),
    (2925598991173 / 4999999999999900000000),
    (6355611601513 / 9999999999999800000000),
    (5750315258511 / 9999999999999800000000),
    (12307692307693 / 9999999999999800000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (1101274274869221208165203 / 1024999999999979500000000)
  upper := (852010243902439577 / 793000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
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
    (4638716113495882777774519222285699999693 / 577419354835375000000000000000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (101206064885039341029 / 2500000000000000000000),
    (645649426078205674653 / 10000000000000000000000),
    (98360654754093442623 / 10000000000000000000000),
    (61002521458074779319 / 625000000000000000000),
    (466582593064274022699 / 5000000000000000000000),
    (958385866834841235813 / 10000000000000000000000),
    (4338839805287501513241 / 10000000000000000000000),
    (161576290944137074401 / 1000000000000000000000),
    (57166876839 / 1999999999999960000000),
    (1088692728037 / 2499999999999950000000),
    (514501891551 / 1999999999999960000000),
    (2042875157629 / 4999999999999900000000),
    (2925598991173 / 4999999999999900000000),
    (6355611601513 / 9999999999999800000000),
    (5750315258511 / 9999999999999800000000),
    (12307692307693 / 9999999999999800000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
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
  lower := (-218011475425029527116017505576981967181 / 204999999999995900000000000000000000000)
  upper := (-8433321951219496087 / 7930000000000000000)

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
    upper.upper + lower.upper = (86780487804899683 / 7930000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((420372764227642011 / 396500000000000000), (534181402439024393 / 495625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((420372764227642011 / 396500000000000000) : ℚ) : ℝ) (((534181402439024393 / 495625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget2.chosen strikes bid ask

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
    (19 / 4),
    (24 / 5),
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
    (3694010618964639 / 461935483868300)]
  mass := ![
    (35600287451067829 / 12626262626262500000),
    (4708382971513139511 / 101010101010100000000),
    (154890645145032927 / 4040404040404000000),
    (331180655737688359 / 25252525252525000000),
    (1630427843632085037 / 50505050505050000000),
    (993541967213065077 / 25252525252525000000),
    (2802297856242677723 / 101010101010100000000),
    (2190887414880014521 / 20202020202020000000),
    (11005387944514806323 / 50505050505050000000),
    (7235023556115420281 / 50505050505050000000),
    (21501267187893386577 / 101010101010100000000),
    (234374002521916517 / 50505050505050000000),
    (711083081021492351 / 6313131313131250000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (32672245787 / 113636363636362500000),
    (484237074401 / 1999999999999980000000),
    (4640605296343 / 9999999999999900000000),
    (6355611601513 / 9999999999999900000000),
    (1916771752837 / 3333333333333300000000),
    (12307692307693 / 9999999999999900000000),
    (10643127364439 / 4999999999999950000000),
    (17845032927 / 8888888888888800000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (4405097099476935232660759 / 4099999999999959000000000)
  upper := (852010243902439577 / 793000000000000000)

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
    (19 / 4),
    (24 / 5),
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
    (9270942717052247633476086428010699999693 / 1154838709670726903225806585000000000000)]
  mass := ![
    (503489779665102153 / 178571428571425000000),
    (466129914179800811589 / 9999999999999800000000),
    (30264816847451828499 / 9999999999999800000000),
    (403530891298791046659 / 9999999999999800000000),
    (201765445649445523329 / 4999999999999900000000),
    (332912985321570113493 / 9999999999999800000000),
    (489281205699887894073 / 9999999999999800000000),
    (466582593064274022699 / 4999999999999900000000),
    (1089533406506965825977 / 4999999999999900000000),
    (716267332055426607819 / 4999999999999900000000),
    (2128625451601445271123 / 9999999999999800000000),
    (9281210499887894073 / 1999999999999960000000),
    (32181588581084110971 / 285714285714280000000),
    (19055625613 / 666666666666660000000),
    (1088692728037 / 2499999999999975000000),
    (57166876839 / 222222222222220000000),
    (32672245787 / 113636363636362500000),
    (484237074401 / 1999999999999980000000),
    (4640605296343 / 9999999999999900000000),
    (6355611601513 / 9999999999999900000000),
    (1916771752837 / 3333333333333300000000),
    (12307692307693 / 9999999999999900000000),
    (10643127364439 / 4999999999999950000000),
    (17845032927 / 8888888888888800000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (-7786124122322432222527303448921860927 / 7321428571428351785714285715750000000)
  upper := (-8433321951219496087 / 7930000000000000000)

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
    upper.upper + lower.upper = (86780487804899683 / 7930000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((4203727642276247743 / 3965000000000000000), (534181402439024393 / 495625000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4203727642276247743 / 3965000000000000000) : ℚ) : ℝ) (((534181402439024393 / 495625000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget10.chosen strikes bid ask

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
    (83 / 20),
    (423 / 100),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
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
    (3703684101479499725582885729 / 457361865216143187480038300)]
  mass := ![
    (143423012901413421 / 49504950495050000000),
    (66179475953056719 / 1980198019802000000),
    (68885437230947601 / 3414134516900000000),
    (199767767969649033 / 99009900990100000000),
    (2796748751576076561 / 99009900990100000000),
    (1398374375787543231 / 99009900990100000000),
    (1598142143758182363 / 99009900990100000000),
    (68885437230947601 / 853533629225000000),
    (599303303908947099 / 99009900990100000000),
    (449477477931957849 / 24752475247525000000),
    (2147503505674469679 / 24752475247525000000),
    (151823503657012473 / 3960396039604000000),
    (1747967969735171613 / 12376237623762500000),
    (2896632635561396127 / 49504950495050000000),
    (108272569553907957 / 386757425742578125),
    (36164854546272243 / 3414134516900000000),
    (13044835248425903637 / 99009900990100000000),
    (382680130516763013 / 12376237623762500000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (21080493872922770029846133619667137 / 247524752475250000000000000000000000)
  upper := (675360000000010853 / 7930000000000000000)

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
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (19 / 4),
    (24 / 5),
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
    (185494825254410873557142593 / 23096774193415000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 10000000000000000000000),
    (282471623909183732661 / 10000000000000000000000),
    (141235811954541866331 / 10000000000000000000000),
    (161412356519576418663 / 10000000000000000000000),
    (850297235236927562601 / 10000000000000000000000),
    (19888308214016915871 / 1000000000000000000000),
    (216897854073121437579 / 2500000000000000000000),
    (15334173869358259773 / 400000000000000000000),
    (176544764943252332913 / 1250000000000000000000),
    (292559896191701008827 / 5000000000000000000000),
    (1715006288020236948297 / 10000000000000000000000),
    (822194191021358007567 / 5000000000000000000000),
    (9281210499887894073 / 2000000000000000000000),
    (225271120067588776797 / 2000000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-137142857142859 / 50000000000000),
    (171428571428573 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (20571428571429 / 20000000000000),
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2585480107695920658441 / 62500000000000000000000)
  upper := (-328045714285711283 / 7930000000000000000)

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
    upper.upper + lower.upper = (34731428571429957 / 793000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((19822417582417271 / 610000000000000000), (28320000000000069 / 305000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((19822417582417271 / 610000000000000000) : ℚ) : ℝ) (((28320000000000069 / 305000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (939537566152833117619736952380957142789 / 115483870967075000000000000000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (2926245646037543247 / 78125000000000000000),
    (60529633694803656999 / 10000000000000000000000),
    (292559896191701008827 / 5000000000000000000000),
    (20176544564934552333 / 5000000000000000000000),
    (879120870329691208791 / 10000000000000000000000),
    (665465675204443181409 / 5000000000000000000000),
    (412718424984715708881 / 2500000000000000000000),
    (193838945998910520627 / 500000000000000000000),
    (609583852668461412357 / 10000000000000000000000),
    (563177800168921941993 / 10000000000000000000000),
    (19055625613 / 666666666666660000000),
    (17501624059 / 45454545454545000000),
    (201765447667 / 1999999999999980000000),
    (517023959647 / 2499999999999975000000),
    (2042875157629 / 4999999999999950000000),
    (2925598991173 / 4999999999999950000000),
    (1025641025641 / 1111111111111100000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (10037831021437 / 4999999999999950000000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (773770488635544733922059344349180327 / 8333333333333250000000000000000000000)
  upper := (28320000000000069 / 305000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (185585988225210599842857273 / 23096774193415000000000000)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (29558036828662053 / 789141414141406250),
    (611410441361653101 / 101010101010100000000),
    (2955150466582838473 / 50505050505050000000),
    (203803480453884367 / 50505050505050000000),
    (9753452278868506539 / 101010101010100000000),
    (12082634912627185019 / 101010101010100000000),
    (3420986993334574169 / 101010101010100000000),
    (11849716649253337373 / 101010101010100000000),
    (20525921960006434913 / 50505050505050000000),
    (6157412653216781943 / 101010101010100000000),
    (5688664648170928707 / 101010101010100000000),
    (19055625613 / 666666666666660000000),
    (17501624059 / 45454545454545000000),
    (201765447667 / 1999999999999980000000),
    (517023959647 / 2499999999999975000000),
    (2042875157629 / 4999999999999950000000),
    (2925598991173 / 4999999999999950000000),
    (1025641025641 / 1111111111111100000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (10037831021437 / 4999999999999950000000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (-541596112533233691227 / 16666666666666500000000)
  upper := (-19822417582417271 / 610000000000000000)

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
    upper.upper + lower.upper = (36817582417582867 / 610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((19822417582417271 / 610000000000000000), (28320000000000069 / 305000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((19822417582417271 / 610000000000000000) : ℚ) : ℝ) (((28320000000000069 / 305000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget2.chosen strikes bid ask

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
    (331599998562584181262216837070069915026919047487 / 230967741934150000000000000000000000000)]
  mass := ![
    (3524428457655715071 / 1250000000000000000000),
    (435865097332448983089 / 10000000000000000000000),
    (60529633694803656999 / 10000000000000000000000),
    (60529633694803656999 / 10000000000000000000000),
    (282471623909183732661 / 10000000000000000000000),
    (110970995107190037831 / 5000000000000000000000),
    (879120870329691208791 / 10000000000000000000000),
    (1490181934296480508017 / 10000000000000000000000),
    (1358914296144956902659 / 10000000000000000000000),
    (801897547976924440041 / 2000000000000000000000),
    (1027742738776872509457 / 10000000000000000000000),
    (145018914060510844893 / 10000000000000000000000),
    (57166876839 / 1999999999999960000000),
    (192517864649 / 499999999999990000000),
    (28823635381 / 285714285714280000000),
    (327868852459 / 2499999999999950000000),
    (1513240857503 / 9999999999999800000000),
    (3329129886507 / 9999999999999800000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (3795712484237 / 2499999999999950000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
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
  lower := (145081966619165061790691004093442623 / 1562499999999968750000000000000000000)
  upper := (28320000000000069 / 305000000000000000)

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
    (33159999853840775626588699842857273 / 23096774193415000000000000)]
  mass := ![
    (503489779665102153 / 178571428571425000000),
    (435865097332448983089 / 9999999999999800000000),
    (8647090527829093857 / 1428571428571400000000),
    (8647090527829093857 / 1428571428571400000000),
    (282471623909183732661 / 9999999999999800000000),
    (110970995107190037831 / 4999999999999900000000),
    (965591775607982147361 / 9999999999999800000000),
    (1196180856350091316881 / 9999999999999800000000),
    (338677712340122842731 / 9999999999999800000000),
    (1173121948276080399927 / 9999999999999800000000),
    (2032066274040637056387 / 4999999999999900000000),
    (1027742738776872509457 / 9999999999999800000000),
    (20716987722930120699 / 1428571428571400000000),
    (57166876839 / 1999999999999960000000),
    (192517864649 / 499999999999990000000),
    (28823635381 / 285714285714280000000),
    (327868852459 / 2499999999999950000000),
    (1513240857503 / 9999999999999800000000),
    (3329129886507 / 9999999999999800000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (3795712484237 / 2499999999999950000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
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
  lower := (-4061970843999252684201 / 124999999999997500000000)
  upper := (-19822417582417271 / 610000000000000000)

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
    upper.upper + lower.upper = (36817582417582867 / 610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((19822417582417271 / 610000000000000000), (28320000000000069 / 305000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((19822417582417271 / 610000000000000000) : ℚ) : ℝ) (((28320000000000069 / 305000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget10.chosen strikes bid ask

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
    (83 / 20),
    (423 / 100),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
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
    (3703684101479499725582885729 / 457361865216143187480038300)]
  mass := ![
    (143423012901413421 / 49504950495050000000),
    (66179475953056719 / 1980198019802000000),
    (68885437230947601 / 3414134516900000000),
    (199767767969649033 / 99009900990100000000),
    (2796748751576076561 / 99009900990100000000),
    (1398374375787543231 / 99009900990100000000),
    (1598142143758182363 / 99009900990100000000),
    (68885437230947601 / 853533629225000000),
    (599303303908947099 / 99009900990100000000),
    (449477477931957849 / 24752475247525000000),
    (2147503505674469679 / 24752475247525000000),
    (151823503657012473 / 3960396039604000000),
    (1747967969735171613 / 12376237623762500000),
    (2896632635561396127 / 49504950495050000000),
    (108272569553907957 / 386757425742578125),
    (36164854546272243 / 3414134516900000000),
    (13044835248425903637 / 99009900990100000000),
    (382680130516763013 / 12376237623762500000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (21080493872922770029846133619667137 / 247524752475250000000000000000000000)
  upper := (675360000000010853 / 7930000000000000000)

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
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (19 / 4),
    (24 / 5),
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
    (185494825254410873557142593 / 23096774193415000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 10000000000000000000000),
    (282471623909183732661 / 10000000000000000000000),
    (141235811954541866331 / 10000000000000000000000),
    (161412356519576418663 / 10000000000000000000000),
    (850297235236927562601 / 10000000000000000000000),
    (19888308214016915871 / 1000000000000000000000),
    (216897854073121437579 / 2500000000000000000000),
    (15334173869358259773 / 400000000000000000000),
    (176544764943252332913 / 1250000000000000000000),
    (292559896191701008827 / 5000000000000000000000),
    (1715006288020236948297 / 10000000000000000000000),
    (822194191021358007567 / 5000000000000000000000),
    (9281210499887894073 / 2000000000000000000000),
    (225271120067588776797 / 2000000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-137142857142859 / 50000000000000),
    (171428571428573 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (20571428571429 / 20000000000000),
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2585480107695920658441 / 62500000000000000000000)
  upper := (-328045714285711283 / 7930000000000000000)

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
    upper.upper + lower.upper = (34731428571429957 / 793000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((19822417582417271 / 610000000000000000), (28320000000000069 / 305000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((19822417582417271 / 610000000000000000) : ℚ) : ℝ) (((28320000000000069 / 305000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (939537566152833117619736952380957142789 / 115483870967075000000000000000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (2926245646037543247 / 78125000000000000000),
    (60529633694803656999 / 10000000000000000000000),
    (292559896191701008827 / 5000000000000000000000),
    (20176544564934552333 / 5000000000000000000000),
    (879120870329691208791 / 10000000000000000000000),
    (665465675204443181409 / 5000000000000000000000),
    (412718424984715708881 / 2500000000000000000000),
    (193838945998910520627 / 500000000000000000000),
    (609583852668461412357 / 10000000000000000000000),
    (563177800168921941993 / 10000000000000000000000),
    (19055625613 / 666666666666660000000),
    (17501624059 / 45454545454545000000),
    (201765447667 / 1999999999999980000000),
    (517023959647 / 2499999999999975000000),
    (2042875157629 / 4999999999999950000000),
    (2925598991173 / 4999999999999950000000),
    (1025641025641 / 1111111111111100000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (10037831021437 / 4999999999999950000000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (773770488635544733922059344349180327 / 8333333333333250000000000000000000000)
  upper := (28320000000000069 / 305000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (185585988225210599842857273 / 23096774193415000000000000)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (29558036828662053 / 789141414141406250),
    (611410441361653101 / 101010101010100000000),
    (2955150466582838473 / 50505050505050000000),
    (203803480453884367 / 50505050505050000000),
    (9753452278868506539 / 101010101010100000000),
    (12082634912627185019 / 101010101010100000000),
    (3420986993334574169 / 101010101010100000000),
    (11849716649253337373 / 101010101010100000000),
    (20525921960006434913 / 50505050505050000000),
    (6157412653216781943 / 101010101010100000000),
    (5688664648170928707 / 101010101010100000000),
    (19055625613 / 666666666666660000000),
    (17501624059 / 45454545454545000000),
    (201765447667 / 1999999999999980000000),
    (517023959647 / 2499999999999975000000),
    (2042875157629 / 4999999999999950000000),
    (2925598991173 / 4999999999999950000000),
    (1025641025641 / 1111111111111100000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (10037831021437 / 4999999999999950000000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (-541596112533233691227 / 16666666666666500000000)
  upper := (-19822417582417271 / 610000000000000000)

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
    upper.upper + lower.upper = (36817582417582867 / 610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((19822417582417271 / 610000000000000000), (28320000000000069 / 305000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((19822417582417271 / 610000000000000000) : ℚ) : ℝ) (((28320000000000069 / 305000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget2.chosen strikes bid ask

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
    (331599998562584181262216837070069915026919047487 / 230967741934150000000000000000000000000)]
  mass := ![
    (3524428457655715071 / 1250000000000000000000),
    (435865097332448983089 / 10000000000000000000000),
    (60529633694803656999 / 10000000000000000000000),
    (60529633694803656999 / 10000000000000000000000),
    (282471623909183732661 / 10000000000000000000000),
    (110970995107190037831 / 5000000000000000000000),
    (879120870329691208791 / 10000000000000000000000),
    (1490181934296480508017 / 10000000000000000000000),
    (1358914296144956902659 / 10000000000000000000000),
    (801897547976924440041 / 2000000000000000000000),
    (1027742738776872509457 / 10000000000000000000000),
    (145018914060510844893 / 10000000000000000000000),
    (57166876839 / 1999999999999960000000),
    (192517864649 / 499999999999990000000),
    (28823635381 / 285714285714280000000),
    (327868852459 / 2499999999999950000000),
    (1513240857503 / 9999999999999800000000),
    (3329129886507 / 9999999999999800000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (3795712484237 / 2499999999999950000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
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
  lower := (145081966619165061790691004093442623 / 1562499999999968750000000000000000000)
  upper := (28320000000000069 / 305000000000000000)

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
    (33159999853840775626588699842857273 / 23096774193415000000000000)]
  mass := ![
    (503489779665102153 / 178571428571425000000),
    (435865097332448983089 / 9999999999999800000000),
    (8647090527829093857 / 1428571428571400000000),
    (8647090527829093857 / 1428571428571400000000),
    (282471623909183732661 / 9999999999999800000000),
    (110970995107190037831 / 4999999999999900000000),
    (965591775607982147361 / 9999999999999800000000),
    (1196180856350091316881 / 9999999999999800000000),
    (338677712340122842731 / 9999999999999800000000),
    (1173121948276080399927 / 9999999999999800000000),
    (2032066274040637056387 / 4999999999999900000000),
    (1027742738776872509457 / 9999999999999800000000),
    (20716987722930120699 / 1428571428571400000000),
    (57166876839 / 1999999999999960000000),
    (192517864649 / 499999999999990000000),
    (28823635381 / 285714285714280000000),
    (327868852459 / 2499999999999950000000),
    (1513240857503 / 9999999999999800000000),
    (3329129886507 / 9999999999999800000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (3795712484237 / 2499999999999950000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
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
  lower := (-4061970843999252684201 / 124999999999997500000000)
  upper := (-19822417582417271 / 610000000000000000)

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
    upper.upper + lower.upper = (36817582417582867 / 610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((19822417582417271 / 610000000000000000), (28320000000000069 / 305000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((19822417582417271 / 610000000000000000) : ℚ) : ℝ) (((28320000000000069 / 305000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (104 / 25),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (18619992153307416100000009 / 2309677419341500000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (282471623909183732661 / 10000000000000000000000),
    (201765445649445523329 / 5000000000000000000000),
    (895334165069358259773 / 10000000000000000000000),
    (779319033820909583859 / 10000000000000000000000),
    (15334173869358259773 / 400000000000000000000),
    (176544764943252332913 / 1000000000000000000000),
    (123581335460286633039 / 2500000000000000000000),
    (504413614123563808323 / 10000000000000000000000),
    (197400327834896701911 / 625000000000000000000),
    (43495973956340256087 / 5000000000000000000000),
    (26002521808074779319 / 500000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(600000000000001 / 1000000000000000), 0, Sum.elim ![
    (3 / 100000000000000),
    0,
    0,
    (133000000000003 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-6903076923077 / 10000000000000),
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-148000000000001 / 100000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (34861538461539 / 50000000000000),
    0,
    (2076923076923 / 25000000000000),
    0], Empty.elim⟩
  law := upperLaw
  lower := (62404038399055817225099409270996217 / 100000000000000000000000000000000000)
  upper := (2474320123076928557 / 3965000000000000000)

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
    (94038699949457335176923579 / 11548387096707500000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (363177802168921941993 / 10000000000000000000000),
    (161412356519576418663 / 10000000000000000000000),
    (161412356519576418663 / 10000000000000000000000),
    (98360654754093442623 / 1000000000000000000000),
    (17181588731084110971 / 312500000000000000000),
    (104918031737719672131 / 2000000000000000000000),
    (176544764943252332913 / 1000000000000000000000),
    (123581335460286633039 / 2500000000000000000000),
    (504413614123563808323 / 10000000000000000000000),
    (197400327834896701911 / 625000000000000000000),
    (43495973956340256087 / 5000000000000000000000),
    (26002521808074779319 / 500000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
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
    (-38661538461539 / 100000000000000),
    0,
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (5523076923077 / 50000000000000),
    0,
    (3723076923077 / 20000000000000),
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-296772428058137343560443426767455627 / 500000000000000000000000000000000000)
  upper := (-294175669230768963 / 495625000000000000)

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
    upper.upper + lower.upper = (120914769230776853 / 3965000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((2322723377777772861 / 3965000000000000000), (1254293142857145561 / 1982500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2322723377777772861 / 3965000000000000000) : ℚ) : ℝ) (((1254293142857145561 / 1982500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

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
    (93 / 20),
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
    (31546666601752771012095044198781217034252380959 / 30795698924553949247311824400000000000)]
  mass := ![
    (4828574767680918507 / 1666666666666700000000),
    (975415215345847749 / 26041666666667187500),
    (20176544564934552333 / 3333333333333400000000),
    (46958505505314940251 / 833333333333350000000),
    (7542184515944820753 / 333333333333340000000),
    (456374222302291064673 / 3333333333333400000000),
    (52170779517925532937 / 133333333333336000000),
    (40993614354163852359 / 333333333333340000000),
    (34728477004148559819 / 208333333333337500000),
    (189155105296348928121 / 3333333333333400000000),
    (19055625613 / 666666666666660000000),
    (17501624059 / 45454545454545000000),
    (201765447667 / 1999999999999980000000),
    (517023959647 / 2499999999999975000000),
    (2042875157629 / 4999999999999950000000),
    (2925598991173 / 4999999999999950000000),
    (1025641025641 / 1111111111111100000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (10037831021437 / 4999999999999950000000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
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
  lower := (843576724572813904067039454323289934316670203567 / 1333333333333346666666666666400000000000000000000)
  upper := (1254293142857145561 / 1982500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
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
    (25037777715815235688981505544445689 / 23096774193415000000000000)]
  mass := ![
    (35600287451067829 / 12626262626262500000),
    (4402677750832818011 / 101010101010100000000),
    (2955150466582838473 / 50505050505050000000),
    (203803480453884367 / 25252525252525000000),
    (300610133669656209 / 10101010101010000000),
    (1624058984867490797 / 12626262626262500000),
    (34137082976040277937 / 101010101010100000000),
    (34080470898135691651 / 101010101010100000000),
    (1345244501190989197 / 25252525252525000000),
    (19055625613 / 666666666666660000000),
    (17501624059 / 45454545454545000000),
    (201765447667 / 1999999999999980000000),
    (517023959647 / 2499999999999975000000),
    (2042875157629 / 4999999999999950000000),
    (2925598991173 / 4999999999999950000000),
    (1025641025641 / 1111111111111100000000),
    (5060949978983 / 3333333333333300000000),
    (10643127364439 / 4999999999999950000000),
    (10037831021437 / 4999999999999950000000),
    (11147540983607 / 9999999999999900000000),
    (264817150063 / 624999999999993750000),
    (184517756173 / 1111111111111100000000),
    (5825163731 / 1999999999999980000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-599999999999997 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-16923809523809 / 100000000000000),
    (20130158730159 / 100000000000000),
    0,
    (-12825396825397 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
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
  lower := (-585806652867719876897996694375662057 / 999999999999990000000000000000000000)
  upper := (-2322723377777772861 / 3965000000000000000)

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
    upper.upper + lower.upper = (185862907936518261 / 3965000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((580680844444442873 / 991250000000000000), (1254293142857145561 / 1982500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((580680844444442873 / 991250000000000000) : ℚ) : ℝ) (((1254293142857145561 / 1982500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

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
    (427 / 100),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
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
    (49 / 10),
    (22970300518490476441652923195827627294625177 / 457361865216143187480038300000000000)]
  mass := ![
    (34895331263917971 / 12376237623762500000),
    (4315496013192564189 / 99009900990100000000),
    (449477477931957849 / 24752475247525000000),
    (1098722723833564731 / 49504950495050000000),
    (85614757701278157 / 6188118811881250000),
    (2454289720770963933 / 99009900990100000000),
    (13555669969374982119 / 99009900990100000000),
    (1549627114393827711 / 3960396039604000000),
    (41987314121711013 / 341413451690000000),
    (1031538920915303757 / 6188118811881250000),
    (5618468474148978063 / 99009900990100000000),
    (57166876839 / 1999999999999960000000),
    (192517864649 / 499999999999990000000),
    (28823635381 / 285714285714280000000),
    (327868852459 / 2499999999999950000000),
    (1513240857503 / 9999999999999800000000),
    (3329129886507 / 9999999999999800000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (3795712484237 / 2499999999999950000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (12528367196625720697521417716416607796455550601 / 19801980198019603960396039600000000000000000000)
  upper := (1254293142857145561 / 1982500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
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
    (49 / 10),
    (1977553386270181616171429790718657459034904589 / 11665037471421600521342457500000000000)]
  mass := ![
    (35600287451067829 / 12626262626262500000),
    (4402677750832818011 / 101010101010100000000),
    (458557831021492351 / 25252525252525000000),
    (1120919142496869069 / 50505050505050000000),
    (331180655737688359 / 12626262626262500000),
    (300610133669656209 / 10101010101010000000),
    (1624058984867490797 / 12626262626262500000),
    (34137082976040277937 / 101010101010100000000),
    (34080470898135691651 / 101010101010100000000),
    (1345244501190989197 / 25252525252525000000),
    (57166876839 / 1999999999999960000000),
    (192517864649 / 499999999999990000000),
    (28823635381 / 285714285714280000000),
    (327868852459 / 2499999999999950000000),
    (1513240857503 / 9999999999999800000000),
    (3329129886507 / 9999999999999800000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (3795712484237 / 2499999999999950000000),
    (10643127364439 / 4999999999999900000000),
    (10037831021437 / 4999999999999900000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-599999999999997 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-16923809523809 / 100000000000000),
    (20130158730159 / 100000000000000),
    0,
    (-12825396825397 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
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
  lower := (-295861945892781899376229437223847815526319437757 / 505050505050489898989898990000000000000000000000)
  upper := (-2322723377777772861 / 3965000000000000000)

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
    upper.upper + lower.upper = (185862907936518261 / 3965000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((2322723377777772861 / 3965000000000000000), (1254293142857145561 / 1982500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2322723377777772861 / 3965000000000000000) : ℚ) : ℝ) (((1254293142857145561 / 1982500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (104 / 25),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (18619992153307416100000009 / 2309677419341500000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (282471623909183732661 / 10000000000000000000000),
    (201765445649445523329 / 5000000000000000000000),
    (895334165069358259773 / 10000000000000000000000),
    (779319033820909583859 / 10000000000000000000000),
    (15334173869358259773 / 400000000000000000000),
    (176544764943252332913 / 1000000000000000000000),
    (123581335460286633039 / 2500000000000000000000),
    (504413614123563808323 / 10000000000000000000000),
    (197400327834896701911 / 625000000000000000000),
    (43495973956340256087 / 5000000000000000000000),
    (26002521808074779319 / 500000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(600000000000001 / 1000000000000000), 0, Sum.elim ![
    (3 / 100000000000000),
    0,
    0,
    (133000000000003 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-6903076923077 / 10000000000000),
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-148000000000001 / 100000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (34861538461539 / 50000000000000),
    0,
    (2076923076923 / 25000000000000),
    0], Empty.elim⟩
  law := upperLaw
  lower := (62404038399055817225099409270996217 / 100000000000000000000000000000000000)
  upper := (2474320123076928557 / 3965000000000000000)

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
    (94038699949457335176923579 / 11548387096707500000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (6684127071258728619 / 200000000000000000000),
    (201765445649445523329 / 10000000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (20176544564934552333 / 2500000000000000000000),
    (363177802168921941993 / 10000000000000000000000),
    (161412356519576418663 / 10000000000000000000000),
    (161412356519576418663 / 10000000000000000000000),
    (98360654754093442623 / 1000000000000000000000),
    (17181588731084110971 / 312500000000000000000),
    (104918031737719672131 / 2000000000000000000000),
    (176544764943252332913 / 1000000000000000000000),
    (123581335460286633039 / 2500000000000000000000),
    (504413614123563808323 / 10000000000000000000000),
    (197400327834896701911 / 625000000000000000000),
    (43495973956340256087 / 5000000000000000000000),
    (26002521808074779319 / 500000000000000000000),
    (57166876839 / 2000000000000000000000),
    (192517864649 / 500000000000000000000),
    (201765447667 / 2000000000000000000000),
    (327868852459 / 2500000000000000000000),
    (1513240857503 / 10000000000000000000000),
    (264817150063 / 1250000000000000000000),
    (484237074401 / 2000000000000000000000),
    (1361916771753 / 5000000000000000000000),
    (153341740227 / 400000000000000000000),
    (1109709962169 / 2500000000000000000000),
    (359394703657 / 625000000000000000000),
    (7465321563683 / 10000000000000000000000),
    (484237074401 / 500000000000000000000),
    (10895334174023 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (10592686002521 / 10000000000000000000000),
    (3934426229509 / 5000000000000000000000),
    (5447667087011 / 10000000000000000000000),
    (1765447667087 / 5000000000000000000000),
    (1916771752837 / 10000000000000000000000),
    (1109709962167 / 10000000000000000000000),
    (552902412237 / 5000000000000000000000),
    (5825163731 / 2000000000000000000000)]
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
    (-38661538461539 / 100000000000000),
    0,
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (5523076923077 / 50000000000000),
    0,
    (3723076923077 / 20000000000000),
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-296772428058137343560443426767455627 / 500000000000000000000000000000000000)
  upper := (-294175669230768963 / 495625000000000000)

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
    upper.upper + lower.upper = (120914769230776853 / 3965000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((4634108495238087167 / 7930000000000000000), (5003733409523818599 / 7930000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4634108495238087167 / 7930000000000000000) : ℚ) : ℝ) (((5003733409523818599 / 7930000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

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
    (89 / 20),
    (4459999999999 / 1000000000000),
    (91 / 20),
    (231 / 50),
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
    (2441555549865607896715522900000061 / 2309677419341500000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (23139743589302561793 / 625000000000000000000),
    (13835344844546550171 / 2000000000000000000000),
    (288236350927736461899 / 5000000000000000000000),
    (4251486176185137813 / 250000000000000000000),
    (749414512412154800937 / 5000000000000000000000),
    (1576292544137074401 / 78125000000000000000),
    (307692304615376923077 / 1000000000000000000000),
    (48423706955862925599 / 2000000000000000000000),
    (3217037938965920288637 / 10000000000000000000000),
    (548409690466603040493 / 10000000000000000000000),
    (57166876839 / 2000000000000000000000),
    (1088692728037 / 2500000000000000000000),
    (514501891551 / 2000000000000000000000),
    (2042875157629 / 5000000000000000000000),
    (2925598991173 / 5000000000000000000000),
    (9230769230769 / 10000000000000000000000),
    (15182849936949 / 10000000000000000000000),
    (15737704918033 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (1452711223203 / 1000000000000000000000),
    (11147540983607 / 10000000000000000000000),
    (264817150063 / 625000000000000000000),
    (1660659805557 / 10000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (5669642857143 / 6250000000000),
    (-68714285714287 / 50000000000000),
    (15857142857143 / 50000000000000),
    (-13 / 10),
    (-329 / 500),
    0,
    (3 / 50),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (198800000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (63048281007022126972068297392307693 / 100000000000000000000000000000000000)
  upper := (6009289285714297 / 9531250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (91 / 20),
    (4619999999999 / 1000000000000),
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
    (24415555499779260067034501588889773 / 23096774193415000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (101206064885039341029 / 2500000000000000000000),
    (645649426078205674653 / 10000000000000000000000),
    (1576292544137074401 / 312500000000000000000),
    (29760403233295964691 / 1000000000000000000000),
    (160781839501881588903 / 1250000000000000000000),
    (525430848045691467 / 156250000000000000000),
    (324506091752839050021 / 1000000000000000000000),
    (48423706955862925599 / 2000000000000000000000),
    (3217037938965920288637 / 10000000000000000000000),
    (548409690466603040493 / 10000000000000000000000),
    (57166876839 / 2000000000000000000000),
    (1088692728037 / 2500000000000000000000),
    (514501891551 / 2000000000000000000000),
    (2042875157629 / 5000000000000000000000),
    (2925598991173 / 5000000000000000000000),
    (9230769230769 / 10000000000000000000000),
    (15182849936949 / 10000000000000000000000),
    (15737704918033 / 10000000000000000000000),
    (1109709962169 / 1000000000000000000000),
    (1452711223203 / 1000000000000000000000),
    (11147540983607 / 10000000000000000000000),
    (264817150063 / 625000000000000000000),
    (1660659805557 / 10000000000000000000000),
    (5825163731 / 2000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-599999999999999 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-79999999999999 / 100000000000000),
    (94166666666667 / 50000000000000),
    (-97500000000001 / 50000000000000),
    (-15711111111111 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (47822222222223 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-586088631287210209316819318756998749 / 1000000000000000000000000000000000000)
  upper := (-2323841422222219207 / 3965000000000000000)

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
    upper.upper + lower.upper = (35204584126985669 / 793000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((4638265557142835587 / 7930000000000000000), (5006847428571432361 / 7930000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4638265557142835587 / 7930000000000000000) : ℚ) : ℝ) (((5006847428571432361 / 7930000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (4 / 305),
    (374 / 19825),
    (552 / 19825),
    (824 / 19825),
    (1246 / 19825),
    (1896 / 19825),
    (2922 / 19825),
    (334 / 1525),
    (94 / 305),
    (8026 / 19825)]
def ask : Fin 10 → ℚ := ![
    (264 / 19825),
    (76 / 3965),
    (112 / 3965),
    (838 / 19825),
    (252 / 3965),
    (1918 / 19825),
    (2948 / 19825),
    (178 / 793),
    (6234 / 19825),
    (8156 / 19825)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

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
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1233108863513963033683245010242828559009090909 / 1166503747142160052134245750000000000)]
  mass := ![
    (146320447505482379 / 50505050505050000000),
    (1022283483687266071 / 25252525252525000000),
    (87344348765950443 / 25252525252525000000),
    (2911478292199358201 / 50505050505050000000),
    (42944304809950887 / 2525252525252500000),
    (7569843559718735363 / 50505050505050000000),
    (1910657629256049779 / 25252525252525000000),
    (1783280453972245787 / 10101010101010000000),
    (1248296317780673061 / 25252525252525000000),
    (5095087011349129377 / 101010101010100000000),
    (32495332716827477663 / 101010101010100000000),
    (5539491822894980207 / 101010101010100000000),
    (57166876839 / 1999999999999960000000),
    (1088692728037 / 2499999999999950000000),
    (514501891551 / 1999999999999960000000),
    (2042875157629 / 4999999999999900000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (5170239596469 / 4999999999999900000000),
    (484237074401 / 499999999999990000000),
    (10895334174023 / 9999999999999800000000),
    (1109709962169 / 999999999999980000000),
    (14527112232029 / 9999999999999800000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (32107142857143 / 50000000000000),
    (13 / 8),
    (-329 / 500),
    0,
    (3 / 50),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    (68800000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (31594180674947545295529311298534957963249787917 / 50505050505048989898989899000000000000000000000)
  upper := (620091085714288001 / 991250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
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
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1220777774988938587800902474377969145198411110227 / 1154838709670750000000000000000000000000)]
  mass := ![
    (14485724303042755521 / 5000000000000000000000),
    (101206064885039341029 / 2500000000000000000000),
    (645649426078205674653 / 10000000000000000000000),
    (1576292544137074401 / 312500000000000000000),
    (29760403233295964691 / 1000000000000000000000),
    (160781839501881588903 / 1250000000000000000000),
    (189155105296348928121 / 2500000000000000000000),
    (35939470006305296343 / 250000000000000000000),
    (542244635182853593947 / 5000000000000000000000),
    (48423706955862925599 / 2000000000000000000000),
    (3217037938965920288637 / 10000000000000000000000),
    (548409690466603040493 / 10000000000000000000000),
    (57166876839 / 1999999999999960000000),
    (1088692728037 / 2499999999999950000000),
    (514501891551 / 1999999999999960000000),
    (2042875157629 / 4999999999999900000000),
    (2925598991173 / 4999999999999900000000),
    (9230769230769 / 9999999999999800000000),
    (5170239596469 / 4999999999999900000000),
    (484237074401 / 499999999999990000000),
    (10895334174023 / 9999999999999800000000),
    (1109709962169 / 999999999999980000000),
    (14527112232029 / 9999999999999800000000),
    (1592505854801 / 1428571428571400000000),
    (264817150063 / 624999999999987500000),
    (1660659805557 / 9999999999999800000000),
    (5825163731 / 1999999999999960000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(-599999999999999 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-79999999999999 / 100000000000000),
    (21 / 10),
    0,
    (-15711111111111 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-13 / 10),
    (4488888888889 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-29539404241179593393603003382085597515981243001251 / 49999999999999000000000000000000000000000000000000)
  upper := (-468494951111110611 / 793000000000000000)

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
    upper.upper + lower.upper = (137889587301598949 / 3965000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((4634521295238084303 / 7930000000000000000), (5002739809523818599 / 7930000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4634521295238084303 / 7930000000000000000) : ℚ) : ℝ) (((5002739809523818599 / 7930000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row00.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row00
