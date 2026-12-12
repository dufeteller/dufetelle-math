import Examples.ArchivedSPXAcquisition.February0939.Group01
import Examples.ArchivedSPXAcquisition.Reply

/-! Observed bid and ask, with a price interval on the continuous market. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information.Acquisition.February0939.Observed

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory Set

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

abbrev request := Put04.request
abbrev request_pieces := Put04.request_pieces

def bid : ℚ := (115 / 2)
def ask : ℚ := 58

theorem weight_ne_zero : request.weight first last ≠ 0 := by decide +kernel

theorem observed_spread_within_promise : 0 ≤ (ask - bid) / 4400 ∧
    (ask - bid) / 4400 ≤ Put04.width := by decide +kernel

namespace Low

def payout := signed (thresholdContract .autocall first last) true
def attained : ℚ := (-2769337551 / 2747937500)
def bound : ℚ := (-39905032830116222681 / 39596666760000000000)
def data := putReplyProgram first last firstGrid.cell lastGrid.cell request bid ask payout

private abbrev Row := TransportRows Unit Unit (Fin 22) (Fin 23) ReplyQuote Empty

private def multiplier : Row → ℚ
  | .inl ((), .inl false) => (-51961 / 50000)
  | .inl ((), .inr (.inl (⟨10, _⟩, false))) => (717304636077 / 200000000000)
  | .inl ((), .inr (.inr (.inr ()))) => (717304636077 / 200000000000)
  | .inl ((), .inr (.inr (.inl (.inl ⟨5, _⟩)))) => (-717304636077 / 200000000000)
  | .inl ((), .inr (.inr (.inl (.inr ⟨1, _⟩)))) => (-3375233590909 / 500000000000)
  | .inl ((), .inr (.inr (.inl (.inr ⟨2, _⟩)))) => (7785814909091 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (134811 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (193365272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (193365272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (36403509091 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (36403509091 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (44937 / 250000)
  | .inr (.inl ((), .inl (5, false))) => (85334909091 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (12, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (13, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (14, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (15, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (16, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (17, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (18, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (19, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (20, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (21, false))) => (-51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap r := ((data.linearProblem.rows r).support (multiplier r)).getD 0
  residualBound := (2 / 4448759765625)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

def witnessTree : RationalPathTree (Fin 16) (Fin 30) where
  initial := ![
    0,
    (7423 / 8692),
    (45109 / 52152),
    (47393 / 52152),
    (1617833143 / 1738400000),
    (24553 / 26076),
    (16559 / 17384),
    (439384 / 455553),
    (50819 / 52152),
    (1732033143 / 1738400000),
    (5253199429 / 5215200000),
    (46434895007 / 45555300000),
    (5424499429 / 5215200000),
    (54245 / 52152),
    (55387 / 52152),
    4]
  node := ![0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 9, 10, 10, 11, 12, 12, 13, 13, 14, 14, 15]
  terminal := ![
    0,
    0,
    (16144031669 / 15185100000),
    0,
    (2163611697 / 2530850000),
    4,
    (197722795007 / 227776500000),
    4,
    (2163611697 / 2530850000),
    4,
    (197722795007 / 227776500000),
    4,
    0,
    (484321 / 455553),
    (439384 / 455553),
    (144797 / 151851),
    (159776 / 151851),
    (41941195007 / 45555300000),
    (64909 / 65079),
    (2234961667 / 2169300000),
    (886512143 / 929700000),
    (16144031669 / 15185100000),
    (46434895007 / 45555300000),
    (414419 / 455553),
    (48931395007 / 45555300000),
    (886512143 / 929700000),
    4,
    (14646131669 / 15185100000),
    (16144031669 / 15185100000),
    4]
  mass := ![
    (216 / 51961),
    (155095648504027683524839042804 / 30208262425553601346460437725609),
    (561840479810477300000 / 26799619539867572390533),
    (117193884669491946937275383931668470408 / 44206697555603084285176520550648597839649),
    (34807169964658190403989474336943586998372832102784350000 / 1003889355032898502575850785982101707209560071601897888597),
    (17555577420010511240484021371096774703621845099215696304 / 20833894007257164208643640522368200948678270661858657411691),
    (509087260008023302575444572859525004381368502997500000 / 12296291700869568092872419120077442203588248722208228271),
    (1017600764468975151662562569528081892630771469864358141416 / 1867204191068744784470769715802879676057079156716041671179621),
    (15849721234127491818954625954195231868367687873350000 / 411598751551003896095059772850390203857958208938867523),
    (19799378968778821067090629539717521522591279349274250000 / 20833894007257164208643640522368200948678270661858657411691),
    (147635468864303339518991316295553874009365057482500000 / 12296291700869568092872419120077442203588248722208228271),
    (179680778470722414346404560276586682343532182941138468180 / 622401397022914928156923238600959892019026385572013890393207),
    (7007473096 / 4206560843401),
    (15098328 / 1052429533),
    (28027354391585043463924127382656407682309722878779679513219969930381521711010235431170410417143431678 / 730690496924585512592878720257498841339843846886599125978429224620054837790095053860801102072300080875),
    (179189604315552430030681822411597473329869277164597362850211845537592768472415157269314412414152496163459706253079 / 3992633486175574320089440956648908490825624133974654882988987079843468746199791078281998975809612160337866641928250),
    (175103929484672196214489764212425728099325854818840267185659365776770438473670947479023018095789697261984759179 / 14518667222456633891234330751450576330274996850816926847232680290339886349817422102843632639307680583046787788830),
    (1143374385641553948686717305709832287093931486518603445675433057810758184971186662615946189279114000959507600 / 53058252307981054087567321683041973300008294139198071534737369831806893637206525957235866788167603459639423813),
    (8575472244936601494893177484974921799154711021560524990513547289330737144355987076727057034119168143141237403616 / 79852669723511486401788819132978169816512482679493097659779741596869374923995821565639979516192243206757332838565),
    (510312339451316644736483540836914143375370646547958251945962076952224287183275385741660282697628508208693286128 / 11407524246215926628826974161854024259501783239927585379968534513838482131999403080805711359456034743822476119795),
    (3699850229312361063846424104906466109242311002564332961525324513166813301367289269487445963063120372090469714981039 / 554532428635496433345755688423459512614670018607590955970692649978259548083304316428055413306890577824703700267812500),
    (653733571613364056318822681321233162348613353283023765548869047317970001048302571109058484335211227875008806799401 / 101852895055499344900240840730839502316980207499353440892576201016415019035708956078622422852286024498414965355312500),
    (3333866249368155041846895324242793833574076446206766231882781548526309266333578967028269913770251647 / 21596763455899079189937302076576320433689965917830516038771307131627236584928917848102495627752711750),
    (2470865688717545404496344840345467581010087194555896869716695469530534057562993791217226375385440557292960979 / 81377687588927997066821045526137995858908426593862072906038910784979898216574426314778936791668103465704637750),
    (66479140477312190214796075999575892785652815757303155505192137949293557894644541016853228435998452892792375785941 / 570376212310796331441348708092701212975089161996379268998426725691924106599970154040285567972801737191123805989750),
    (3981889831218936372265447848521142750 / 1910346624918778182692862385445216956777),
    (33295415948054857456906483 / 546047963641498568547528472850),
    (110827366821629877 / 41374453140796562500),
    (9656329542539070123 / 41374453140796562500),
    (163 / 534275)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witness_accepted : witnessTree.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

noncomputable def witness : Model first last := modelOfTree witnessTree witness_accepted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witness_receives_quote :
    (request.replyBand first last bid ask).toReal.Contains (witness.normalizedRequestPrice request) := by
  change (request.replyBand first last bid ask).toReal.Contains
    ((modelOfTree witnessTree witness_accepted).normalizedRequestPrice request)
  rw [modelOfTree_normalizedRequestPrice _ _ _ weight_ne_zero]
  exact (by
    constructor <;> apply Rat.cast_le.mpr <;> decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witness_signed_price : -witness.price = (attained : ℝ) := by
  change -(modelOfTree witnessTree witness_accepted).price = _
  rw [modelOfTree_price]
  rw [← Rat.cast_neg]
  exact_mod_cast (show -witnessTree.price
    (thresholdContract .autocall first last).valueRat = attained by decide +kernel)

theorem witness_mem : witness.price ∈ replyPrices first last request bid ask :=
  ⟨witness, witness_receives_quote, rfl⟩

theorem price_bound (p : Model first last)
    (hquote : (request.replyBand first last bid ask).toReal.Contains (p.normalizedRequestPrice request)) :
    -p.price ≤ (bound : ℝ) := by
  have h := putReplyProgram_bounds first last firstGrid lastGrid request bid ask payout
    first_put_pieces last_put_pieces (payout_pieces true)
    request_pieces.1 request_pieces.2 upper_accepted p hquote
  change p.canonical.price ((thresholdContract .autocall first last).scale (-1)) ≤ _ at h
  rw [FixingLaw.price_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul] at h
  simpa only [Model.canonical, FixingLaw.canonical_price, Model.price] using h

end Low

namespace High

def payout := signed (thresholdContract .autocall first last) false
def attained : ℚ := (707701161 / 679062500)
def bound : ℚ := (707701161 / 679062500)
def data := putReplyProgram first last firstGrid.cell lastGrid.cell request bid ask payout

private abbrev Row := TransportRows Unit Unit (Fin 22) (Fin 23) ReplyQuote Empty

private def multiplier : Row → ℚ
  | .inl ((), .inl false) => (51961 / 50000)
  | .inl ((), .inr (.inl (⟨11, _⟩, true))) => (50631 / 78125)
  | .inl ((), .inr (.inl (⟨12, _⟩, true))) => (50631 / 78125)
  | .inl ((), .inr (.inr (.inl (.inl ⟨5, _⟩)))) => (-435351 / 250000)
  | .inl ((), .inr (.inr (.inl (.inl ⟨6, _⟩)))) => (50631 / 78125)
  | .inl ((), .inr (.inr (.inl (.inr ⟨0, _⟩)))) => (12299931 / 1250000)
  | .inl ((), .inr (.inr (.inl (.inr ⟨1, _⟩)))) => (-9566613 / 625000)
  | .inl ((), .inr (.inr (.inl (.inr ⟨2, _⟩)))) => (1366659 / 312500)
  | .inl ((), .inr (.inr (.inl (.inr ⟨6, _⟩)))) => (1366659 / 1250000)
  | .inr (.inl ((), .inl (3, false))) => (404433 / 3125000)
  | .inr (.inl ((), .inl (3, true))) => (14979 / 125000)
  | .inr (.inl ((), .inl (4, false))) => (14979 / 125000)
  | .inr (.inl ((), .inl (4, true))) => (134811 / 1250000)
  | .inr (.inl ((), .inl (5, false))) => (134811 / 1250000)
  | .inr (.inl ((), .inl (5, true))) => (14979 / 156250)
  | .inr (.inl ((), .inl (6, false))) => (14979 / 156250)
  | .inr (.inl ((), .inl (6, true))) => (104853 / 1250000)
  | .inr (.inl ((), .inl (7, false))) => (104853 / 1250000)
  | .inr (.inl ((), .inl (7, true))) => (44937 / 625000)
  | .inr (.inl ((), .inl (8, false))) => (44937 / 625000)
  | .inr (.inl ((), .inl (8, true))) => (14979 / 250000)
  | .inr (.inl ((), .inl (9, false))) => (14979 / 250000)
  | .inr (.inl ((), .inl (9, true))) => (14979 / 312500)
  | .inr (.inl ((), .inl (10, false))) => (14979 / 312500)
  | .inr (.inl ((), .inl (10, true))) => (44937 / 1250000)
  | .inr (.inl ((), .inl (11, false))) => (44937 / 1250000)
  | .inr (.inl ((), .inl (11, true))) => (14979 / 625000)
  | .inr (.inl ((), .inl (12, false))) => (14979 / 625000)
  | .inr (.inl ((), .inl (12, true))) => (14979 / 1250000)
  | .inr (.inl ((), .inl (13, false))) => (14979 / 1250000)
  | .inr (.inl ((), .inr (0, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (1, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (2, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (3, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (4, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (5, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (6, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (7, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (8, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (9, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (10, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (11, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (12, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (13, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (14, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (15, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (16, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (17, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (18, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (19, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (20, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (21, false))) => (51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap r := ((data.linearProblem.rows r).support (multiplier r)).getD 0
  residualBound := 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

def witnessTree : RationalPathTree (Fin 14) (Fin 29) where
  initial := ![
    0,
    (7423 / 8692),
    (45109 / 52152),
    (6581354824132418624522372168823525893108586133591100586004822195741701316525899791711933596356581981476 / 7358341779636049217983609914204898832196743510126523783662855005116390284101992507416958144013832765005),
    (4796399429 / 5215200000),
    (1617833143 / 1738400000),
    (4910599429 / 5215200000),
    (8825392257007351369714189940833360519423572505015477283028889590188421089197197402479 / 9265580538182826202340366248373979574819547298301437169255363031343874379308756297668),
    (1674933143 / 1738400000),
    (396685583110946174555021145579111024300399404627 / 398846310077448047178820532564957173607086910172),
    (17701 / 17384),
    (5424499429 / 5215200000),
    (5595799429 / 5215200000),
    4]
  node := ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13]
  terminal := ![
    0,
    0,
    (14146831669 / 15185100000),
    0,
    (219692 / 253085),
    (219692 / 253085),
    (41941195007 / 45555300000),
    (414419 / 455553),
    (44936995007 / 45555300000),
    0,
    (42939795007 / 45555300000),
    (41941195007 / 45555300000),
    (886512143 / 929700000),
    (219692 / 253085),
    (44936995007 / 45555300000),
    (41941195007 / 45555300000),
    (439384 / 455553),
    0,
    (64909 / 65079),
    (2234961667 / 2169300000),
    0,
    (46434895007 / 45555300000),
    0,
    (2163611697 / 2530850000),
    (48931395007 / 45555300000),
    (2163611697 / 2530850000),
    (16144031669 / 15185100000),
    4,
    4]
  mass := ![
    (216 / 51961),
    (24909692247418829022244206513907553605333865735810074720262683768 / 14044740487221435478297107197810745440767203036630481002004172399985),
    (48626747539769288135186550175472003327115758025399320000 / 2491991735845832524682528771538450411813094266520853978889),
    (954468259465928518043471556384421109337459846591652985165067053 / 6482187917179124066906357168220344049584862939983298924001925723070),
    (1840627388288502765565548595513486897185422054872992982973 / 44855851245224985444285517887692107412635696797375371620002),
    (624539316854666886479542172725671893905271516156796773852114938433581997180040138679417 / 45650841049519713513561071612124084004866788890026810650714872996212557989592751517050000),
    (2100115880381466872742059647707182599198238654290053463385549593399630000 / 152967074616680469342259421924362119339869248878635696718982281536850113163),
    (554540528193901493254086757787811206759817060289275896326713 / 30765022418870050201941752422848580584061433772570231732706310),
    (4387557983117918072476086763419770864687757484029380402956244012974119327 / 1625829033725017022214576714613124578975476156646209630405263295534033622790),
    (189753906711688964764954353635135408964532927501588288655020000 / 648218791717912406690635716822034404958486293998329892400192572307),
    (56852663866533229031902872387075159254243771053779740000 / 2491991735845832524682528771538450411813094266520853978889),
    (6674015005673675572207847399281110820000 / 1303816692928605531717660845904698371156017),
    (34548263499613783318562020000 / 3854722745805659192176292599263),
    (1105244425815135018255956163392038137063808032232780569255657374031633998297507608073027 / 106518629115545998198309167094956196011355840743395891518334703657829301975716420206450000),
    (377768693425450988998114739714323693953688590205282579369773368863742326057 / 14632461303525153199931190431518121210779285409815886673647369659806302605110),
    (2493415271455100000 / 1734651255294643493367),
    (105136760683312100000 / 1734651255294643493367),
    (14748158516656018025383979616242752153821856289567 / 3736135083667686814369173787187725561622594496662475),
    (33759527 / 488240505),
    (1303407353343381229643041250087240195535272000 / 12463130960445957182450750686974315942365422389),
    (491727669975846963131922567676622968007921590136 / 3736135083667686814369173787187725561622594496662475),
    (74114746878642037761211209511695267882524000 / 593482426687902722973845270808300759160258209),
    (127548649273011479268053010486843346005052437439553 / 38207268214111061384680984767089570837725400324359650),
    (1237378592535149266006734647499416772618943728205560013 / 29553199289957475968886342566487846678334007839916250000),
    (7207485547155365534222826976038200374298438040548761 / 21810479180780425069288813702205052899139489180750000),
    (706939234092471287729636599895706028695447443781599 / 36350798634634041782148022837008421498565815301250000),
    (1082847235685316484187580762377929175434458835551239 / 21810479180780425069288813702205052899139489180750000),
    (2453317 / 1518409550),
    (57 / 76325)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witness_accepted : witnessTree.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

noncomputable def witness : Model first last := modelOfTree witnessTree witness_accepted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witness_receives_quote :
    (request.replyBand first last bid ask).toReal.Contains (witness.normalizedRequestPrice request) := by
  change (request.replyBand first last bid ask).toReal.Contains
    ((modelOfTree witnessTree witness_accepted).normalizedRequestPrice request)
  rw [modelOfTree_normalizedRequestPrice _ _ _ weight_ne_zero]
  exact (by
    constructor <;> apply Rat.cast_le.mpr <;> decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witness_signed_price : witness.price = (attained : ℝ) := by
  change (modelOfTree witnessTree witness_accepted).price = _
  rw [modelOfTree_price]
  exact_mod_cast (show witnessTree.price
    (thresholdContract .autocall first last).valueRat = attained by decide +kernel)

theorem witness_mem : witness.price ∈ replyPrices first last request bid ask :=
  ⟨witness, witness_receives_quote, rfl⟩

theorem price_bound (p : Model first last)
    (hquote : (request.replyBand first last bid ask).toReal.Contains (p.normalizedRequestPrice request)) :
    p.price ≤ (bound : ℝ) := by
  have h := putReplyProgram_bounds first last firstGrid lastGrid request bid ask payout
    first_put_pieces last_put_pieces (payout_pieces false)
    request_pieces.1 request_pieces.2 upper_accepted p hquote
  change p.canonical.price (thresholdContract .autocall first last) ≤ _ at h
  simpa only [Model.canonical, FixingLaw.canonical_price, Model.price] using h

end High

theorem physical_price_interval (x : ℝ) (hx : x ∈ replyPrices first last request bid ask) :
    x ∈ Icc (-(Low.bound : ℝ)) (High.bound : ℝ) := by
  obtain ⟨p, hobs, rfl⟩ := hx
  exact ⟨neg_le.mp (Low.price_bound p hobs), High.price_bound p hobs⟩

/-- The spread of all admissible prices after the observed reply, bracketed by
both witness prices and both signed outer bounds. -/
theorem observed_diameter :
    sSup (replyPrices first last request bid ask) - sInf (replyPrices first last request bid ask) ∈
      Icc ((High.attained : ℝ) + (Low.attained : ℝ)) ((High.bound : ℝ) + (Low.bound : ℝ)) := by
  have h := replyDiameter_bracket request bid ask High.witness Low.witness High.witness_mem Low.witness_mem
    (-Low.bound) High.bound (fun x hx => (physical_price_interval x hx).2)
    (fun x hx => by simpa only [Rat.cast_neg] using (physical_price_interval x hx).1)
  have hlo : Low.witness.price = -(Low.attained : ℝ) := neg_eq_iff_eq_neg.mp Low.witness_signed_price
  simpa only [High.witness_signed_price, hlo, Rat.cast_neg, sub_neg_eq_add] using h

/-- The gap between the inner and outer width bounds is below 0.1 basis point. -/
theorem observed_width_gap : High.bound + Low.bound - (High.attained + Low.attained) < 1 / 100000 := by
  decide +kernel

end DufetelleMath.Examples.ArchivedSPXPrimal.Information.Acquisition.February0939.Observed
