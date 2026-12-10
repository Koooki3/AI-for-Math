module

public import DegreeSensitivity.IntTrieVerifier
public import DegreeSensitivity.TerwilligerPSD

@[expose] public section

/-!
# Exact Integer Certificates for Forced Antipode & `S_2 ≥ 85` on `(n = 14, d = 5)`

All 6 certificates are exact pure-integer balanced `BinTree` dual certificates verified
entirely inside the Lean kernel via `j`-sliced `by decide` lemmas (zero `sorry`, zero `native_decide`):
- `s2Ge85Cert`: Unconditional `p(2) > 84/91` (`S_2 ≥ 85`) for every normalized `(14, 5)` function.
- `faStep1aCert`: Under `p(14) = 0`, `p(2) > 90/91` (`S_2 = 91`).
- `faStep1bCert`: Under `p(14) = 0`, `p(13) < 1/14` (`S_13 = 0`).
- `faStep2aCert`: Under `p(2) = 1, p(13) = 0, p(14) = 0`, `p(3) > 223/364` (`S_3 ≥ 224`).
- `faStep2bCert`: Under `p(2) = 1, p(13) = 0, p(14) = 0`, `p(3) < 225/364` (`S_3 ≤ 224`).
- `faStep3Cert`: Under fixed `faSProfile` + 5 integer PSD vectors, `m(3,4,3) - m(3,3,2) > -6161/48048`.
-/

namespace DegreeSensitivity

/-! ### Unconditional (14,5): p(2) > 84/91 => S_2 >= 85 (eliminates S_2 = 84) -/

def s2Ge85Scale : ℕ := 27624208421239437958103517174720
def s2Ge85Lb : ℤ := 25666566833192251860423149911200
def s2Ge85Cert : BinTree BinoStep :=
  (.node
  (.node
    (.node
      (.node
        (.node
          (.node (.leaf (.ubHLePj 7 7 1 68865409933561373138059173120)) (.node (.leaf (.eqSym 5 6 5 (-66451079173777314829830066118524))) (.leaf (.eqSym 3 4 3 (-115188281675408988749506876461480)))))
          (.node (.node (.leaf (.eqSym 5 6 1 (-4303088101116239659311591525840))) (.leaf (.eqSym 6 7 6 (-11859878315020972067155537160220)))) (.node (.leaf (.eqSym 4 6 1 79331889968223474162405791755152)) (.leaf (.eqSym 2 6 1 (-211144427825267685066600906069264))))))
        (.node
          (.node (.node (.leaf (.eqSym 3 6 1 70099078309771914485145063789516)) (.leaf (.eqSym 6 7 1 364722187987619022606846512166))) (.node (.leaf (.eqSym 4 5 4 (-118714275278768785816464884397960))) (.leaf (.eqSym 2 3 2 (-58399387569971464848307516607112)))))
          (.node (.node (.leaf (.eqSym 5 6 3 97338555582916059955730715739120)) (.leaf (.ubHMcc 5 0 9 268689728763885481020721312560))) (.node (.leaf (.eqSym 6 7 3 (-10836644214893451898944011916450))) (.leaf (.eqDiag 3 3466558425823288352720851484160))))))
      (.node
        (.node
          (.node (.leaf (.ubHLePj 7 2 7 25443351310770670778495074080)) (.node (.leaf (.ubHLePj 4 4 5 4262218975511221059650905349760)) (.leaf (.eqSym 3 6 3 (-337736297629254456476902721571390)))))
          (.node (.node (.leaf (.ubHMcc 3 0 10 821897201510139600410604399360)) (.leaf (.ubHGe0 5 4 9 1104557208566715520254489852000))) (.node (.leaf (.eqSym 3 4 1 120925930956943898232579558502440)) (.leaf (.eqSym 2 3 0 68609053200069811854461520251040)))))
        (.node
          (.node (.node (.leaf (.ubHLePi 3 0 0 19735423919993818973149938807264)) (.leaf (.ubHGe0 7 7 6 89483354192874725801526961152))) (.node (.leaf (.eqDiag 5 (-2783706991736692099081336613280))) (.leaf (.ubHLePj 4 0 8 2072014989594895669527907704000))))
          (.node (.node (.leaf (.eqSym 2 7 0 (-25240056954170427774325443355560))) (.leaf (.eqSym 6 7 0 662651001135214178336821371072))) (.node (.leaf (.ubHLePj 3 3 11 119767362329932769632584073670)) (.leaf (.eqP1 182323924829999788975608598323768)))))))
    (.node
      (.node
        (.node
          (.node (.leaf (.ubHLePj 6 4 5 489037462324095435565786171200)) (.node (.leaf (.eqSym 4 5 0 63161010493971537721647949057728)) (.leaf (.eqSym 4 6 3 8290198376857760952333032040480))))
          (.node (.node (.leaf (.eqSym 2 5 2 (-271898027361304158368473543860600))) (.leaf (.eqB00 7 2679822722167374328191145390320))) (.node (.leaf (.eqDiag 7 120273025070804174265242557440)) (.leaf (.eqB00 6 1234637799910304902085734313553)))))
        (.node
          (.node (.node (.leaf (.eqB00 5 (-16831495092925448014529213243480))) (.leaf (.eqB00 4 17508898192147985597370028600968))) (.node (.leaf (.eqSym 3 5 0 (-74146405934026850051903897547744))) (.leaf (.ubHGe0 2 0 0 15144441297964789560203416072110))))
          (.node (.node (.leaf (.eqSym 5 7 5 65691556427724570499877211418200)) (.leaf (.ubHMcc 2 2 7 2486609182940580533599047123840))) (.node (.leaf (.eqDiag 2 459058915689780016827145762560)) (.leaf (.ubHGe0 5 0 5 1786597019068344955944676364160))))))
      (.node
        (.node
          (.node (.node (.leaf (.eqSym 2 3 1 (-106542501049014872150987330447340))) (.leaf (.ubHLePj 4 4 10 269661295243512144581697750365))) (.node (.leaf (.eqDiag 4 1530340402426371416165644719360)) (.leaf (.eqDiag 6 1565389380995709467408768638080))))
          (.node (.node (.leaf (.ubHLePj 6 2 8 720393061930878809190758040000)) (.leaf (.ubHGe0 6 0 6 59787663554652384976149837312))) (.node (.leaf (.ubHGe0 5 2 3 5042751433516151664335306280000)) (.leaf (.ubHLePj 5 0 2 5937965122728879749459213303040)))))
        (.node
          (.node (.node (.leaf (.eqSym 4 5 2 261943402279968858360835934468640)) (.leaf (.eqP0 (-37092494915848323762378270649375)))) (.node (.leaf (.eqSym 6 7 5 (-69809337401159728861577555922))) (.leaf (.eqSym 2 7 2 (-20820593226821285984865863076720)))))
          (.node (.node (.leaf (.eqSym 3 5 3 334995038459155526708601461181520)) (.leaf (.eqB01 2 (-20903971580505555157528135783560)))) (.node (.leaf (.eqSym 3 7 3 111937774916743590065385763246800)) (.leaf (.eqSym 2 4 0 (-162460198981622715961289234151510)))))))))
  (.node
    (.node
      (.node
        (.node
          (.node (.leaf (.eqSym 4 7 4 (-133523508061930182757904277043200))) (.node (.leaf (.ubHLePi 2 1 12 834954757849924641893714259600)) (.leaf (.ubHMcc 6 6 8 1051681373210555939693324198443))))
          (.node (.node (.leaf (.ubHGe0 5 5 7 4327067305878220795388892595200)) (.leaf (.eqSym 2 4 1 68493611442396066799022894081520))) (.node (.leaf (.ubHLePj 6 6 2 383044102967422976760271438848)) (.leaf (.eqSym 4 5 3 (-234521662539246857975180268943200))))))
        (.node
          (.node (.node (.leaf (.eqSym 4 7 1 (-14385662747472251257974491281560))) (.leaf (.eqB10 3 78784009595678452603225148684496))) (.node (.leaf (.eqSym 3 4 2 (-194664625233238216161025055357040))) (.leaf (.eqSym 2 4 2 211484319494920876710977775134940))))
          (.node (.node (.leaf (.eqSym 5 7 0 (-3661021936906091360074939357800))) (.leaf (.ubHLePj 5 3 6 3134820336992608777690476499200))) (.node (.leaf (.eqSym 3 7 0 6933792807641113279348079556960)) (.leaf (.eqB10 2 (-25050230558629350502866195741984)))))))
      (.node
        (.node
          (.node (.leaf (.ubHMcc 7 6 3 493891773215208377137241873760)) (.node (.leaf (.eqSym 3 4 0 116908139607971869254278003833920)) (.leaf (.ubHLePj 6 6 1 1304703558549770985649193230080))))
          (.node (.node (.leaf (.eqSym 5 6 0 21802226655001990853239383663136)) (.leaf (.eqSym 4 7 3 111043182486980108273340360441240))) (.node (.leaf (.eqSym 3 7 2 (-155731700186590572928820044285632))) (.leaf (.ubHMcc 7 4 5 73526820625254118402475395200)))))
        (.node
          (.node (.node (.leaf (.eqSym 5 6 4 (-90097043432731305316663954728000))) (.leaf (.ubHLePi 3 3 1 9338556992257684035510641015040))) (.node (.leaf (.eqSym 5 7 1 (-7976871627751732082414980673640))) (.leaf (.ubHGe0 4 4 2 6903587599853543440036484889600))))
          (.node (.node (.leaf (.eqSym 2 5 1 167413659439563161130410700508440)) (.leaf (.ubHMcc 4 0 1 48990088166343763237606321473960))) (.node (.leaf (.eqSym 2 7 1 71622796631301434041623050195700)) (.leaf (.ubHMcc 5 1 0 83327176772395337144344157336160)))))))
    (.node
      (.node
        (.node
          (.node (.leaf (.eqSym 3 5 1 (-246442659425803627159234749713280))) (.node (.leaf (.ubHMcc 2 1 1 11391717700082666278518768691200)) (.leaf (.eqSym 4 6 4 256539255485995788504650962305705))))
          (.node (.node (.leaf (.eqSym 2 6 0 33131701159056036125380155835380)) (.leaf (.eqSym 5 7 2 13316302141812074579371725069360))) (.node (.leaf (.eqB10 4 (-124473315178588742127171152110368))) (.leaf (.ubHLePi 7 6 7 189313675988038100182478995200)))))
        (.node
          (.node (.node (.leaf (.eqSym 4 7 0 8129527632750272692663279778400)) (.leaf (.eqSym 3 7 1 27659158705751394893747945658480))) (.node (.leaf (.ubHLePj 5 1 1 16578136515022842857246680330800)) (.leaf (.ubHMcc 2 2 12 1764522773107866246571929215565))))
          (.node (.node (.leaf (.eqSym 2 6 2 141996334361147111002025940267105)) (.leaf (.ubHMcc 6 2 7 804327471545380084442809468800))) (.node (.leaf (.eqSym 6 7 2 4772148221761128032837110452900)) (.leaf (.eqB01 6 7913468827817393052024162598248))))))
      (.node
        (.node
          (.node (.node (.leaf (.eqSym 3 6 2 291996937849857324241537583035560)) (.leaf (.eqSym 5 7 4 (-27512674637470764979546439817960)))) (.node (.leaf (.eqB01 5 (-30359197668153221008004860044048))) (.leaf (.ubHMcc 2 1 8 4336606255374713619709549579440))))
          (.node (.node (.leaf (.ubHMcc 4 4 10 399424413771638278312274355710)) (.leaf (.eqSym 2 5 0 80199971294126530158448281709200))) (.node (.leaf (.eqB10 7 (-14135765537119320493365411100656))) (.leaf (.ubHMcc 7 3 6 411420084848789513288314723200)))))
        (.node
          (.node (.node (.leaf (.eqSym 4 6 0 (-52415626131475803955874016782790))) (.leaf (.ubHLePi 6 6 7 1725656434980684328353417234048))) (.node (.leaf (.eqSym 5 6 2 (-18228175789631222922674028181320))) (.leaf (.ubHMcc 7 7 7 35778279071758662127909265370))))
          (.node (.node (.leaf (.ubHLePj 5 5 9 1468998108916604238566133506148)) (.leaf (.eqSym 4 6 2 (-245123708018286197810883214690740)))) (.node (.leaf (.ubHLePi 5 5 8 833884951277668787694277176096)) (.leaf (.ubHLePi 2 2 11 2347545173767148285641330244352)))))))))

theorem s2Ge85Scale_pos : 0 < s2Ge85Scale := by decide
theorem s2Ge85Lb_strict : (84 : ℤ) * (s2Ge85Scale : ℤ) < (91 : ℤ) * s2Ge85Lb := by decide
theorem s2Ge85Cert_u_ok :
    checkBinoBoundU 14 5 [] s2Ge85Cert 2 1 s2Ge85Scale s2Ge85Lb = true := by
  decide

private theorem s2Ge85Cert_c_0 : checkBinoCForJ 14 5 0 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_1 : checkBinoCForJ 14 5 1 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_2 : checkBinoCForJ 14 5 2 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_3 : checkBinoCForJ 14 5 3 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_4 : checkBinoCForJ 14 5 4 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_5 : checkBinoCForJ 14 5 5 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_6 : checkBinoCForJ 14 5 6 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_7 : checkBinoCForJ 14 5 7 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_8 : checkBinoCForJ 14 5 8 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_9 : checkBinoCForJ 14 5 9 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_10 : checkBinoCForJ 14 5 10 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_11 : checkBinoCForJ 14 5 11 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_12 : checkBinoCForJ 14 5 12 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_13 : checkBinoCForJ 14 5 13 s2Ge85Cert = true := by decide
private theorem s2Ge85Cert_c_14 : checkBinoCForJ 14 5 14 s2Ge85Cert = true := by decide

theorem s2Ge85Cert_c_ok : ∀ j ≤ 14, checkBinoCForJ 14 5 j s2Ge85Cert = true
  | 0, _ => s2Ge85Cert_c_0
  | 1, _ => s2Ge85Cert_c_1
  | 2, _ => s2Ge85Cert_c_2
  | 3, _ => s2Ge85Cert_c_3
  | 4, _ => s2Ge85Cert_c_4
  | 5, _ => s2Ge85Cert_c_5
  | 6, _ => s2Ge85Cert_c_6
  | 7, _ => s2Ge85Cert_c_7
  | 8, _ => s2Ge85Cert_c_8
  | 9, _ => s2Ge85Cert_c_9
  | 10, _ => s2Ge85Cert_c_10
  | 11, _ => s2Ge85Cert_c_11
  | 12, _ => s2Ge85Cert_c_12
  | 13, _ => s2Ge85Cert_c_13
  | 14, _ => s2Ge85Cert_c_14
  | _ + 15, h => absurd h (by omega)

/-! ### Forced Antipode Step 1A: p(14) = 0 => p(2) > 90/91 => S_2 = 91 -/

def faStep1aScale : ℕ := 1247637573
def faStep1aLb : ℤ := 1239993279
def faStep1aCert : BinTree BinoStep :=
  (.node
  (.node
    (.node
      (.node
        (.node (.leaf (.eqSym 3 4 3 3624192)) (.node (.leaf (.ubHLePi 2 0 5 320246784)) (.leaf (.eqSym 3 4 1 163088640))))
        (.node (.leaf (.ubHLePj 4 3 7 12080640)) (.node (.leaf (.eqSym 2 4 1 (-317116800))) (.leaf (.ubHMcc 3 0 10 906048)))))
      (.node
        (.node (.leaf (.eqSym 2 3 2 33359040)) (.node (.leaf (.ubHMcc 4 0 10 40839656)) (.leaf (.ubHGe0 4 4 2 328378050))))
        (.node (.node (.leaf (.ubHLePj 2 2 8 2316600)) (.leaf (.eqDiag 2 13267800))) (.node (.leaf (.ubHGe0 4 0 5 122594472)) (.leaf (.ubHLePi 4 0 0 302990688))))))
    (.node
      (.node
        (.node (.leaf (.ubHGe0 3 3 10 150256848)) (.node (.leaf (.eqDiag 4 136216080)) (.leaf (.ubHMcc 2 0 10 8772192))))
        (.node (.node (.leaf (.eqSym 2 3 0 611582400)) (.leaf (.eqSym 3 4 0 108725760))) (.node (.leaf (.ubHLePj 4 1 9 1006720)) (.leaf (.ubHGe0 3 0 0 293559552)))))
      (.node
        (.node (.leaf (.eqB00 2 (-62270208))) (.node (.leaf (.eqP1 2749274780)) (.leaf (.ubHLePi 2 2 2 25945920))))
        (.node (.node (.leaf (.ubHMcc 3 3 7 27181440)) (.leaf (.eqSym 2 3 1 366949440))) (.node (.leaf (.eqP0 (-806953356))) (.leaf (.ubHLePj 3 0 1 797322240)))))))
  (.node
    (.node
      (.node
        (.node (.leaf (.eqSym 3 4 2 54362880)) (.node (.leaf (.ubHLePi 4 4 1 408648240)) (.leaf (.eqSym 2 4 2 (-47567520)))))
        (.node (.node (.leaf (.ubHGe0 4 4 9 118438320)) (.leaf (.ubHMcc 3 1 9 13590720))) (.node (.leaf (.eqB01 2 192628800)) (.leaf (.eqSym 2 4 0 (-794593800))))))
      (.node
        (.node (.leaf (.ubHGe0 2 2 11 786240)) (.node (.leaf (.eqB10 2 (-50450400))) (.leaf (.ubHLePi 2 1 4 116756640))))
        (.node (.node (.leaf (.ubHLePj 3 1 0 217451520)) (.leaf (.ubHLePi 4 4 10 66936870))) (.node (.leaf (.ubHLePj 4 4 6 212360005)) (.leaf (.ubHMcc 2 1 9 6589440))))))
    (.node
      (.node
        (.node (.leaf (.ubHLePj 4 0 9 72972900)) (.node (.leaf (.ubHMcc 2 1 1 212284800)) (.leaf (.ubHMcc 4 1 0 155034880))))
        (.node (.node (.leaf (.ubHMcc 4 0 1 898397500)) (.leaf (.ubHMcc 4 4 6 104912665))) (.node (.leaf (.ubHLePi 2 0 12 1895400)) (.leaf (.ubHMcc 3 2 8 40772160)))))
      (.node
        (.node (.leaf (.ubHLePi 3 2 11 19768320)) (.node (.leaf (.ubHGe0 4 3 10 8456448)) (.leaf (.ubHLePj 4 2 8 6795360))))
        (.node (.node (.leaf (.ubHLePi 2 1 12 1834560)) (.leaf (.ubHGe0 3 3 11 48926592))) (.node (.leaf (.ubHLePi 3 3 10 222740688)) (.leaf (.eqPFix 14 0 (-194528664)))))))))

theorem faStep1aScale_pos : 0 < faStep1aScale := by decide
theorem faStep1aLb_strict : (90 : ℤ) * (faStep1aScale : ℤ) < (91 : ℤ) * faStep1aLb := by decide
theorem faStep1aCert_u_ok :
    checkBinoBoundU 14 5 [(14, 0)] faStep1aCert 2 1 faStep1aScale faStep1aLb = true := by
  decide

private theorem faStep1aCert_c_0 : checkBinoCForJ 14 5 0 faStep1aCert = true := by decide
private theorem faStep1aCert_c_1 : checkBinoCForJ 14 5 1 faStep1aCert = true := by decide
private theorem faStep1aCert_c_2 : checkBinoCForJ 14 5 2 faStep1aCert = true := by decide
private theorem faStep1aCert_c_3 : checkBinoCForJ 14 5 3 faStep1aCert = true := by decide
private theorem faStep1aCert_c_4 : checkBinoCForJ 14 5 4 faStep1aCert = true := by decide
private theorem faStep1aCert_c_5 : checkBinoCForJ 14 5 5 faStep1aCert = true := by decide
private theorem faStep1aCert_c_6 : checkBinoCForJ 14 5 6 faStep1aCert = true := by decide
private theorem faStep1aCert_c_7 : checkBinoCForJ 14 5 7 faStep1aCert = true := by decide
private theorem faStep1aCert_c_8 : checkBinoCForJ 14 5 8 faStep1aCert = true := by decide
private theorem faStep1aCert_c_9 : checkBinoCForJ 14 5 9 faStep1aCert = true := by decide
private theorem faStep1aCert_c_10 : checkBinoCForJ 14 5 10 faStep1aCert = true := by decide
private theorem faStep1aCert_c_11 : checkBinoCForJ 14 5 11 faStep1aCert = true := by decide
private theorem faStep1aCert_c_12 : checkBinoCForJ 14 5 12 faStep1aCert = true := by decide
private theorem faStep1aCert_c_13 : checkBinoCForJ 14 5 13 faStep1aCert = true := by decide
private theorem faStep1aCert_c_14 : checkBinoCForJ 14 5 14 faStep1aCert = true := by decide

theorem faStep1aCert_c_ok : ∀ j ≤ 14, checkBinoCForJ 14 5 j faStep1aCert = true
  | 0, _ => faStep1aCert_c_0
  | 1, _ => faStep1aCert_c_1
  | 2, _ => faStep1aCert_c_2
  | 3, _ => faStep1aCert_c_3
  | 4, _ => faStep1aCert_c_4
  | 5, _ => faStep1aCert_c_5
  | 6, _ => faStep1aCert_c_6
  | 7, _ => faStep1aCert_c_7
  | 8, _ => faStep1aCert_c_8
  | 9, _ => faStep1aCert_c_9
  | 10, _ => faStep1aCert_c_10
  | 11, _ => faStep1aCert_c_11
  | 12, _ => faStep1aCert_c_12
  | 13, _ => faStep1aCert_c_13
  | 14, _ => faStep1aCert_c_14
  | _ + 15, h => absurd h (by omega)

/-! ### Forced Antipode Step 1B: p(14) = 0 => -p(13) > -1/14 => S_13 = 0 -/

def faStep1bScale : ℕ := 113680
def faStep1bLb : ℤ := (-4494)
def faStep1bCert : BinTree BinoStep :=
  (.node
  (.node
    (.node (.node (.leaf (.ubHMcc 4 0 10 24024)) (.leaf (.eqDiag 4 80080))) (.node (.leaf (.ubHLePj 4 4 6 145145)) (.leaf (.ubHGe0 4 0 5 72072))))
    (.node (.node (.leaf (.ubHGe0 4 4 2 193050)) (.leaf (.ubHLePi 4 0 0 96096))) (.node (.leaf (.eqP1 1088780)) (.leaf (.ubHLePj 4 0 2 941265)))))
  (.node
    (.node (.node (.leaf (.ubHLePj 4 0 9 42900)) (.leaf (.ubHGe0 4 4 9 57200))) (.node (.leaf (.eqP0 (-342012))) (.leaf (.ubHLePi 4 4 1 240240))))
    (.node
      (.node (.leaf (.eqPFix 14 0 (-89496))) (.leaf (.ubHMcc 4 0 1 300300)))
      (.node (.leaf (.ubHMcc 4 4 6 85085)) (.node (.leaf (.ubHMcc 4 0 2 683865)) (.leaf (.ubHLePi 4 4 10 30030)))))))

theorem faStep1bScale_pos : 0 < faStep1bScale := by decide
theorem faStep1bLb_strict : ((-1) : ℤ) * (faStep1bScale : ℤ) < (14 : ℤ) * faStep1bLb := by decide
theorem faStep1bCert_u_ok :
    checkBinoBoundU 14 5 [(14, 0)] faStep1bCert 13 (-1) faStep1bScale faStep1bLb = true := by
  decide

private theorem faStep1bCert_c_0 : checkBinoCForJ 14 5 0 faStep1bCert = true := by decide
private theorem faStep1bCert_c_1 : checkBinoCForJ 14 5 1 faStep1bCert = true := by decide
private theorem faStep1bCert_c_2 : checkBinoCForJ 14 5 2 faStep1bCert = true := by decide
private theorem faStep1bCert_c_3 : checkBinoCForJ 14 5 3 faStep1bCert = true := by decide
private theorem faStep1bCert_c_4 : checkBinoCForJ 14 5 4 faStep1bCert = true := by decide
private theorem faStep1bCert_c_5 : checkBinoCForJ 14 5 5 faStep1bCert = true := by decide
private theorem faStep1bCert_c_6 : checkBinoCForJ 14 5 6 faStep1bCert = true := by decide
private theorem faStep1bCert_c_7 : checkBinoCForJ 14 5 7 faStep1bCert = true := by decide
private theorem faStep1bCert_c_8 : checkBinoCForJ 14 5 8 faStep1bCert = true := by decide
private theorem faStep1bCert_c_9 : checkBinoCForJ 14 5 9 faStep1bCert = true := by decide
private theorem faStep1bCert_c_10 : checkBinoCForJ 14 5 10 faStep1bCert = true := by decide
private theorem faStep1bCert_c_11 : checkBinoCForJ 14 5 11 faStep1bCert = true := by decide
private theorem faStep1bCert_c_12 : checkBinoCForJ 14 5 12 faStep1bCert = true := by decide
private theorem faStep1bCert_c_13 : checkBinoCForJ 14 5 13 faStep1bCert = true := by decide
private theorem faStep1bCert_c_14 : checkBinoCForJ 14 5 14 faStep1bCert = true := by decide

theorem faStep1bCert_c_ok : ∀ j ≤ 14, checkBinoCForJ 14 5 j faStep1bCert = true
  | 0, _ => faStep1bCert_c_0
  | 1, _ => faStep1bCert_c_1
  | 2, _ => faStep1bCert_c_2
  | 3, _ => faStep1bCert_c_3
  | 4, _ => faStep1bCert_c_4
  | 5, _ => faStep1bCert_c_5
  | 6, _ => faStep1bCert_c_6
  | 7, _ => faStep1bCert_c_7
  | 8, _ => faStep1bCert_c_8
  | 9, _ => faStep1bCert_c_9
  | 10, _ => faStep1bCert_c_10
  | 11, _ => faStep1bCert_c_11
  | 12, _ => faStep1bCert_c_12
  | 13, _ => faStep1bCert_c_13
  | 14, _ => faStep1bCert_c_14
  | _ + 15, h => absurd h (by omega)

/-! ### Forced Antipode Step 2A: p(2)=1, p(13)=0, p(14)=0 => p(3) > 223/364 => S_3 >= 224 -/

def faStep2aScale : ℕ := 2235848809914720
def faStep2aLb : ℤ := 1374743310540600
def faStep2aCert : BinTree BinoStep :=
  (.node
  (.node
    (.node
      (.node
        (.node
          (.node (.leaf (.eqSym 5 6 5 (-22451257125297))) (.node (.leaf (.eqSym 3 4 3 (-128925986389200))) (.leaf (.eqSym 5 6 1 67150315642410))))
          (.node (.leaf (.eqSym 6 7 6 1590568239260)) (.node (.leaf (.eqSym 4 6 1 (-455452366360992))) (.leaf (.eqSym 3 6 1 1211694563439360)))))
        (.node
          (.node (.leaf (.eqSym 6 7 3 (-22164262120000))) (.node (.leaf (.eqSym 4 5 4 (-39262906723040))) (.leaf (.eqDiag 7 3278972611200))))
          (.node (.node (.leaf (.eqSym 2 3 2 (-161413660453500))) (.leaf (.ubHLePj 7 3 7 814197384000))) (.node (.leaf (.eqSym 5 6 3 (-48762645651720))) (.leaf (.eqSym 6 7 0 2153099748800))))))
      (.node
        (.node
          (.node (.leaf (.eqDiag 3 (-3470785718400))) (.node (.leaf (.eqSym 4 6 3 73620028790880)) (.leaf (.ubHMcc 4 0 10 52811865506400))))
          (.node (.node (.leaf (.eqSym 3 6 3 (-74330782297200))) (.leaf (.ubHGe0 5 1 9 2307407902800))) (.node (.leaf (.ubHGe0 4 4 9 121680796451500)) (.leaf (.ubHLePi 6 0 0 234428473754046)))))
        (.node
          (.node (.leaf (.eqSym 3 4 1 736882927981200)) (.node (.leaf (.eqSym 3 7 0 68392580256000)) (.leaf (.ubHLePi 5 5 0 23093798407680))))
          (.node (.node (.leaf (.ubHLePi 4 0 0 268403519031648)) (.leaf (.ubHGe0 5 5 9 725693271303))) (.node (.leaf (.ubHGe0 6 6 7 9461112967020)) (.leaf (.eqSym 4 5 0 (-42391325464488))))))))
    (.node
      (.node
        (.node
          (.node (.leaf (.ubHGe0 3 2 11 4213025076000)) (.node (.leaf (.ubHGe0 5 0 5 95367729737280)) (.leaf (.ubHGe0 7 0 0 54177102124860))))
          (.node (.leaf (.ubHGe0 5 0 0 252794814231960)) (.node (.leaf (.ubHGe0 5 5 1 43204198957920)) (.leaf (.eqP1 159355106703650)))))
        (.node
          (.node (.leaf (.ubHGe0 7 6 7 199026027200)) (.node (.leaf (.eqB00 3 (-88123599624060))) (.leaf (.eqSym 6 7 5 (-4179546571200)))))
          (.node (.node (.leaf (.ubHGe0 6 2 3 25902607610880)) (.leaf (.ubHLePj 4 1 9 3934256726400))) (.node (.leaf (.eqSym 3 4 0 984223686345900)) (.leaf (.eqDiag 4 173892063144800))))))
      (.node
        (.node
          (.node (.leaf (.eqSym 5 7 5 43287350946840)) (.node (.leaf (.eqB01 3 (-100821393472800))) (.leaf (.eqSym 4 7 4 (-40387490243100)))))
          (.node (.node (.leaf (.eqSym 6 7 2 21847629804000)) (.leaf (.eqSym 5 6 0 (-3863208280932)))) (.node (.leaf (.eqDiag 6 4153179630600)) (.leaf (.eqSym 4 5 1 906107317555440)))))
        (.node
          (.node (.leaf (.ubHLePi 4 3 10 1497995510440)) (.node (.leaf (.eqSym 3 5 3 241405354990800)) (.leaf (.eqP0 1150903307202))))
          (.node (.node (.leaf (.eqSym 3 7 3 (-47550223921200))) (.leaf (.ubHLePj 5 0 8 6446777096760))) (.node (.leaf (.eqSym 4 5 3 (-290168000642520))) (.leaf (.eqSym 4 7 2 176680832328000))))))))
  (.node
    (.node
      (.node
        (.node
          (.node (.leaf (.eqSym 3 4 2 (-508554359313000))) (.node (.leaf (.eqB10 3 353106274280760)) (.leaf (.ubHLePi 7 6 0 19783965801600))))
          (.node (.leaf (.ubHGe0 5 2 3 13582323955200)) (.node (.leaf (.eqSym 4 7 0 (-32613128548000))) (.leaf (.ubHGe0 6 5 8 10078969442685)))))
        (.node
          (.node (.leaf (.ubHMcc 7 2 0 188848237277700)) (.node (.leaf (.ubHLePj 4 0 2 2020503216431700)) (.leaf (.eqSym 3 6 2 693316625215500))))
          (.node (.node (.leaf (.ubHLePj 3 1 1 498373090815600)) (.leaf (.eqSym 5 7 2 (-39895671816000)))) (.node (.leaf (.ubHMcc 4 2 0 412435440897480)) (.leaf (.ubHLePj 6 4 6 15886124654400))))))
      (.node
        (.node
          (.node (.leaf (.eqSym 4 5 2 300759517978920)) (.node (.leaf (.eqPFix 2 1 7943090803057410)) (.leaf (.eqSym 3 7 1 (-196058730067200)))))
          (.node (.node (.leaf (.eqSym 3 5 0 (-677780560416960))) (.leaf (.eqSym 5 6 4 (-40203732666240)))) (.node (.leaf (.eqSym 4 6 0 62301884304660)) (.leaf (.ubHLePi 2 2 1 161413660453500)))))
        (.node
          (.node (.leaf (.ubHLePi 4 4 1 489925583347200)) (.node (.leaf (.ubHLePj 5 2 0 179710917085700)) (.leaf (.eqSym 3 7 2 (-341962901280000)))))
          (.node (.node (.leaf (.ubHLePj 4 4 6 123126484080600)) (.leaf (.ubHGe0 4 4 2 377216230891500))) (.node (.leaf (.ubHMcc 5 0 2 1394258397151620)) (.leaf (.eqSym 4 7 3 86123989952000)))))))
    (.node
      (.node
        (.node
          (.node (.leaf (.ubHMcc 3 0 2 563780699281800)) (.node (.leaf (.eqSym 3 5 1 (-1897785577888200))) (.leaf (.ubHLePj 4 1 0 267095368892352))))
          (.node (.leaf (.eqSym 4 7 1 15198351168000)) (.node (.leaf (.ubHLePj 6 0 2 380174412978360)) (.leaf (.ubHLePi 3 3 10 5930851898400)))))
        (.node
          (.node (.leaf (.ubHMcc 5 1 1 1320294078353250)) (.node (.leaf (.ubHGe0 5 2 9 48416688320)) (.leaf (.eqSym 5 6 2 174575013352740))))
          (.node (.node (.leaf (.ubHLePj 7 0 1 90430189449600)) (.leaf (.ubHLePj 5 0 1 1019665486423584))) (.node (.leaf (.ubHLePj 5 1 0 263772910280880)) (.leaf (.ubHMcc 6 1 0 544187813636610))))))
      (.node
        (.node
          (.node (.leaf (.ubHLePj 4 0 9 93173639559000)) (.node (.leaf (.ubHMcc 4 0 1 1332342253462220)) (.leaf (.ubHMcc 6 0 1 559682767309380))))
          (.node (.node (.leaf (.ubHMcc 7 1 1 359061046344000)) (.leaf (.eqSym 4 6 4 76571710099170))) (.node (.leaf (.eqSym 4 6 2 (-573559268722440))) (.leaf (.ubHLePj 6 2 0 277905494874150)))))
        (.node
          (.node (.leaf (.ubHLePj 7 1 0 184998479625960)) (.node (.leaf (.ubHLePi 6 6 8 10658267506458)) (.leaf (.ubHLePi 5 4 9 940825943200))))
          (.node (.node (.leaf (.ubHLePi 4 4 10 62815709926970)) (.leaf (.ubPLo 13 25081127484050))) (.node (.leaf (.ubHLePj 6 1 1 1375773067468800)) (.leaf (.eqPFix 14 0 (-87962387129500))))))))))

theorem faStep2aScale_pos : 0 < faStep2aScale := by decide
theorem faStep2aLb_strict : (223 : ℤ) * (faStep2aScale : ℤ) < (364 : ℤ) * faStep2aLb := by decide
theorem faStep2aCert_u_ok :
    checkBinoBoundU 14 5 [(2, 1), (13, 0), (14, 0)] faStep2aCert 3 1 faStep2aScale faStep2aLb = true := by
  decide

private theorem faStep2aCert_c_0 : checkBinoCForJ 14 5 0 faStep2aCert = true := by decide
private theorem faStep2aCert_c_1 : checkBinoCForJ 14 5 1 faStep2aCert = true := by decide
private theorem faStep2aCert_c_2 : checkBinoCForJ 14 5 2 faStep2aCert = true := by decide
private theorem faStep2aCert_c_3 : checkBinoCForJ 14 5 3 faStep2aCert = true := by decide
private theorem faStep2aCert_c_4 : checkBinoCForJ 14 5 4 faStep2aCert = true := by decide
private theorem faStep2aCert_c_5 : checkBinoCForJ 14 5 5 faStep2aCert = true := by decide
private theorem faStep2aCert_c_6 : checkBinoCForJ 14 5 6 faStep2aCert = true := by decide
private theorem faStep2aCert_c_7 : checkBinoCForJ 14 5 7 faStep2aCert = true := by decide
private theorem faStep2aCert_c_8 : checkBinoCForJ 14 5 8 faStep2aCert = true := by decide
private theorem faStep2aCert_c_9 : checkBinoCForJ 14 5 9 faStep2aCert = true := by decide
private theorem faStep2aCert_c_10 : checkBinoCForJ 14 5 10 faStep2aCert = true := by decide
private theorem faStep2aCert_c_11 : checkBinoCForJ 14 5 11 faStep2aCert = true := by decide
private theorem faStep2aCert_c_12 : checkBinoCForJ 14 5 12 faStep2aCert = true := by decide
private theorem faStep2aCert_c_13 : checkBinoCForJ 14 5 13 faStep2aCert = true := by decide
private theorem faStep2aCert_c_14 : checkBinoCForJ 14 5 14 faStep2aCert = true := by decide

theorem faStep2aCert_c_ok : ∀ j ≤ 14, checkBinoCForJ 14 5 j faStep2aCert = true
  | 0, _ => faStep2aCert_c_0
  | 1, _ => faStep2aCert_c_1
  | 2, _ => faStep2aCert_c_2
  | 3, _ => faStep2aCert_c_3
  | 4, _ => faStep2aCert_c_4
  | 5, _ => faStep2aCert_c_5
  | 6, _ => faStep2aCert_c_6
  | 7, _ => faStep2aCert_c_7
  | 8, _ => faStep2aCert_c_8
  | 9, _ => faStep2aCert_c_9
  | 10, _ => faStep2aCert_c_10
  | 11, _ => faStep2aCert_c_11
  | 12, _ => faStep2aCert_c_12
  | 13, _ => faStep2aCert_c_13
  | 14, _ => faStep2aCert_c_14
  | _ + 15, h => absurd h (by omega)

/-! ### Forced Antipode Step 2B: p(2)=1, p(13)=0, p(14)=0 => -p(3) > -225/364 => S_3 <= 224 -/

def faStep2bScale : ℕ := 2545166824200
def faStep2bLb : ℤ := (-1570504308450)
def faStep2bCert : BinTree BinoStep :=
  (.node
  (.node
    (.node
      (.node
        (.node
          (.node (.leaf (.eqSym 5 6 5 (-514503209220))) (.node (.leaf (.eqSym 3 4 3 1745609065200)) (.leaf (.eqSym 5 6 1 17893572136440))))
          (.node (.leaf (.eqSym 6 7 6 (-361408149245))) (.node (.leaf (.eqSym 4 6 1 (-7825984606440))) (.leaf (.eqSym 3 6 1 (-10536132166560))))))
        (.node
          (.node (.leaf (.eqSym 6 7 1 3180707576046)) (.node (.leaf (.eqSym 4 5 4 (-1797378007425))) (.leaf (.eqDiag 7 91576914000))))
          (.node (.leaf (.eqSym 2 3 2 35391414240)) (.node (.leaf (.eqSym 5 6 3 4715079669300)) (.leaf (.eqSym 6 7 3 (-922859537600)))))))
      (.node
        (.node
          (.node (.leaf (.eqDiag 3 355296942000)) (.node (.leaf (.eqSym 4 6 3 (-9815819013000))) (.leaf (.ubHGe0 7 7 7 31259685600))))
          (.node (.leaf (.ubHMcc 4 0 10 103134806775)) (.node (.leaf (.eqSym 3 6 3 2394451659600)) (.leaf (.ubHGe0 5 4 9 148776437760)))))
        (.node
          (.node (.leaf (.eqSym 3 4 1 (-15800787802800))) (.node (.leaf (.ubHLePj 5 0 9 43425181800)) (.leaf (.ubHLePi 6 0 0 3271152103362))))
          (.node (.node (.leaf (.ubHLePj 7 7 2 111664753200)) (.leaf (.eqSym 6 7 0 (-815148305114)))) (.node (.leaf (.eqSym 3 7 0 (-587908240920))) (.leaf (.eqDiag 5 325688863500)))))))
    (.node
      (.node
        (.node
          (.node (.leaf (.eqSym 4 5 0 (-781099684365))) (.node (.leaf (.ubHLePj 4 4 6 180938257500)) (.leaf (.ubHGe0 6 5 8 89435586240))))
          (.node (.leaf (.eqP1 14052660252554)) (.node (.leaf (.ubHGe0 7 0 0 1346445726912)) (.leaf (.ubHGe0 5 0 0 2070189100980)))))
        (.node
          (.node (.leaf (.ubHGe0 7 5 0 124071948000)) (.node (.leaf (.ubHGe0 4 0 0 1774491678960)) (.leaf (.eqB00 3 (-3435810618240)))))
          (.node (.node (.leaf (.ubHLePi 3 2 11 11059816950)) (.leaf (.ubHLePj 3 0 2 15304572803520))) (.node (.leaf (.eqSym 5 7 5 929086998840)) (.leaf (.ubHGe0 6 0 7 31017987000))))))
      (.node
        (.node
          (.node (.leaf (.eqSym 3 4 0 (-11929854736800))) (.node (.leaf (.ubHLePi 4 4 0 313626313000)) (.leaf (.eqSym 6 7 5 109960820970))))
          (.node (.leaf (.eqSym 5 6 0 (-2814813704703))) (.node (.leaf (.ubHLePi 6 6 0 244266647625)) (.leaf (.eqSym 4 5 2 (-25073048950950))))))
        (.node
          (.node (.leaf (.eqP0 (-3068389552932))) (.node (.leaf (.ubHMcc 6 6 4 54281477250)) (.leaf (.eqSym 3 7 3 (-679718239200)))))
          (.node (.node (.leaf (.eqSym 4 7 4 (-1893878411425))) (.leaf (.eqSym 3 5 3 (-3105045543600)))) (.node (.leaf (.ubHLePj 5 0 2 11093821230492)) (.leaf (.eqSym 5 7 1 (-10173260097000)))))))))
  (.node
    (.node
      (.node
        (.node
          (.node (.leaf (.eqSym 4 7 0 (-367161539745))) (.node (.leaf (.eqB10 3 1950858950040)) (.leaf (.eqSym 4 5 3 7820125212900))))
          (.node (.leaf (.eqSym 3 5 2 121657986450)) (.node (.leaf (.eqSym 4 7 2 (-14493916226790))) (.leaf (.ubHGe0 6 0 6 32568886350)))))
        (.node
          (.node (.leaf (.eqPFix 14 0 (-207614308500))) (.node (.leaf (.ubHLePj 3 1 1 5579123069520)) (.leaf (.eqSym 5 7 2 12173427376110))))
          (.node (.node (.leaf (.ubHLePj 4 2 0 2644783181040)) (.leaf (.ubHGe0 5 5 8 88894926120))) (.node (.leaf (.ubHMcc 7 2 0 3528795029760)) (.leaf (.eqSym 4 7 1 6300474520340))))))
      (.node
        (.node
          (.node (.leaf (.eqSym 6 7 2 (-2193721394865))) (.node (.leaf (.eqSym 3 5 0 6862062867660)) (.leaf (.eqSym 3 7 2 (-97326389160)))))
          (.node (.leaf (.eqPFix 2 1 45345865527144)) (.node (.leaf (.eqSym 5 6 4 (-1859120738475))) (.leaf (.eqSym 3 5 1 20874016963800)))))
        (.node
          (.node (.leaf (.eqSym 3 7 1 1834638886080)) (.node (.leaf (.eqB01 3 13084683311700)) (.leaf (.eqSym 5 7 0 1885162006728))))
          (.node (.node (.leaf (.ubHLePj 4 0 1 11469813304950)) (.leaf (.eqSym 4 6 4 3196691848350))) (.node (.leaf (.ubHMcc 5 2 0 7820645692860)) (.leaf (.ubHLePj 4 3 0 289501212000)))))))
    (.node
      (.node
        (.node
          (.node (.leaf (.ubHMcc 6 0 2 2369757576186)) (.node (.leaf (.ubHLePi 7 6 7 35229347010)) (.leaf (.ubHMcc 2 2 1 35391414240))))
          (.node (.leaf (.ubHMcc 4 1 1 8298112062240)) (.node (.leaf (.eqSym 4 7 3 3451801653300)) (.leaf (.ubHLePj 7 0 2 18776197440)))))
        (.node
          (.node (.leaf (.ubHMcc 7 7 3 62035974000)) (.node (.leaf (.ubHMcc 5 0 1 2056442430042)) (.leaf (.ubHMcc 4 1 0 483068746160))))
          (.node (.node (.leaf (.ubHLePj 6 1 1 6451920899424)) (.leaf (.ubHLePj 4 0 9 142165773750))) (.node (.leaf (.ubHLePj 5 1 0 7659608016060)) (.leaf (.ubHMcc 6 1 0 9566144668080))))))
      (.node
        (.node
          (.node (.leaf (.ubHMcc 7 1 1 3148629644160)) (.node (.leaf (.eqSym 4 5 1 (-5494096908300))) (.leaf (.eqSym 5 6 2 (-29304172647750)))))
          (.node (.leaf (.ubHLePi 6 6 7 38232214020)) (.node (.leaf (.ubHMcc 6 0 1 2926644460740)) (.leaf (.ubHLePj 6 2 0 8474159633940)))))
        (.node
          (.node (.leaf (.ubHLePj 7 0 1 1491620886756)) (.node (.leaf (.ubHLePj 7 1 0 3939207568296)) (.leaf (.ubHMcc 4 0 2 20515946105655))))
          (.node (.node (.leaf (.ubHLePi 7 7 6 15269477080)) (.leaf (.ubHLePi 6 6 8 44019357525))) (.node (.leaf (.ubHLePi 5 4 9 210519168810)) (.leaf (.eqSym 4 6 2 36922181996700)))))))))

theorem faStep2bScale_pos : 0 < faStep2bScale := by decide
theorem faStep2bLb_strict : ((-225) : ℤ) * (faStep2bScale : ℤ) < (364 : ℤ) * faStep2bLb := by decide
theorem faStep2bCert_u_ok :
    checkBinoBoundU 14 5 [(2, 1), (13, 0), (14, 0)] faStep2bCert 3 (-1) faStep2bScale faStep2bLb = true := by
  decide

private theorem faStep2bCert_c_0 : checkBinoCForJ 14 5 0 faStep2bCert = true := by decide
private theorem faStep2bCert_c_1 : checkBinoCForJ 14 5 1 faStep2bCert = true := by decide
private theorem faStep2bCert_c_2 : checkBinoCForJ 14 5 2 faStep2bCert = true := by decide
private theorem faStep2bCert_c_3 : checkBinoCForJ 14 5 3 faStep2bCert = true := by decide
private theorem faStep2bCert_c_4 : checkBinoCForJ 14 5 4 faStep2bCert = true := by decide
private theorem faStep2bCert_c_5 : checkBinoCForJ 14 5 5 faStep2bCert = true := by decide
private theorem faStep2bCert_c_6 : checkBinoCForJ 14 5 6 faStep2bCert = true := by decide
private theorem faStep2bCert_c_7 : checkBinoCForJ 14 5 7 faStep2bCert = true := by decide
private theorem faStep2bCert_c_8 : checkBinoCForJ 14 5 8 faStep2bCert = true := by decide
private theorem faStep2bCert_c_9 : checkBinoCForJ 14 5 9 faStep2bCert = true := by decide
private theorem faStep2bCert_c_10 : checkBinoCForJ 14 5 10 faStep2bCert = true := by decide
private theorem faStep2bCert_c_11 : checkBinoCForJ 14 5 11 faStep2bCert = true := by decide
private theorem faStep2bCert_c_12 : checkBinoCForJ 14 5 12 faStep2bCert = true := by decide
private theorem faStep2bCert_c_13 : checkBinoCForJ 14 5 13 faStep2bCert = true := by decide
private theorem faStep2bCert_c_14 : checkBinoCForJ 14 5 14 faStep2bCert = true := by decide

theorem faStep2bCert_c_ok : ∀ j ≤ 14, checkBinoCForJ 14 5 j faStep2bCert = true
  | 0, _ => faStep2bCert_c_0
  | 1, _ => faStep2bCert_c_1
  | 2, _ => faStep2bCert_c_2
  | 3, _ => faStep2bCert_c_3
  | 4, _ => faStep2bCert_c_4
  | 5, _ => faStep2bCert_c_5
  | 6, _ => faStep2bCert_c_6
  | 7, _ => faStep2bCert_c_7
  | 8, _ => faStep2bCert_c_8
  | 9, _ => faStep2bCert_c_9
  | 10, _ => faStep2bCert_c_10
  | 11, _ => faStep2bCert_c_11
  | 12, _ => faStep2bCert_c_12
  | 13, _ => faStep2bCert_c_13
  | 14, _ => faStep2bCert_c_14
  | _ + 15, h => absurd h (by omega)

/-! ### Forced Antipode Step 3: Exact Integer PSD+Binomial Rigidity Bound -/

def faSProfile : ℕ → ℕ
  | 0 => 0
  | 1 => 14
  | 2 => 91
  | 3 => 224
  | 4 => 231
  | 5 => 84
  | 6 => 294
  | 7 => 1176
  | 8 => 1974
  | 9 => 1806
  | 10 => 959
  | 11 => 280
  | 12 => 35
  | 13 => 0
  | 14 => 0
  | _ => 0

def faStep3TargetM : List (ℕ × ℕ × ℕ × ℤ) := [(3, 4, 3, 1), (3, 3, 2, -1)]
def faStep3Scale : ℕ := 223382910008790520457933215913684775932124244800
def faStep3Lb : ℤ := (-28641364839580918862296472597621311657826844000)
def faStep3Cert : BinTree PsdBinoStep :=
  (.node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (.eqSym 7 8 7 4375301991866831243063956429944372985758480960)) (.node (.leaf (.eqSym 5 6 5 (-53825977148148159571858251296455566556745345760))) (.leaf (.eqSym 3 4 3 41494169579786234170270890508326166896332205900))))
            (.node (.leaf (.eqSym 9 10 9 (-1213143279932724482339235781328290589906421600))) (.node (.leaf (.eqSym 6 8 1 (-8755750135483278223020826167530268175563192000))) (.leaf (.eqSym 4 6 1 (-1522440680128413081361127201837375947025847230400))))))
          (.node
            (.node (.leaf (.eqSym 8 9 6 (-3364039121074309107140553637869177319883546880))) (.node (.leaf (.eqSym 5 6 3 (-201281314683248176170066046719554545671619684800))) (.leaf (.eqSym 3 6 1 4832089096652962732475708581293334562754656863200))))
            (.node (.node (.leaf (.eqSym 4 5 4 156817648851740743659679892855260379888573253600)) (.leaf (.ubPsd 2 [(1, 6), (2, 27), (3, 31), (4, (-23)), (5, (-50)), (6, 61), (7, 200), (8, 190), (9, 83), (10, 14)] 4417550918364854092815229246087478400))) (.node (.leaf (.ubPsd 3 [(0, (-19)), (1, (-100)), (2, (-200)), (3, (-177)), (4, (-38)), (5, 38), (6, 15), (7, (-8)), (8, (-4))] 173066485755996637652081694768808500000)) (.leaf (.ubMLo0 4 13 3 1482947081311487218512214682289528325605269998800))))))
        (.node
          (.node
            (.node (.leaf (.eqSym 5 7 1 (-5036171064618473585164522080507766968792000000))) (.node (.leaf (.eqSym 10 11 10 125301286760128932232324365926929173089339600)) (.leaf (.ubMMcc 2 12 1 62406879992990483784568785711397395970375680))))
            (.node (.leaf (.ubMLePj 2 11 1 9575543785960874906286923524949585814429675720)) (.node (.leaf (.ubMMcc 2 10 1 462300676386632038664038855916948261320000)) (.leaf (.ubMLePj 2 9 1 332605582556811589204897951503750553404130800)))))
          (.node
            (.node (.leaf (.ubMMcc 2 8 1 28412868922085151201750455450740255071854400)) (.node (.leaf (.ubMMcc 2 7 1 332734026159533634605042386428128026421100)) (.leaf (.ubMLePj 2 6 1 2990557430111507183830463506387307690544720000))))
            (.node (.node (.leaf (.eqSym 6 7 5 24013353420926947883311743336032268615810610080)) (.leaf (.ubMLePj 2 5 1 1418229850770463156873222242136917369905382600))) (.node (.leaf (.eqSym 12 13 11 (-4959067774983093122023612081843388789102361360))) (.leaf (.ubMMcc 2 4 1 133562760953984730688390957167926867646732000)))))))
      (.node
        (.node
          (.node
            (.node (.leaf (.eqSym 8 9 8 19020152811183611761263268801442674548541947600)) (.node (.leaf (.eqSym 4 9 4 37904182981112678120868609311828735804238357336)) (.leaf (.eqSym 3 8 3 307568001839841267414207056812322492164673431680))))
            (.node (.leaf (.eqHyp 9 9 3261282504664848063042341456343964177800)) (.node (.leaf (.eqSym 11 12 11 661063081490938588722882622131466751922225720)) (.leaf (.ubMMcc 2 3 1 1692089520583359696974174440763010898254153900)))))
          (.node
            (.node (.leaf (.ubMLePi 6 10 2 2122537796179751347064079749042066532171000)) (.node (.leaf (.ubMLePi 5 9 0 5850013403297082175513574971914196652583968)) (.leaf (.ubMLo0 2 13 1 1026120545906590668710894265013430607661582724160))))
            (.node (.node (.leaf (.ubMLo0 6 7 0 12811442485689809703831647202988167767245679376)) (.leaf (.ubMLo0 6 8 0 1552387687324761945244215057616747645141506450))) (.node (.leaf (.eqSym 4 10 1 25031446577614778390843932617286363163199552000)) (.leaf (.eqSym 3 10 1 (-131735303796144781501940095555254579649395702000)))))))
        (.node
          (.node
            (.node (.leaf (.ubMLo0 4 14 4 82172936769614386815596527069082282827148048508)) (.node (.leaf (.ubMLePi 5 10 5 24213856789856122122994661514084798433494888)) (.leaf (.eqHyp 4 11 (-7833108044686175414359111222752970847907585)))))
            (.node (.leaf (.eqSym 6 11 4 9403794007381227400454489288094483197535633600)) (.node (.leaf (.eqSym 5 9 0 11901130624761510512675726692671978844652151776)) (.leaf (.eqHyp 4 12 5671251365564068862564847519494795789554725)))))
          (.node
            (.node (.leaf (.eqSym 4 5 0 (-2279372044272017053895317813366676580523445345184))) (.node (.leaf (.eqDiag 7 2950571995122954820056416635245193888762480)) (.leaf (.ubMMcc 4 10 0 20150306488766819270971347001035861832938))))
            (.node (.node (.leaf (.ubMLo0 5 13 5 404819627631349958697545989203576022978371971040)) (.leaf (.eqSym 5 8 5 (-8973112174214919304986861777480607209595320480)))) (.node (.leaf (.eqHyp 10 10 388363604219441466272252248591338400000)) (.leaf (.eqHyp 11 11 247388621175152321440409094279713735190150))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (.eqDiag 3 309230417943680380759862404009469936642760440)) (.node (.leaf (.eqHyp 4 9 (-186358278043794857387715624556532513601360))) (.leaf (.eqDiag 5 (-8630808229211119655436646519448769936609600)))))
            (.node (.leaf (.eqSym 3 7 0 404707864162849089936723238684720945695595200)) (.node (.leaf (.eqSym 5 12 5 (-4011390895820013904763190755200587575795255520))) (.leaf (.ubMMcc 1 11 1 752700213904641435928059355175268644859268170)))))
          (.node
            (.node (.leaf (.ubMLePj 1 8 1 1414175153954087042658195178837913827431804000)) (.node (.leaf (.ubMLePj 1 7 1 14202136438139977650202369028865843274137380)) (.leaf (.ubMLePj 1 8 0 1134104636532025947165059815517950090376891040))))
            (.node (.node (.leaf (.ubMLePj 1 7 0 11884148682694634250751863406523043344173740)) (.leaf (.ubMMcc 1 9 1 18529805349789782185971117656740705167248418))) (.node (.leaf (.ubMLePj 1 12 1 11780167302440890810219279795060827486968045520)) (.leaf (.eqSym 7 9 7 (-1060025777962628368344332837331395134713600000)))))))
        (.node
          (.node
            (.node (.leaf (.ubMLo0 1 13 1 202769732199330200973565573793722302407416706400)) (.node (.leaf (.ubMMcc 1 6 0 108954932287891745546510105267309171045322320)) (.leaf (.ubMMcc 1 6 1 75295729605927471289965993210645447630774480))))
            (.node (.leaf (.ubMLePj 1 12 0 1698408113696534246203729369565954770579635600)) (.node (.leaf (.ubMMcc 1 10 1 6609753138145451503004120863998712509571600)) (.leaf (.ubMMcc 1 5 0 145566331395236998804742768116819367766893208)))))
          (.node
            (.node (.leaf (.ubMLePj 1 4 0 18919455656744254577891765940921137249522569980)) (.node (.leaf (.ubMLePj 1 3 0 163799995331016861345453538307317342896813996360)) (.leaf (.ubMMcc 1 11 0 224045016292014787994928809616895853344475700))))
            (.node (.node (.leaf (.ubMMcc 1 5 1 38486275064940225828608010382681146947406600)) (.leaf (.ubMLePj 1 13 0 15747362892965600350264401732582197876195796720))) (.node (.leaf (.ubMLePj 1 10 0 36507750068740754332713295720147407226758400)) (.leaf (.ubMLePj 1 4 1 4871477276058400534243998228188968544867649600)))))))
      (.node
        (.node
          (.node
            (.node (.leaf (.ubMMcc 1 9 0 9886048355535864383919413405461107263678100)) (.node (.leaf (.eqHyp 6 6 85665495860892696168590962210745970243600)) (.leaf (.eqSym 6 7 0 (-11444647439239889749310863917801042517609199376)))))
            (.node (.leaf (.ubMLePi 6 9 6 10778316310547525521724237700324217772241768)) (.node (.leaf (.eqHyp 4 8 1367330233780572770207142954802883906014500)) (.leaf (.eqDiag 6 3131052010661935062314002482006939017474480)))))
          (.node
            (.node (.leaf (.eqHyp 4 7 51172488890211382580690303635967832000000)) (.node (.leaf (.eqSym 3 5 3 (-522007007626008884808914657498592256177215829200))) (.leaf (.eqHyp 12 12 (-1135575826713324893579775841498936661219745)))))
            (.node (.node (.leaf (.ubMLePj 1 3 1 49730914863564334996225389120736135646738973120)) (.leaf (.ubMLo0 5 6 4 13019388056255192056236176337896635158955488000))) (.node (.leaf (.eqSym 4 9 0 9377868841710199295884477690318992600884689100)) (.leaf (.eqHyp 4 10 213801453763455638471921821208638165044600))))))
        (.node
          (.node
            (.node (.leaf (.eqSym 4 5 2 740075575307314397100563439862309179974494627200)) (.node (.leaf (.ubMMcc 9 11 9 137180419547381354495850888050432409766050)) (.leaf (.eqSym 3 4 0 (-13737320382429829692878454995983256304417523024800)))))
            (.node (.leaf (.eqHyp 8 8 (-12751963859547100036197351377300733547740))) (.node (.leaf (.eqSym 5 6 0 (-324346219372296029153897111208884654367330658176))) (.leaf (.eqSym 4 7 4 (-31273050551574551959882072056505416082597852800))))))
          (.node
            (.node (.leaf (.eqDiag 4 50039367607322807564534890273463854375605688)) (.node (.leaf (.ubMMcc 2 12 0 2692526019019083071136156045353988500307720)) (.leaf (.ubMLePj 2 11 0 955919806723984879020871828337274278515475100))))
            (.node (.node (.leaf (.ubMLePi 9 9 9 3559498454850616529559148464021597413442228)) (.leaf (.eqSym 3 4 1 (-9058401272284544999317982090203736042552151481980)))) (.node (.leaf (.eqSym 5 10 1 6380204770904020921709831648988602477227026000)) (.leaf (.ubMLo0 3 13 3 1498336507973112157455629770921939292305499302080)))))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (.eqSym 9 11 6 2096206040300227820118539742278545453843453440)) (.node (.leaf (.ubMLo0 0 8 0 1548827896912851473772504130718037291439348881480)) (.leaf (.ubMLo0 0 7 0 15943870501330096210559299769118204035785218240))))
            (.node (.leaf (.ubMLePi 0 9 0 163399307389488428527360155499094534121680433000)) (.node (.leaf (.ubMLePi 0 6 0 1481988110499083075313129625181425071383016995454)) (.leaf (.ubMLePi 0 10 0 12917396363324857098606975949105403223069241212)))))
          (.node
            (.node (.leaf (.ubMLePi 0 5 0 941832715568465970863139380622556046939825304160)) (.node (.leaf (.eqDiag 8 1222668701069376347422974646894849119276420)) (.leaf (.eqSym 8 13 8 (-11383302537233872453213527326400986328027769680)))))
            (.node (.node (.leaf (.ubMLo0 4 6 4 218676865490572661092193261406014209914003502800)) (.leaf (.ubMLo0 0 4 0 5365622545335247101312044750341797021296782668728))) (.node (.leaf (.ubMLePi 0 11 0 1024190528432155458399870955650820251259126839000)) (.leaf (.ubMLo0 0 12 0 262438365583501121403310285650495440464654110690))))))
        (.node
          (.node
            (.node (.leaf (.ubMLePi 0 13 0 6404038828164422835072532779541501497400032240)) (.node (.leaf (.ubMLo0 0 3 0 15703200261456699316769609162121884662568096230800)) (.leaf (.eqSym 4 5 1 1761706429884156968410792032846687453130898740800))))
            (.node (.leaf (.ubMMcc 2 8 0 9537799934594262028905661503847865228944200)) (.node (.leaf (.ubMLePj 10 12 10 153496826097414628803999831818040035355268920)) (.leaf (.ubMMcc 2 7 0 144232208236569456852637387125012670800000)))))
          (.node
            (.node (.leaf (.ubMLePj 2 6 0 1606468498101778292780641925225928887321531312)) (.node (.leaf (.ubMMcc 2 7 2 177290903838109000327798529400603207320820)) (.leaf (.ubMLePj 2 9 0 99049681892598651535003603445278081398470400))))
            (.node (.node (.leaf (.eqSym 9 11 9 1630908582592794490614140113368389296491417600)) (.leaf (.ubMLePj 5 13 4 33329987357299466948569639195032313778091606000))) (.node (.leaf (.ubMMcc 2 8 2 15390471641497043593562859736640245252137120)) (.leaf (.ubMLePj 2 5 2 482712795347069289272058442143198902494501200)))))))
      (.node
        (.node
          (.node
            (.node (.leaf (.ubMLePj 2 5 0 3702578165625553849756780549690297604032246320)) (.node (.leaf (.eqSym 3 11 0 3740268185633657852177044419677631510815757120)) (.leaf (.ubMLePj 2 10 2 177318338587690371309306797849656212995217900))))
            (.node (.leaf (.ubMMcc 2 10 0 606354504151745753109091374207194532942000)) (.node (.leaf (.eqSym 3 4 2 (-2829548802437321229034156566591124890162581996400))) (.leaf (.ubMLePj 2 11 2 14983604859564172807239447843864646984552360350)))))
          (.node
            (.node (.leaf (.eqSym 5 7 2 (-31267614592009570359570995391725236237344000000))) (.node (.leaf (.ubMLePj 2 9 2 307189601958164331430547854902920789801901540)) (.leaf (.ubMMcc 2 4 0 273286183661082091592485994688497945095487850))))
            (.node (.node (.leaf (.ubMMcc 2 12 2 197010094965710983116708436340415375791415960)) (.leaf (.ubMLePi 6 7 6 12545640435005790810794043312286552524173280))) (.node (.leaf (.eqSym 6 8 0 125014259288149397751341027571308330554702470)) (.leaf (.eqSym 5 7 4 (-40471796509572975007619508600953376146890216800)))))))
        (.node
          (.node
            (.node (.leaf (.ubMMcc 2 4 2 17770615243378157277497442959851306799601000)) (.node (.leaf (.ubMLePj 2 6 2 688964538685180760305054601501786422618730400)) (.leaf (.eqDiag 11 95485299885801800365650621348601421743056120))))
            (.node (.leaf (.eqHyp 4 5 (-2792596573905787188406212003392765732141440))) (.node (.leaf (.ubMLePi 4 9 0 18582755129487642577194705872571492453354700)) (.leaf (.ubMMcc 2 3 0 2571888391481412173297068274794532880495267900)))))
          (.node
            (.node (.leaf (.eqDiag 12 31109443280702030213357206497748178867517760)) (.node (.leaf (.ubMLePj 4 5 4 71498924137631852097435876064349514546994000)) (.leaf (.ubMMcc 2 3 2 153860570854534131849848828821309610476929300))))
            (.node (.node (.leaf (.eqSym 3 5 2 (-5247137057790385778147186222887305553671532232400))) (.leaf (.eqSym 11 13 10 10014819946412444131179842551137003301414579680))) (.node (.leaf (.eqHyp 4 6 (-1482060580364928014416995719032967257834200))) (.leaf (.eqSym 11 12 10 2529082019814768072765454918305539727478458900))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (.ubMLePi 10 10 10 724317521767929077687702842959385747494012)) (.node (.leaf (.eqSym 8 10 8 (-23290434736195977769066050450215090660880542400))) (.leaf (.eqSym 5 7 5 49725946039321053300568452447578048257052590560))))
            (.node (.leaf (.eqSym 4 14 4 (-82172936769614386815596527069082282827148048508))) (.node (.leaf (.ubMMcc 8 10 8 9891179228067467132926799609503823479500)) (.leaf (.eqSym 4 8 1 173137216633089528460715532757045742965706056320)))))
          (.node
            (.node (.leaf (.eqSym 5 7 0 (-383866630697127137231950863191442438482880000))) (.node (.leaf (.eqSym 5 9 1 6662528847518327076543152944469409571741351200)) (.leaf (.ubMLePj 3 13 2 130502891134699735432042043198974956044224378800))))
            (.node (.node (.leaf (.eqSym 4 8 2 160391623612495044511829330552341137861031676400)) (.leaf (.eqHyp 3 7 (-176951088759992424034639387667030379069960)))) (.node (.leaf (.ubMLePj 2 13 2 61490826134858235719690874331677432709710300000)) (.leaf (.eqSym 4 6 0 811379249788682784381971655909719358701973583620))))))
        (.node
          (.node
            (.node (.leaf (.eqSym 3 8 2 569063592370848581987571449152126701287781922560)) (.node (.leaf (.eqHyp 3 10 312416580381331831043544670674038653824300)) (.leaf (.eqHyp 3 12 (-48776478417879595800754295561788497473396235)))))
            (.node (.leaf (.eqSym 4 7 1 (-4657711776216145454327328649861474687833600000))) (.node (.leaf (.eqSym 5 10 2 (-13385938662736980191457896936578463777193948000))) (.leaf (.eqSym 3 12 3 (-105301391132386598273636147989596702152635041100))))))
          (.node
            (.node (.leaf (.eqSym 4 8 0 10235415338430512786929869682948973917032026700)) (.node (.leaf (.eqSym 8 12 8 19047974805035786423081064047256982798206184800)) (.leaf (.eqSym 4 6 4 (-115600492180331127149797257597580356027984288600)))))
            (.node (.node (.leaf (.eqSym 5 10 4 28339228037843353848336421663225543163801316000)) (.leaf (.eqSym 4 11 1 (-1060484520815102212243394863913616333561313500)))) (.node (.leaf (.eqSym 4 10 3 (-192843811263493743689515323417834977928832320000))) (.leaf (.eqSym 4 6 2 (-894781983778580703693850085962893166553744503200))))))))
      (.node
        (.node
          (.node
            (.node (.leaf (.eqSym 4 9 1 (-36692870886991066181369327924974038861826161600))) (.node (.leaf (.eqSym 8 12 7 (-3450713071628132103680491563310847025682831680))) (.leaf (.eqSym 3 7 1 (-17049027337869924705152350136900546359422500160)))))
            (.node (.leaf (.eqHyp 3 9 1728527910107289231731685091196612611738740)) (.node (.leaf (.eqSym 3 6 2 1956019963306258819627740792128224290186846144000)) (.leaf (.eqSym 4 10 0 (-21513448060168920622933082909776756876271906538))))))
          (.node
            (.node (.leaf (.ubMLePj 10 11 10 315485183712196922588591595075020057956261250)) (.node (.leaf (.eqSym 3 6 0 276120217538049642661108607292934897210519802640)) (.leaf (.eqSym 3 9 2 (-81005413790085861147823869276104986155267952800)))))
            (.node (.node (.leaf (.eqSym 3 12 1 (-1237404662408133055111455615544437596462534340))) (.leaf (.eqHyp 3 5 41324816451925540839531132713225133687952980))) (.node (.leaf (.eqSym 3 10 3 58913193809214940405606924619088029144063952000)) (.leaf (.eqSym 3 8 0 (-47667908861334488221565682051535343052631226400)))))))
        (.node
          (.node
            (.node (.leaf (.eqSym 4 11 3 191278031139002140943974899448108955559930830700)) (.node (.leaf (.eqSym 3 9 1 22478986396745328277564751456603436804544295280)) (.leaf (.eqHyp 4 4 4502002001586132002362738717966157084450940))))
            (.node (.leaf (.eqSym 3 10 0 (-20373474167064425651828261972782529441845645200))) (.node (.leaf (.eqHyp 3 6 7594062160123797544117821239793430815427600)) (.leaf (.eqSym 3 11 1 84600330546764465749662737253843416480501577120)))))
          (.node
            (.node (.leaf (.eqHyp 3 11 59299976478749820041942926870682641087360890)) (.node (.leaf (.eqSym 3 9 0 33989558921660634546308506154451767653962927600)) (.leaf (.eqHyp 3 8 (-12475054663143301641935466518415826883657760)))))
            (.node (.node (.leaf (.eqSym 4 13 4 88934548883802849341242562515677303296164175600)) (.leaf (.eqSym 3 5 1 (-12546364980835567626131055893205208829988048062400)))) (.node (.leaf (.ubMLePj 4 13 4 94014393531012969364573256834677741087577153800)) (.leaf (.eqHyp 3 3 (-911793872880143923668103061601301283500293420)))))))))))

theorem faStep3Scale_pos : 0 < faStep3Scale := by decide
theorem faStep3Lb_strict : (-6161 : ℤ) * (faStep3Scale : ℤ) < 48048 * faStep3Lb := by decide
theorem faStep3Cert_hdr_ok :
    checkPsdBinoBoundHeader 14 5 faSProfile faStep3Cert faStep3TargetM faStep3Lb = true := by
  decide

private theorem faStep3Cert_s_0 :
    checkPsdBinoSlice 14 5 0 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_1 :
    checkPsdBinoSlice 14 5 1 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_2 :
    checkPsdBinoSlice 14 5 2 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_3 :
    checkPsdBinoSlice 14 5 3 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_4 :
    checkPsdBinoSlice 14 5 4 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_5 :
    checkPsdBinoSlice 14 5 5 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_6 :
    checkPsdBinoSlice 14 5 6 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_7 :
    checkPsdBinoSlice 14 5 7 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_8 :
    checkPsdBinoSlice 14 5 8 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_9 :
    checkPsdBinoSlice 14 5 9 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_10 :
    checkPsdBinoSlice 14 5 10 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_11 :
    checkPsdBinoSlice 14 5 11 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_12 :
    checkPsdBinoSlice 14 5 12 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_13 :
    checkPsdBinoSlice 14 5 13 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide
private theorem faStep3Cert_s_14 :
    checkPsdBinoSlice 14 5 14 faStep3Cert faStep3TargetM faStep3Scale = true := by
  decide

theorem faStep3Cert_slices_ok :
    ∀ j ≤ 14, checkPsdBinoSlice 14 5 j faStep3Cert faStep3TargetM faStep3Scale = true
  | 0, _ => faStep3Cert_s_0
  | 1, _ => faStep3Cert_s_1
  | 2, _ => faStep3Cert_s_2
  | 3, _ => faStep3Cert_s_3
  | 4, _ => faStep3Cert_s_4
  | 5, _ => faStep3Cert_s_5
  | 6, _ => faStep3Cert_s_6
  | 7, _ => faStep3Cert_s_7
  | 8, _ => faStep3Cert_s_8
  | 9, _ => faStep3Cert_s_9
  | 10, _ => faStep3Cert_s_10
  | 11, _ => faStep3Cert_s_11
  | 12, _ => faStep3Cert_s_12
  | 13, _ => faStep3Cert_s_13
  | 14, _ => faStep3Cert_s_14
  | _ + 15, h => absurd h (by omega)

end DegreeSensitivity
