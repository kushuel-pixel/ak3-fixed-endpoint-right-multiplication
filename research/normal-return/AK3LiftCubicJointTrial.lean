import AK3LiftCubicSecondTrial

/-! Two triangular actions share a homogeneous coordinate. Their joint action
separates a shortest-factor trial and admits one conserved row across 27 shifts. -/
namespace AK3.Lift.CubicJointTrial

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open CubicTarget CubicConjugators CubicTrial PackedMatrix
open CubicSecondTrial (MatrixReading blocks tripleTrial)
open SingleCorrection (dx)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev T := Table 57 3
private instance : Fact (3 < base) := ⟨by decide⟩
private instance : Fact (57*(3*3) < base) := ⟨by decide⟩

/-- Place two affine actions on consecutive 28-coordinate blocks with a common last coordinate. -/
private def joinBlocks (a b : Table 29 3) : T := Table.from 57 3 fun i j =>
  if i < 28 then
    if j < 28 then entry 3 (atNat a.rows i) j
    else if j = 56 then entry 3 (atNat a.rows i) 28 else 0
  else if i < 56 then
    if j < 28 then 0 else entry 3 (atNat b.rows (i-28)) (j-28)
  else if j = 56 then 1 else 0

private def stored (a : Array ℕ) (hn : a.size = 57 := by decide +kernel)
    (hc : (⟨a,hn⟩ : Grid 57) = build 57 3 (fun i j => entry 3 a[i]! j) := by decide +kernel) : T :=
  ⟨⟨a,hn⟩,_,hc⟩

local macro "paired(" a:num "," b:num "," c:num "," d:num "," e:num ";"
    f:num "," g:num "," h:num "," i:num "," j:num ")" : term =>
  `(stored (eval% (joinBlocks (blocks $a $b $c $d $e) (blocks $f $g $h $i $j)).rows.toArray))

private def xMat := paired(81,0,0,27,0; 59049,0,0,19683,0)
private def xiMat := paired(1401100,0,0,4203300,0; 3513658,0,0,3981667,0)
private def yMat := paired(650228,1683552,210797,1683552,1; 3959975,2299097,1091285,2299097,1)
private def yiMat := paired(2264904,4351851,1812279,2461127,4686028; 826545,1564854,2625315,205292,408151)

private def unit (a b : T) (l : a*b = 1 := by decide +kernel)
    (r : b*a = 1 := by decide +kernel) : Tˣ := ⟨a,b,l,r⟩

def at57 : F →* Tˣ := FreeGroup.lift fun i => if i=0 then unit xMat xiMat else unit yMat yiMat

private abbrev Reading := MatrixReading at57
local infixl:70 " ⋄ " => MatrixReading.mul
private def rx : Reading X := ⟨xMat,rfl⟩
private def ry : Reading Y := ⟨yMat,rfl⟩
private def rxi : Reading X⁻¹ := rx.rev xiMat
private def ryi : Reading Y⁻¹ := ry.rev yiMat
private def rr : Reading r :=
  ((rx.pow 2 ⋄ ryi.pow 5 ⋄ rxi ⋄ ry.pow 5).cache paired(81,2675413,4634028,27,4216068; 59049,1761153,4350154,19683,2969507)).rename (by rw [r_form]; group)
private def rri : Reading r⁻¹ := rr.rev paired(1401100,4016371,1362046,4203300,3889587; 3513658,949908,4043159,3981667,774270)

private def re : Reading e :=
  ((rx.pow 2 ⋄ ryi ⋄ rxi ⋄ ry).cache paired(81,2446990,3672872,27,2130478; 59049,567,69279,19683,3597105)).rename (e_form.symm)
private def rei : Reading e⁻¹ := re.rev paired(1401100,1994598,1824858,4203300,3677023; 3513658,2907465,1283743,3981667,2099386)

private def ra : Reading dx :=
  (rx ⋄ rr ⋄ rxi ⋄ rri).cache paired(1,3304488,1200572,1,1708705; 1,3304488,4091291,1,509121)

private def rf : Reading f :=
  ((rxi ⋄ ry.pow 3 ⋄ rx ⋄ ryi.pow 4).cache paired(2264904,2260491,2481756,2461127,3854295; 826545,974619,3676240,205292,4711371)).rename (by rw [f_form]; group)

private def rz : Reading trialWord :=
  ((rxi.pow 5 ⋄ ryi.pow 4 ⋄ rx.pow 29).cache paired(1,4714935,3110891,1,3448171; 1,4714935,4052181,1,4425860)).rename (by unfold trialWord; group)
private def rzi : Reading trialWord⁻¹ := rz.rev paired(1,2459163,3126051,1,2111186; 1,2459163,1915034,1,2216332)

private def rd : Reading discrepancy :=
  (rz ⋄ rr ⋄ rzi ⋄ rei).cache paired(1,0,2672898,1,0; 1,0,1668448,1,0)

private def rb : Reading (trialWord*r*trialWord⁻¹) :=
  ((rd ⋄ re).cache paired(81,2446990,1536305,27,2130478; 59049,567,1715830,19683,3597105)).rename (by unfold discrepancy; group)

private theorem relations : at57 cube = 1 ∧ at57 middle = 1 := by
  constructor <;> apply Units.ext
  · exact (ra.pow 3).sound.trans (by decide +kernel)
  · let a := rf ⋄ rr.pow 6 ⋄ (ry ⋄ ra.pow 2 ⋄ ryi ⋄ ra)
    have eq : f*r^6*(Y*dx^2*Y⁻¹*dx) = middle := by
      simp [middle,v,CubicCover.correction,powerCandidate]
    rw [← eq]
    exact a.sound.trans (by decide +kernel)

def fromQ : Q →* Tˣ := QuotientGroup.lift _ at57
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · exact relations.2
    · change at57 ⁅cube,X⁆ = 1
      simp [map_commutatorElement,relations.1]
    · change at57 ⁅cube,Y⁆ = 1
      simp [map_commutatorElement,relations.1]))

theorem fromQ_project (w : F) : fromQ (CubicTarget.project w) = at57 w := rfl

private def rdi : Reading discrepancy⁻¹ := rd.rev paired(1,0,3731700,1,0; 1,0,3314297,1,0)

private def factor1 : Reading (Y^120 * discrepancy⁻¹ * (Y⁻¹)^120) :=
  ((ry.pow 120) ⋄ rdi ⋄ (ryi.pow 120)).cache paired(1,0,476098,1,0; 1,0,141493,1,0)

private def factor2 : Reading ((Y⁻¹)^59 * discrepancy * Y^59) :=
  ((ryi.pow 59) ⋄ rd ⋄ (ry.pow 59)).cache paired(1,0,413905,1,0; 1,0,1115534,1,0)

private def factor3 : Reading ((Y⁻¹)^37 * discrepancy * Y^37) :=
  ((ryi.pow 37) ⋄ rd ⋄ (ry.pow 37)).cache paired(1,0,2250337,1,0; 1,0,4596479,1,0)

private def tripleRead : Reading tripleTrial :=
  (factor1 ⋄ factor2 ⋄ factor3 ⋄ rz).cache paired(1,4714935,3230054,1,3448171; 1,4714935,3025022,1,4425860)

theorem triple_fails_at_57 : at57 (tripleTrial*r*tripleTrial⁻¹) ≠ at57 e := by
  intro h
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at h
  have eq := congrArg (fun u : Tˣ => u.val) h
  simp only [Units.val_mul,tripleRead.sound,rr.sound,re.sound] at eq
  have left : (tripleRead.value*rr.value).mat 28 56 = 1 := by decide +kernel
  have right : (re.value*tripleRead.value).mat 28 56 = 0 := by decide +kernel
  rw [eq,right] at left
  exact zero_ne_one left

theorem triple_fails : CubicTarget.project (tripleTrial*r*tripleTrial⁻¹) ≠ CubicTarget.project e :=
  fun h => triple_fails_at_57 (congrArg fromQ h)

theorem triple_fails_after_insertions {c : F} (same : rowProjection cube c = rowProjection cube v) :
    rowProjection (powerCandidate 6*c) (tripleTrial*r*tripleTrial⁻¹) ≠ rowProjection (powerCandidate 6*c) e :=
  fun h => triple_fails (witness_in_quotient same h)

/-- Encode a row as one base-65536 integer, using the first row of a square table. -/
private def probe (v : ℕ) : T := Table.from 57 3 fun i j => if i = 0 then entry 3 v j else 0

private def measure := probe 1056589062271330492704679569833033213037694652072243044255921418053347805711462498161664205965630979898266622299283412904583927831891262378259828088398696080795203243073144539414167037201526986923742484542233414922219750262450929702716356933514800773506362505864377597953
private def observer := probe 16122269628819788336606075720431776322606345257022129074043906738235061262426646287699200168134912394470678648262264460496475935777182681416607184430627805132920231176826703519320659376091094159233919696440552708165680128755888259631226194394316642524926321524473856
private def point : T := Table.from 57 3 fun i j => if j = 0 then #[0,2,1,2,1,0,0,2,2,0,2,2,1,2,0,1,2,1,2,2,1,1,2,2,1,0,1,0,0,0,2,2,2,1,0,1,1,0,1,1,2,0,0,0,1,2,0,0,1,2,2,2,2,0,0,1,1][i]! else 0
private theorem measure_readings :
    (at57 (trialWord*r*trialWord⁻¹)).val.mat * point.mat = point.mat ∧
    observer.mat * (at57 e).val.mat = observer.mat + measure.mat ∧ measure.mat * point.mat ≠ 0 := by
  rw [rb.sound,re.sound,← mat_mul,← mat_mul,← mat_mul]
  have fixed : rb.value * point = point := by decide +kernel
  refine ⟨congrArg Table.mat fixed,?_,?_⟩
  · rw [← CubicConjugators.mat_plus]
    exact congrArg Table.mat (by decide +kernel)
  · intro h
    have bad := congrArg (fun a : Matrix (Fin 57) (Fin 57) (ZMod 3) => a 0 0) h
    exact (by decide +kernel : (measure * point).mat 0 0 ≠ 0) bad


/-- Move the measuring row by powers of y. Only the row needs to be cached at each step. -/
private def shiftedRow (i : Fin 27) : T := probe #[
  16122515635131234609897208070884509152818801103743274908724633256823066529754115748153229167808233025078851597182418701330683819116568413237369076715775416507753040823668879494414311369211817511218197028179564284904604153602211533362516015684369103098917469072392192,
  8061257816627206340251938315664283828241688487207433013517857219170216532954057241702201577559580182544426483508538737731397718917145492567520664000330716037836571824157257401936530953508095689135791079773555477413488263782360150308488681954502541388882778267975681,
  16122515633254355402696033013391722833953981582262255866157543463143958696817784939696857457363009121489151866123368801049564491476578229519176574150430843033372931159447873904420138501745183423141211032524402634034400812071601140235883471843017757023491776638484482,
  1056605184540959312550294420747365454868311892253341940093173861317699601384552290284315903741515497041834980587724508458737992007398004749347899644530074845191963655428501495342078371327605061781858205685715659167646130468418012447084020206977644563362857605372053684226,
  1056597123406147717946298452541942375741117496630814036603458054433574564243804064226602890685758460177120684115421522141369791010843791418915169391791145816349431635183707035373542832218592421830760103965948834315590585312396124302428704133491278258426425723003970060289,
  528302592270478717835543828293652939295052418417254605468707929111941979186068558820280902486389813685223266691308501285497518926599910903108965889384212788620726124824887921791883584501546889446849990483053606526498894513795286686322435978400336155597780056403592937472,
  1056597123529150873669433787126470193177892312641330891878448347777805282206462895294955446577808684494006724438042325133995360438759246585079488762400428452024660727052983203114273107378776841559855674781735671379497073562805035695898324951963769119661378969485390774272,
  16122392631975540112592558698601525104321163438968794648746018356658053791331786144071178631277528376846380178096618792590499596364916353483370841854773422139336594357918064571327170297955558950045726049118839771700176503500503231572455328830888112351315893218705409,
  123005032659622091583178841667155624378673523765428448766777071658399349055151449675317758468166958648795249293104660920147378646887372817817082106571703830193519118532718367395224593165675628315399529949734611222021769940120476355538907306273235456088581668864,
  528302592516488783040230210771132816416184884615677656571494140355053177430728437452957243911652415579468775283780454344715057769998498956207970409387721808813911824929567429687335629911435659886232098906490256572394679546218568369175413101499509638567204793699413327874,
  8061134813471454564702463667600105034817462214244787142035331028178329554713172868800181899972304726726356830307636718055450127216255558075026953063553609346112032805686784947676929565030248917100615911869899966627535247819555883515867975037198361474868257967046658,
  1056605184540959312550294420754033469299639228435121082948830304369193173239158661108741617723626038410781844446891031562005396193580541442186834511915724083932954074725478801802393604730326807560806555594484989523820078699383775376329871010701416499676682170272523026432,
  1056605184786967500847135572141304769468326392928893674306781508346193779023814793603273453992915708480621310221186466814638193805233750138159784550918667784802307266675767780597646032646922636698563835156431998872686410520441957146506827384718586365802197722959628599298,
  1056589062271330492704679569833033213037694652072243044255921418053347805711462498161664205965630979898266622299283412904583927831891262378259828088398696080795203243073144539414167037201526986923742484542233414922219750262450929702716356933514800773506362505864377597953,
  528302592516486906161023883599399098919227633641562802128465315490243700617806901760074460064984311648110835741492740982723406425692838279915037239845982189267126987572440684056998747416051580361383087985023483531507495419093309781241501454186783197946647424592659939329,
  8061380819782958115364431306087604350520622789154550463271963824339563111157506851469489198638133138991580949938738056226292338241951387150035058780489961532836370538180087435011261949282528106669661095819350672758914848600209657026132876164200540530755655826407426,
  28639340920137052346184774528767560280644928520152553682364911004754659465984308227640346540489793691605309538088040563687418271593902160276882430129325122395086783157747680938317831838831084143025570938196000625356087787205961369369857368101492883458,
  528294531258670278954683631654415521954555354446190045529325220021279703796188540288397202734469870855569998600804581744049808951746879025510385096215268608101647508275347877459414218867079212834590906756961782709201895230075885402906097630579784399600445149555009257472,
  528310653405292189290108530730648278175363835583327432067268016709617249983293081048414896602123349406524736907835118977646597227928981213324113749995179408314593308355020760503754929694052964260105552459980858037026917363456337645856983428963199271369950180048080273410,
  528294531258670278954684068656077511344285575652819157655048569509721972771084022495915678322523776735288377881818559926373083937604361458581959783509688606906345423078968596178133184580711853545584056305670543120287190633648345302604545452074422112777400281821247176706,
  1056605184663960591365584961210006307337390205462062473391875520628770915079135245357978933677272414713193921945729525997704093703309619395752244811307618398309639265586810430582421701811264812480180303343957290836063383433583373111021221514380296566549550923837908058113,
  1056605184786965623996566400881398360841923940004390525082569849730539000888281725990714420929105596397788808284167427298972619535817366197916309181846580242838110752374934088010203909168122287906890491530886679607341728197651803711011001838829536616795357154549342273536,
  8061134813471483203606382142357819354701760483626505528508150473393553414494639373322058384867634381174688530146339428183733263817669496863849388923948252385919294370052465851659625467718583115969006774571551328466186313101426106032720619411588575725507830855303170,
  16122269628819816975510007531218351744668603607124697186177383741857151409506099629308242052417179685820181211042757283585865632764446060376028322718334104878248840292298297650426000520290665910139394808331076321637129314247044498499040656094143571449911596783108096,
  1056605184540959312521655079827228606016883524258512722153937731978648669558704302109300439969758698134890383636625988083079233645542291435357523985991776328490660867135109436101422878749274032470174821629666305566964713839195007221962826211910183158481498150225158733825,
  8061257820380964754217300104892824146757949036479430230468873182335789257325979273527901376052185683237431594565020061050004826139284581172873610279874445956224829422306888063208439908388978166292577726811710995429585421553411082001755677803253078716686695833534466,
  528310653651300377644226615978217681444563143589830115334395529179194217903559170698258446703216448413298817267188047625346442773879604345661184617899286044311067752352900384440748592082946169624245096504156390483964799587436254514624980424933753998998477521256248836098][i.val]!

private theorem shifted_step (i : Fin 26) : shiftedRow i.castSucc * yMat = shiftedRow i.succ := by
  fin_cases i <;> decide +kernel

private theorem shifted_read (i : Fin 27) :
    measure * (at57 (Y^((i.val : ℤ)-13))).val = shiftedRow i := by
  induction i using Fin.induction with
  | zero =>
    have start : Y^(((0 : Fin 27).val : ℤ)-13) = (Y⁻¹)^13 := by
      change Y^(-13 : ℤ) = (Y⁻¹)^13
      rw [zpow_neg, inv_pow]
      rfl
    rw [start,(ryi.pow 13).sound]
    decide +kernel
  | succ i ih =>
    have exp : (i.succ.val : ℤ)-13 = ((i.castSucc.val : ℤ)-13)+1 := by simp; omega
    rw [exp,zpow_add,zpow_one,map_mul,Units.val_mul,← mul_assoc,ih,ry.sound]
    change shiftedRow i.castSucc * yMat = shiftedRow i.succ
    exact shifted_step i

private theorem shifted_fixed (i : Fin 27) : shiftedRow i * rd.value = shiftedRow i := by
  fin_cases i <;> decide +kernel

private theorem generator_fixes (i : Fin 27) :
    measure * (at57 (translateD ((i.val : ℤ)-13))).val = measure := by
  let y := at57 (Y^((i.val : ℤ)-13))
  have hy : measure*y.val = shiftedRow i := shifted_read i
  have h : (measure*y.val)*(at57 discrepancy).val = measure*y.val := by rw [hy,rd.sound,shifted_fixed]
  simp only [translateD,map_mul,map_inv,Units.val_mul]
  change measure * (y.val * (at57 discrepancy).val * y⁻¹.val) = measure
  rw [← mul_assoc,← mul_assoc,h,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

private theorem period_y : (at57 Y)^(597871 : ℤ) = 1 := by
  apply Units.ext
  change (at57 Y ^ (597871 : ℕ)).val = 1
  rw [Units.val_pow_eq_pow_val,ry.sound]
  decide +kernel

/-- Every index may be shifted independently by a multiple of the certified period. -/
def corrections : Subgroup F := Subgroup.closure (Set.range fun i : Fin 27 × ℤ =>
  translateD ((i.1.val : ℤ)-13+597871*i.2))

private theorem corrections_stabilize : corrections ≤ rowStabilizer at57 measure := (Subgroup.closure_le _).mpr (by
  rintro _ ⟨⟨i,k⟩,rfl⟩
  have per : (at57 Y)^((i.val : ℤ)-13+597871*k) = (at57 Y)^((i.val : ℤ)-13) := by
    rw [zpow_add,zpow_mul,period_y,one_zpow,mul_one]
  change measure * (at57 (translateD _)).val = measure
  simp only [translateD,map_mul,map_inv,map_zpow,per]
  simpa only [translateD,map_mul,map_inv,map_zpow] using generator_fixes i)

private theorem excludes_stabilizer {h : F} (hh : h ∈ CubicConjugators.rowStabilizer at57 measure) :
    CubicTarget.project ((h*trialWord)*r*(h*trialWord)⁻¹) ≠ CubicTarget.project e := by
  have keep : measure*(at57 h).val = measure := hh
  intro he
  have regroup : (h*trialWord)*r*(h*trialWord)⁻¹ = h*(trialWord*r*trialWord⁻¹)*h⁻¹ := by group
  rw [regroup] at he
  have eq : at57 (h*(trialWord*r*trialWord⁻¹)*h⁻¹) = at57 e := by
    simpa only [fromQ_project] using congrArg fromQ he
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at eq
  have eq' := congrArg (fun u : Tˣ => u.val.mat) eq
  simp only [Units.val_mul,mat_mul] at eq'
  have keep' := congrArg Table.mat keep
  rw [mat_mul] at keep'
  obtain ⟨fix,observe,nonzero⟩ := measure_readings
  exact CubicConjugators.incompatible_readings (g := (at57 h).val.mat)
    (b := (at57 (trialWord*r*trialWord⁻¹)).val.mat) (e := (at57 e).val.mat)
    (point := point.mat) (measure := measure.mat) (observer := observer.mat) fix observe nonzero keep' eq'

/-- Products of any length are excluded, including arbitrary period shifts of the indices. -/
theorem excludes_corrections {h : F} (hh : h ∈ corrections) :
    CubicTarget.project ((h*trialWord)*r*(h*trialWord)⁻¹) ≠ CubicTarget.project e :=
  excludes_stabilizer (corrections_stabilize hh)

/-- This excludes the same conjugators after every cubic insertion in the remaining class. -/
theorem excludes_after_insertions {c h : F} (same : rowProjection cube c = rowProjection cube v)
    (hh : h ∈ corrections) : rowProjection (powerCandidate 6*c) ((h*trialWord)*r*(h*trialWord)⁻¹) ≠
      rowProjection (powerCandidate 6*c) e :=
  fun eq => excludes_corrections hh (witness_in_quotient same eq)

private theorem window_mem (k : ℤ) (hk : (k+13)%597871 < 27) : translateD k ∈ corrections := by
  let i : Fin 27 := ⟨((k+13)%597871).toNat,by omega⟩
  have hi : (i.val : ℤ) = (k+13)%597871 := Int.toNat_of_nonneg (by omega)
  apply Subgroup.subset_closure
  refine ⟨(i,(k+13)/597871),?_⟩
  apply congrArg translateD
  change (i.val : ℤ)-13+597871*((k+13)/597871) = k
  rw [hi]
  omega

private theorem cube_erases (k n : ℤ) (hn : n%3 = 0) :
    (translateD k)^n ∈ CubicConjugators.rowStabilizer at57 measure := by
  have per : (at57 discrepancy)^3 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val,rd.sound]
    decide +kernel)
  have per' : (at57 (translateD k))^3 = 1 := by
    simp only [translateD,map_mul,map_inv,conj_pow,per,mul_one,mul_inv_cancel]
  change measure*(at57 ((translateD k)^n)).val = measure
  rw [map_zpow,zpow_eq_zpow_emod' n per']
  change measure*((at57 (translateD k))^(n%3)).val = measure
  rw [hn,zpow_zero,Units.val_one,mul_one]

private theorem product_in_window (xs : List (ℤ × ℤ))
    (h : ∀ p ∈ xs, p.2%3 ≠ 0 → (p.1+13)%597871 < 27) :
    shiftProduct xs ∈ CubicConjugators.rowStabilizer at57 measure := by
  induction xs with
  | nil => exact (CubicConjugators.rowStabilizer at57 measure).one_mem
  | cons p xs ih =>
    apply (CubicConjugators.rowStabilizer at57 measure).mul_mem _ (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
    by_cases hn : p.2%3 = 0
    · exact cube_erases _ _ hn
    · exact corrections_stabilize (corrections.zpow_mem (window_mem p.1 (h p (by simp) hn)) p.2)

/-- Both finite tests constrain the same list, with an effective multiplicity outside the window. -/
theorem necessary_shift_conditions {c : F} (same : rowProjection cube c = rowProjection cube v)
    (xs : List (ℤ × ℤ))
    (h : rowProjection (powerCandidate 6*c)
      ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) = rowProjection (powerCandidate 6*c) e) :
    (shiftParity xs = 7 ∨ shiftParity xs = 11) ∧ ∃ p ∈ xs, p.2%3 ≠ 0 ∧ 27 ≤ (p.1+13)%597871 := by
  refine ⟨(shift_test_iff xs).mp (necessary_at_180 same h),?_⟩
  by_contra! hall
  exact excludes_stabilizer (product_in_window xs hall) (witness_in_quotient same h)

open Lean in
run_cmd do
  for n in [``triple_fails_at_57, ``triple_fails, ``triple_fails_after_insertions, ``excludes_corrections,
      ``excludes_after_insertions, ``necessary_shift_conditions] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicJointTrial
