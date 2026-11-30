
namespace AgrawalIV1
open Real

def signedFastUpper (j : ℕ) : ℕ :=
  expBinaryUpper signedScale signedStepUpper (min 32768 j) 16

def signedFastLower (j : ℕ) : ℕ :=
  if j ≤ 32768 then signedBinaryLower signedScale signedStepLower j 16 else 0

theorem signedFastUpper_sound {j : ℕ} {x : ℝ} (h : (j:ℝ)/1024 ≤ x) :
    exp (-x) ≤ (signedFastUpper j:ℝ)/(signedScale:ℝ) := by
  have Hn : min 32768 j < 2^16 := by
    exact lt_of_le_of_lt (min_le_left _ _) (by decide)
  have H := expBinaryUpper_sound signedScale signedStepUpper (min 32768 j) 16
    (by decide) Hn signed_steps_sound.2
  have Hc : ((min 32768 j:ℕ):ℝ) ≤ (j:ℝ) := by exact_mod_cast min_le_right 32768 j
  apply le_trans _ H
  apply exp_le_exp.mpr
  linarith

theorem signedFastLower_sound {j : ℕ} {x : ℝ} (h : x ≤ (j:ℝ)/1024) :
    (signedFastLower j:ℝ)/(signedScale:ℝ) ≤ exp (-x) := by
  unfold signedFastLower
  split
  · rename_i hj
    have hn : j < 2^16 := hj.trans_lt (by decide)
    have H := signedBinaryLower_sound signedScale signedStepLower j 16 (by decide) hn signed_steps_sound.1
    exact H.trans (exp_le_exp.mpr (by linarith))
  · simpa only [Nat.cast_zero,zero_div] using (exp_pos (-x)).le

theorem signedFastLower_le_scale (j : ℕ) : signedFastLower j ≤ signedScale := by
  have h := signedFastLower_sound (j:=j) (x:=(j:ℝ)/1024) le_rfl
  have he : exp (-((j:ℝ)/1024)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have H := h.trans he
  rw [div_le_one (by norm_num [signedScale] : 0 < (signedScale:ℝ))] at H
  exact_mod_cast H

def signedFastGridBlock (m u l : ℕ) : ℕ :=
  signedRoundUpper m (signedRoundUpper (signedFastUpper u) (signedScale-signedFastLower l))

theorem signedFastGridBlock_sound {a D d₀ d₁ M : ℝ} {m u l : ℕ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ D) (h₀ : d₀ ≤ D) (h₁ : D ≤ d₁)
    (hm₀ : 0 ≤ M) (hm : M ≤ (m:ℝ)/(signedScale:ℝ))
    (hu : (u:ℝ)/1024 ≤ a*d₀) (hl : (1-a)*d₁ ≤ (l:ℝ)/1024) :
    M*(exp (-a*D)-exp (-D)) ≤ (signedFastGridBlock m u l:ℝ)/(signedScale:ℝ) := by
  have hF : 0 < (signedScale:ℝ) := by norm_num [signedScale]
  have hU := signedFastUpper_sound hu
  have hL := signedFastLower_sound hl
  rw [show -(a*d₀) = -a*d₀ by ring] at hU
  rw [show -((1-a)*d₁) = -(1-a)*d₁ by ring] at hL
  have hU' : exp (-a*d₀) ≤ (signedFastUpper u:ℝ)/(signedScale:ℝ) := hU
  have hL' : 1-exp (-(1-a)*d₁) ≤ ((signedScale-signedFastLower l:ℕ):ℝ)/(signedScale:ℝ) := by
    rw [Nat.cast_sub (signedFastLower_le_scale l),sub_div,div_self hF.ne']
    linarith only [hL]
  have hlN : 0 ≤ 1-exp (-(1-a)*d₁) := by
    rw [sub_nonneg,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hd.trans h₁)
  have hB := (signed_tilt_factorized_cap ha ha' hd h₀ h₁).trans
    (mul_le_mul hU' hL' hlN (by positivity))
  let w := signedRoundUpper (signedFastUpper u) (signedScale-signedFastLower l)
  have hW := hB.trans (signedRoundUpper_sound (signedFastUpper u) (signedScale-signedFastLower l))
  have hM := (mul_le_mul_of_nonneg_left hW hm₀).trans
    (mul_le_mul_of_nonneg_right hm (show 0≤(w:ℝ)/(signedScale:ℝ) by positivity))
  exact hM.trans (signedRoundUpper_sound m w)

#print axioms signedFastUpper_sound
#print axioms signedFastLower_sound
#print axioms signedFastGridBlock_sound
end AgrawalIV1

namespace AgrawalIV1
open Real

theorem poissonDev_left_rectangle_upper {l q r u k : ℝ}
    (hl : 0 < l) (hlq : l ≤ q) (hqr : q ≤ r)
    (hu : 0 ≤ u) (huk : u ≤ k) (hkq : k ≤ q) :
    poissonDev k q ≤ poissonDev u r :=
  (poissonDev_fit_mono_above (hu.trans huk) (hl.trans_le hlq) hkq hqr).trans
    (poissonDev_obs_mono_below (hl.trans_le (hlq.trans hqr)) hu huk (hkq.trans hqr))

theorem poissonDev_left_rectangle_lower {l q v k : ℝ}
    (hl : 0 < l) (hlq : l ≤ q) (hk : 0 ≤ k) (hkv : k ≤ v) (hvl : v ≤ l) :
    poissonDev v l ≤ poissonDev k q :=
  (poissonDev_obs_mono_below hl hk hkv hvl).trans
    (poissonDev_fit_mono_above hk hl (hkv.trans hvl) hlq)

theorem poissonDev_right_rectangle_upper {l q r v k : ℝ}
    (hl : 0 < l) (hlq : l ≤ q) (hqk : q ≤ k) (hkv : k ≤ v) :
    poissonDev k q ≤ poissonDev v l :=
  (poissonDev_fit_mono_below hl hlq hqk).trans
    (poissonDev_obs_mono_above hl (hlq.trans hqk) hkv)

theorem poissonDev_right_rectangle_lower {l q r u k : ℝ}
    (hl : 0 < l) (hlq : l ≤ q) (hqr : q ≤ r) (hru : r ≤ u) (huk : u ≤ k) :
    poissonDev u r ≤ poissonDev k q :=
  (poissonDev_obs_mono_above (hl.trans_le (hlq.trans hqr)) hru huk).trans
    (poissonDev_fit_mono_below (hl.trans_le hlq) hqr (hru.trans huk))

#print axioms poissonDev_left_rectangle_upper
#print axioms poissonDev_left_rectangle_lower
#print axioms poissonDev_right_rectangle_upper
#print axioms poissonDev_right_rectangle_lower
end AgrawalIV1

namespace AgrawalIV1
open Real

def poissonFastModeExact (k : ℕ) : ℕ :=
    ceilDivNat (k^k * signedFastUpper (k*1024)) k.factorial

theorem poissonMode_le_poissonFastModeExact (k : ℕ) :
    poissonMode k ≤ (poissonFastModeExact k:ℝ)/(signedScale:ℝ) := by
  have hF : 0 < (signedScale:ℝ) := by norm_num [signedScale]
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have hfR : 0 < (k.factorial:ℝ) := by exact_mod_cast hf
  have h0 : ((k*1024:ℕ):ℝ)/1024 ≤ (k:ℝ) := by push_cast; norm_num
  have hE := signedFastUpper_sound h0
  have hE' := mul_le_mul_of_nonneg_left hE (show 0≤(k:ℝ)^k/(k.factorial:ℝ) by positivity)
  refine hE'.trans ?_
  have hc := le_ceilDivNat_mul (k^k*signedFastUpper (k*1024)) k.factorial hf
  have hr : (k:ℝ)^k * (signedFastUpper (k*1024):ℝ) ≤
      (poissonFastModeExact k:ℝ)*(k.factorial:ℝ) := by exact_mod_cast hc
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hfR hF) hF]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr hF.le

def poissonModeSquareCap (k : ℕ) : ℕ :=
  let a := 4*signedScale^2
  let b := 25*k
  let t := Nat.sqrt (a/b)
  if a ≤ b*t^2 then t else t+1

theorem poissonModeSquareCap_guard {k : ℕ} (hk : 0 < k) :
    4*signedScale^2 ≤ 25*k*(poissonModeSquareCap k)^2 := by
  let a := 4*signedScale^2
  let b := 25*k
  let t := Nat.sqrt (a/b)
  have hb : 0 < b := Nat.mul_pos (by decide) hk
  unfold poissonModeSquareCap
  change a ≤ b*(if a ≤ b*t^2 then t else t+1)^2
  split_ifs with h
  · exact h
  · have hs : a/b < (t+1)^2 := Nat.lt_succ_sqrt' (a/b)
    have H := (Nat.div_lt_iff_lt_mul hb).1 hs
    exact (by simpa only [Nat.mul_comm] using H.le)

theorem poissonMode_le_poissonModeSquareCap {k : ℕ} (hk : 0 < k) :
    poissonMode k ≤ (poissonModeSquareCap k:ℝ)/(signedScale:ℝ) :=
  poissonMode_of_square_guard hk (poissonModeSquareCap_guard hk)

#print axioms poissonMode_le_poissonFastModeExact
#print axioms poissonModeSquareCap_guard
#print axioms poissonMode_le_poissonModeSquareCap
end AgrawalIV1

namespace AgrawalIV1
open Real

def poissonModeFastGrid : ℕ → ℕ
  | 0 => signedScale
  | k+1 =>
    if k+1 ≤ 32 then
      min (poissonModeFastGrid k) (min (poissonModeSquareCap (k+1)) (poissonFastModeExact (k+1)))
    else poissonModeSquareCap (k+1)

theorem poissonModeFastGrid_sound (k : ℕ) :
    poissonMode k ≤ (poissonModeFastGrid k:ℝ)/(signedScale:ℝ) := by
  have hs : 0 < (signedScale:ℝ) := by norm_num [signedScale]
  induction k with
  | zero => simp [poissonMode,poissonModeFastGrid,hs.ne']
  | succ k ih =>
    have hk : 0 < k+1 := by omega
    have h0 := (poissonMode_antitone (Nat.le_succ k)).trans ih
    have h1 := poissonMode_le_poissonModeSquareCap hk
    have h2 := poissonMode_le_poissonFastModeExact (k+1)
    rw [poissonModeFastGrid]
    split
    · push_cast [Nat.cast_min]
      rw [le_div_iff₀ hs,le_min_iff,le_min_iff]
      exact ⟨(le_div_iff₀ hs).1 h0,(le_div_iff₀ hs).1 h1,(le_div_iff₀ hs).1 h2⟩
    · exact h1

#print axioms poissonModeFastGrid_sound
end AgrawalIV1

namespace AgrawalIV1
open Real BigOperators

def signedCountPartition (k stop : ℕ) : List (ℕ×ℕ×ℕ) → Prop
  | [] => k=stop
  | (u,v,_)::R => k=u ∧ u≤ v ∧ v< stop ∧ signedCountPartition (v+1) stop R
instance signedCountPartitionDecidable (k stop : ℕ) (R : List (ℕ×ℕ×ℕ)) :
    Decidable (signedCountPartition k stop R) := by
  induction R generalizing k with
  | nil => unfold signedCountPartition; infer_instance
  | cons a R ih =>
    obtain ⟨u,v,m⟩ := a
    unfold signedCountPartition
    have := ih (v+1)
    infer_instance

theorem signedCountPartition_sum {l stop : ℕ} {R : List (ℕ×ℕ×ℕ)}
    {f : ℕ→ℝ} {cap : (ℕ×ℕ×ℕ)→ℕ} (h : signedCountPartition l stop R)
    (hc : ∀ a ∈ R, ∀ k ∈ Finset.Ico a.1 (a.2.1+1),
      f k ≤ (cap a:ℝ)/(signedScale:ℝ)) :
    (∑ k ∈ Finset.Ico l stop, f k) ≤ (((R.map
      (fun a => (a.2.1+1-a.1)*cap a)).sum:ℕ):ℝ)/(signedScale:ℝ) := by
  induction R generalizing l with
  | nil =>
    have H : l=stop := h
    simp [H]
  | cons a R ih =>
    obtain ⟨u,v,m⟩ := a
    obtain ⟨he,hu,hv,hR⟩ := h
    subst l
    have hleft : ∀ k ∈ Finset.Icc u v, f k ≤ (cap (u,v,m):ℝ)/(signedScale:ℝ) := by
      intro k hk
      apply hc (u,v,m) (by simp) k
      simp only [Finset.mem_Icc] at hk
      exact Finset.mem_Ico.mpr ⟨hk.1,Nat.lt_succ_of_le hk.2⟩
    have hk : Finset.Ico u (v+1)=Finset.Icc u v := by
      ext j
      simp [Nat.lt_succ_iff]
    have hl := signedGrid_sum_Icc hleft
    have hr := ih hR (fun a hA ↦ hc a (List.mem_cons_of_mem _ hA))
    have hm := add_le_add hl hr
    rw [←hk,Finset.sum_Ico_consecutive _ (by omega : u ≤ v+1) (by omega : v+1 ≤ stop)] at hm
    simpa only [List.map_cons,List.sum_cons,Nat.cast_add,add_div] using hm

#print axioms signedCountPartition_sum
end AgrawalIV1

namespace AgrawalIV1
def signedRectangleContribution (x y k n m r s : ℕ) : ℕ×ℕ :=
  let cap := 2^63
  let left := if k*1024< y then
    let lo := if n*1024< x then min cap (signedPoissonRaw n x).1 else 0
    let hi := min cap (signedPoissonRaw k y).2
    (n-k+1)*signedFastGridBlock m (signedUpperIndex lo r s) (signedScaledLowerIndex hi (s-r) s)
    else 0
  let right := if x< n*1024 then
    let lo := if y< k*1024 then min cap (signedPoissonRaw k y).1 else 0
    let hi := min cap (signedPoissonRaw n x).2
    (n-k+1)*signedFastGridBlock m (signedUpperIndex lo r s) (signedScaledLowerIndex hi (s-r) s)
    else 0
  (left,right)

def signedRectangleSum (x y r s : ℕ) (rows : List (ℕ×ℕ×ℕ)) : ℕ×ℕ :=
  rows.foldl (fun (a,b) (k,n,m) =>
    let (u,v) := signedRectangleContribution x y k n m r s
    (a+u,b+v)) (0,0)
end AgrawalIV1

namespace AgrawalIV1
def tinyBoxChunk0 : List (ℕ×ℕ×ℕ) := [(0,0,72057594037927936),(1,1,26508507426831984),(2,2,19503869796944254),(3,3,16143913623556116),(4,4,14077662630290923),(5,5,12643756497635808),(6,6,11574117090733176),(7,7,10736781808297548),(8,8,10058269652459755),(9,9,9493994420015510),(10,10,9015128164068012),(11,11,8602095800950218),(12,12,8241076826763360),(13,13,7921998503754589),(14,14,7637322994124947),(15,15,7381282095042789),(16,16,7149376615155991),(17,17,6938038622399744),(18,18,6744397436731003),(19,19,6566113700319997),(20,20,6401259237926069),(21,21,6248228768115187),(22,22,6105673014615455),(23,23,5972449673366830),(24,24,5847583907104625),(25,25,5730233578298399),(26,26,5619680766368127),(27,27,5515307783664215),(28,28,5416548624375612),(29,29,5323111753151608),(30,30,5233963941792008),(31,31,5150121849564389)]
def tinyBoxChunk1 : List (ℕ×ℕ×ℕ) := [(32,32,5071055184685018),(33,33,5017446825571906),(34,34,4943110170511169),(35,35,4871982574932399),(36,36,4803839602528530),(37,37,4738478194998362),(38,38,4675714123238493),(39,39,4615379800371942),(40,40,4557322397432435),(41,41,4501402213418080),(42,42,4447491260104297),(43,43,4395472028956492),(44,44,4345236413082860),(45,45,4296684761703745),(46,46,4249725048307020),(47,47,4204272136680439),(48,49,4160247131495447),(50,51,4076193070416495),(52,53,3997036155235653),(54,55,3922318610789751),(56,57,3851640414359586),(58,59,3784650253429732),(60,61,3721038155688931),(62,63,3660529437658008),(64,65,3602879701896397),(66,67,3547870674604811),(68,69,3495306721720639),(70,71,3445011916557397),(72,73,3396827558680413),(74,75,3350610064187934),(76,77,3306229163431651),(78,79,3263566354594414)]
def tinyBoxChunk2 : List (ℕ×ℕ×ℕ) := [(80,81,3222513571277809),(82,83,3182972029956059),(84,85,3144851229287652),(86,87,3108068078190928),(88,89,3072546133549600),(90,91,3038214931621623),(92,93,3005009399836222),(94,95,2972869337800394),(96,98,2941738958092313),(99,101,2896824275388573),(102,104,2853905987578601),(105,107,2812840451124387),(108,110,2773498087663632),(111,113,2735761661431477),(114,116,2699524807705479),(117,119,2664690770157102),(120,122,2631171312941527),(123,125,2598885779647706),(126,128,2567760276239724),(129,131,2537726959133501),(132,134,2508723412785953),(135,137,2480692103792621),(138,140,2453579900621953),(141,143,2427337649858895),(144,147,2401919801264265),(148,151,2369239097499181),(152,155,2337857061619247),(156,159,2307689900185971),(160,163,2278661198716218),(164,167,2250701106709040),(168,171,2223745630052149),(172,175,2197736014478246)]
def tinyBoxChunk3 : List (ℕ×ℕ×ℕ) := [(176,179,2172618206541430),(180,183,2148342380851873),(184,187,2124862524153510),(188,191,2102136068340220),(192,196,2080123565747724),(197,201,2053556401771501),(202,206,2027981849770329),(207,211,2003339599890815),(212,216,1979574350767095),(217,221,1956635287130935),(222,226,1934475622508373),(227,231,1913052197631198),(232,236,1892325126714866),(237,241,1872257485003090),(242,247,1852815032007498),(248,253,1830264718829004),(254,259,1808518227335466),(260,265,1787528910326265),(266,271,1767253824531638),(272,277,1747653360860320),(278,283,1728690918782741),(284,289,1710332618755833),(290,296,1692547047546138),(297,303,1672482275190636),(304,310,1653114581715826),(311,317,1634404517424436),(318,324,1616315689093556),(325,331,1598814462094262),(332,338,1581869697242137),(339,346,1565452517692307),(347,354,1547301730014163),(355,362,1529767999869310)]
def tinyBoxChunk4 : List (ℕ×ℕ×ℕ) := [(363,370,1512817138725617),(371,378,1496417552540537),(379,386,1480539993984557),(387,395,1465157342985498),(396,404,1448412137694287),(405,413,1432228253901249),(414,422,1416575016102340),(423,431,1401424045560147),(432,441,1386749043831816),(442,451,1370972090772736),(452,461,1355721648739846),(462,471,1340969069831899),(472,481,1326687841962761),(482,492,1312853388398967),(493,503,1298124327444873),(504,514,1283880138119862),(515,525,1270094788424721),(526,536,1256744161923064),(537,548,1243805880240110),(549,560,1230137268811672),(561,572,1216909601926647),(573,584,1204099670436299),(585,597,1191685940217510),(598,610,1178661659099588),(611,623,1166055289600452),(624,637,1153844950092986),(638,651,1141114986668173),(652,665,1128797270623940),(666,679,1116870021395978),(680,694,1105313036153355),(695,709,1093320134760523),(710,724,1081709326349771)]
def tinyBoxChunk5 : List (ℕ×ℕ×ℕ) := [(725,740,1070460743447820),(741,756,1058840743993696),(757,772,1047591120791596),(773,789,1036692607247601),(790,806,1025477657994083),(807,823,1014618977546736),(824,841,1004098093932945),(842,859,993307472834352),(860,877,982857424994564),(878,896,972730404024133),(897,915,962373214725415),(916,935,952339968886092),(936,955,942110456671646),(956,975,932203657111572),(976,996,922602951608754),(997,1017,912834760109059),(1018,1039,903370406707408),(1040,1061,893764455163133),(1062,1084,884458561308507),(1085,1107,875033901839918),(1108,1131,865904244173241),(1132,1155,856675871557917),(1156,1180,847736400446212),(1181,1205,838715752162777),(1206,1231,829977070836342),(1232,1257,821172495485684),(1258,1284,812642306170849),(1285,1311,804059494752480),(1312,1339,795743007489015),(1340,1367,787385384867326),(1368,1396,779285687206416),(1397,1426,771154763220201)]
def tinyBoxChunk6 : List (ℕ×ℕ×ℕ) := [(1427,1456,763005664175451),(1457,1487,755109566911245),(1488,1519,747202442558264),(1520,1551,739295315862544),(1552,1584,731634017751653),(1585,1618,723977576628537),(1619,1652,716335252207385),(1653,1687,708929945832270),(1688,1723,701541759036159),(1724,1759,694178434675096),(1760,1796,687042201862106),(1797,1834,679932358319252),(1835,1873,672855356662495),(1874,1913,665817115950004),(1914,1953,658823044729186),(1954,1994,652044849575173),(1995,2036,645309856355504),(2037,2079,638622527114593),(2080,2123,631986907029351),(2124,2168,625406646379743),(2169,2214,618885022427098),(2215,2261,612424961033122),(2262,2309,606029057879659),(2310,2358,599699599173758),(2359,2408,593438581744849),(2409,2459,587247732460520),(2460,2511,581128526904981),(2512,2564,575082207279627),(2565,2618,569109799498492),(2619,2673,563212129462939),(2674,2729,557389838509716),(2730,2786,551643398034861)]
def tinyBoxChunk7 : List (ℕ×ℕ×ℕ) := [(2787,2845,545973123302843),(2846,2905,540284241504657),(2906,2966,534677542822672),(2967,3028,529152649920565),(3029,3092,523709089811569),(3093,3157,518262503396331),(3158,3223,512901165182524),(3224,3291,507624099339282),(3292,3360,502353965942027),(3361,3431,497170661121060),(3432,3503,492001139846257),(3504,3577,486920096889639),(3578,3652,481858562175984),(3653,3729,476886372706819),(3730,3807,471938418236312),(3808,3887,467080007655952),(3888,3969,462249681277272),(3970,4052,457450909223068),(4053,4137,452742689720530),(4138,4224,448068594940831),(4225,4313,443431347925711),(4314,4403,438833403463921),(4404,4495,434326265126716),(4496,4589,429859567341116),(4590,4685,425435185974629),(4686,4783,421054784226485),(4784,4883,416719825936953),(4884,4985,412431588491251),(4986,5089,408191175275408),(5090,5196,403999527651880),(5197,5305,399818964556468),(5306,5416,395690957493326)]
def tinyBoxChunk8 : List (ℕ×ℕ×ℕ) := [(5417,5529,391615913016304),(5530,5645,387594122586470),(5646,5763,383591797238331),(5764,5884,379645068126176),(5885,6007,375721904371979),(6008,6133,371855994152413),(6134,6261,368016984713685),(6262,6392,364236292632818),(6393,6526,360485164449005),(6527,6662,356765575288566),(6663,6801,353105792419479),(6802,6943,349479281938430),(6944,7088,345887519959793),(7089,7236,342331813159765),(7237,7387,338813309458119),(7388,7541,335333008362995),(7542,7699,331891770946584),(7700,7860,328468998194274),(7861,8024,325087933925293),(8025,8192,321749016437137),(8193,8363,318433148602401),(8364,8538,315161193482447),(8539,8716,311914986527077),(8717,8898,308713929333755),(8899,9084,305540753367310),(9085,9274,302396863775581),(9275,9468,299283510508108),(9469,9666,296201797859123),(9667,9868,293152693741844),(9869,10074,290137038659851),(10075,10284,287155554349216),(10285,10499,284208852071975)]
def tinyBoxChunk9 : List (ℕ×ℕ×ℕ) := [(10500,10718,281284045112439),(10719,10942,278395757703025),(10943,11170,275531685493387),(11171,11403,272705390491616),(11404,11641,269905133145740),(11642,11884,267132021739792),(11885,12132,264387035643527),(12133,12385,261671033504768),(12386,12644,258984761174697),(12645,12908,256318723560903),(12909,13177,253684216848805),(13178,13452,251081663251832),(13453,13733,248502165382467),(13734,14020,245946828672914),(14021,14313,243416634680241),(14314,14612,240912448777140),(14613,14917,238435027615786),(14918,15228,235985026339015),(15229,15546,233563005519179),(15547,15870,231162003155661),(15871,16201,228790297322789),(16202,16539,226441193158654),(16540,16884,224115552734215),(16885,17236,221814134040522),(17237,17596,219537597744524),(17597,17963,217280339654105),(17964,18338,215049395112657),(18339,18721,212839349663617),(18722,19112,210651049916630),(19113,19511,208485242250768),(19512,19918,206342579252528),(19919,20333,204223625935663)]
def tinyBoxChunk10 : List (ℕ×ℕ×ℕ) := [(20334,20757,202128865725983),(20758,21190,200053887307017),(21191,21632,197999467727100),(21633,22083,195966291199146),(22084,22544,193954955091358),(22545,23014,191961718267872),(23015,23494,189991538209367),(23495,23984,188040771272059),(23985,24484,186110076273529),(24485,24995,184200029041862),(24996,25516,182307481079215),(25517,26048,180436727419928),(26049,26591,178584688518865),(26592,27146,176751963694565),(27147,27712,174935853018239),(27713,28290,173140225027761),(28291,28880,171362424920449),(28881,29482,169603041120353),(29483,30097,167862587142522),(30098,30725,166138746556511),(30726,31366,164432150015693),(31367,32020,162743351886958),(32021,32688,161072835208029),(32689,33370,159418578000123),(33371,34066,157781157592079),(34067,34776,156161079772626),(34777,35501,154558783498678),(35502,36241,152972490963369),(36242,36997,151402717565796),(36998,37768,149847887390016),(37769,38555,148310536310983),(38556,39359,146789084786751)]
def tinyBoxChunk11 : List (ℕ×ℕ×ℕ) := [(39360,40180,145282131726246),(40181,41018,143790229874810),(41019,41873,142313865244756),(41874,42746,140853461446671),(42747,43637,139407753224827),(43638,44547,137977200654969),(44548,45476,136560671304876),(45477,46424,135158649811608),(46425,47392,133771560186840),(47393,48380,132398372989430),(48381,49388,131039530435403),(49389,50417,129695417659818),(50418,51468,128365093520130),(51469,52541,127047722262399),(52542,53636,125743761722297),(53637,54754,124453612964211),(54755,55895,123176499205217),(55896,57060,121912821744575),(57061,58249,120661872118221),(58250,59463,119424046820838),(59464,60702,118198696897061),(60703,61967,116986209922876),(61968,63259,115785988762623),(63260,64577,114597502989901),(64578,65536,113422039732111)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck0 : signedRectangleSum 16 32 1 169 tinyBoxChunk0 = (2216979100048506,239270130128655663) := by decide +kernel
#print axioms tinyBoxCheck0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck1 : signedRectangleSum 16 32 1 169 tinyBoxChunk1 = (0,100988894667181696) := by decide +kernel
#print axioms tinyBoxCheck1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck2 : signedRectangleSum 16 32 1 169 tinyBoxChunk2 = (0,58754112485636257) := by decide +kernel
#print axioms tinyBoxCheck2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck3 : signedRectangleSum 16 32 1 169 tinyBoxChunk3 = (0,16895060466857578) := by decide +kernel
#print axioms tinyBoxCheck3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck4 : signedRectangleSum 16 32 1 169 tinyBoxChunk4 = (0,1410871356332494) := by decide +kernel
#print axioms tinyBoxCheck4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck5 : signedRectangleSum 16 32 1 169 tinyBoxChunk5 = (0,13124370244816) := by decide +kernel
#print axioms tinyBoxCheck5
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck6 : signedRectangleSum 16 32 1 169 tinyBoxChunk6 = (0,1946972941) := by decide +kernel
#print axioms tinyBoxCheck6
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck7 : signedRectangleSum 16 32 1 169 tinyBoxChunk7 = (0,16723) := by decide +kernel
#print axioms tinyBoxCheck7
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck8 : signedRectangleSum 16 32 1 169 tinyBoxChunk8 = (0,23279) := by decide +kernel
#print axioms tinyBoxCheck8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck9 : signedRectangleSum 16 32 1 169 tinyBoxChunk9 = (0,33920) := by decide +kernel
#print axioms tinyBoxCheck9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck10 : signedRectangleSum 16 32 1 169 tinyBoxChunk10 = (0,51089) := by decide +kernel
#print axioms tinyBoxCheck10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxCheck11 : signedRectangleSum 16 32 1 169 tinyBoxChunk11 = (0,52354) := by decide +kernel
#print axioms tinyBoxCheck11
end AgrawalIV1
