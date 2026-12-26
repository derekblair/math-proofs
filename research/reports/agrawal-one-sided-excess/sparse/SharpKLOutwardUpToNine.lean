import SharpKLTwoCountAOne
import SharpKLTwoCountCover
import Mathlib.Tactic.IntervalCases

namespace SharpKL
open SharpKL.Cover Real

def outwardLeafOK (n Q : Nat) (b : Box) : Bool :=
  decide (0<n ∧ n≤2^129 ∧ Q≤2^129 ∧ 0<b.pLo ∧ b.pLo≤b.pHi ∧ b.pHi<Q ∧
    10000*leafUpper18 n b.pLo b.pHi Q b.aLo b.aHi < 7357*capScale18)

theorem outwardLeafOK_sound {n Q : Nat} {b : Box} {p a : ℝ}
    (h : outwardLeafOK n Q b = true) (inside : withinReal Q b p a) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  have h' : 0<n ∧ n≤2^129 ∧ Q≤2^129 ∧ 0<b.pLo ∧ b.pLo≤b.pHi ∧ b.pHi<Q ∧
    10000*leafUpper18 n b.pLo b.pHi Q b.aLo b.aHi < 7357*capScale18 := of_decide_eq_true h
  rcases h' with ⟨hn,hnS,hqS,hp0,hp01,hp1,hVal⟩
  rcases inside with ⟨hpL,hpU,haL,haU⟩
  have he := leafUpper18_original hn hnS hqS hp0 hp01 hp1 hpL hpU haL haU
  have hr : (10000:ℝ)*(leafUpper18 n b.pLo b.pHi Q b.aLo b.aHi:ℝ) <
      (7357:ℝ)*(capScale18:ℝ) := by exact_mod_cast hVal
  have hcap : (leafUpper18 n b.pLo b.pHi Q b.aLo b.aHi:ℝ)/(capScale18:ℝ) ≤
      (7357:ℝ)/10000 :=
    (div_le_div_iff₀ (by norm_num [capScale18]) (by norm_num)).2
      (by simpa only [mul_comm] using hr.le)
  apply (he.trans hcap).trans
  apply (le_div_iff₀ (exp_pos _)).2
  linarith only [Real.exp_one_lt_d9]

theorem outward_of_tree {n : Nat} {b : Box} (t : Tree)
    (pass : check (outwardLeafOK n (2^84)) t b = true)
    {p a : ℝ} (h : withinReal (2^84) b p a) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 :=
  scaledTreeSound (outwardLeafOK n (2^84))
    (fun p a => 2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1)
    (fun _ _ _ he hi => outwardLeafOK_sound he hi) t b p a pass h

def outwardTree3 : Tree :=
  (.splitA 66901 .leaf (.splitA 98986 .leaf (.splitP 11283307649736539008663552 (.splitA 115029 (.splitP 10477357103326786203156480
  (.splitA 107007 .leaf .leaf) (.splitA 107007 .leaf .leaf)) (.splitP 10477357103326786203156480 (.splitA 123050 (.splitP
  10074381830121909800402944 .leaf .leaf) (.splitP 10074381830121909800402944 .leaf .leaf)) (.splitA 123050 (.splitP
  10880332376531662605910016 .leaf .leaf) (.splitP 10880332376531662605910016 .leaf .leaf)))) (.splitA 115029 .leaf (.splitP
  12089258196146291814170624 (.splitA 123050 .leaf (.splitP 11686282922941415411417088 .leaf .leaf)) (.splitA 123050 .leaf (.splitP
  12492233469351168216924160 .leaf .leaf)))))))

def outwardRoot3 : Box := ⟨9671406556917033397649408,12895208742556044619677696,2730,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardTree3_pass :
    check (outwardLeafOK 3 (2^84)) outwardTree3 outwardRoot3 = true := by
  simp only [outwardTree3,outwardRoot3,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem outward_rectangle_3 {p a : ℝ} (hp : 1/2≤p) (hq : 1≤(3:ℝ)*(1-p))
    (ha : 1/(16*(3:ℝ))≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 3 p) (1-a) ≤ 2/exp 1 := by
  apply outward_of_tree outwardTree3 outwardTree3_pass
  constructor
  · norm_num [outwardRoot3]; exact hp
  constructor
  · norm_num [outwardRoot3] at hq ⊢
    linarith only [hq]
  constructor
  · norm_num [outwardRoot3,tiltScale17] at ha ⊢
    linarith only [ha]
  · norm_num [outwardRoot3,tiltScale17]; exact ha'

def outwardTree4 : Tree :=
  (.splitA 66560 .leaf (.splitA 98816 (.splitP 12089258196146291747061760 (.splitA 82688 (.splitP 10880332376531662572355584
  (.splitA 74624 .leaf .leaf) .leaf) (.splitP 10880332376531662572355584 (.splitA 90752 (.splitP 10275869466724347985002496 .leaf
  .leaf) (.splitP 10275869466724347985002496 .leaf .leaf)) (.splitA 90752 .leaf (.splitP 11484795286338977159708672 .leaf .leaf))))
  .leaf) (.splitP 12089258196146291747061760 (.splitA 114944 (.splitP 10880332376531662572355584 (.splitP 10275869466724347985002496
  (.splitA 106880 .leaf .leaf) (.splitA 106880 .leaf .leaf)) (.splitP 11484795286338977159708672 (.splitA 106880 (.splitA 102848
  .leaf .leaf) (.splitA 110912 .leaf .leaf)) (.splitA 106880 .leaf (.splitA 110912 .leaf .leaf)))) (.splitP
  10880332376531662572355584 (.splitP 10275869466724347985002496 (.splitA 123008 .leaf .leaf) (.splitA 123008 .leaf .leaf)) (.splitP
  11484795286338977159708672 (.splitA 123008 (.splitA 118976 .leaf .leaf) (.splitA 127040 .leaf .leaf)) (.splitA 123008 (.splitA
  118976 .leaf .leaf) (.splitA 127040 (.splitP 11787026741242634453385216 .leaf .leaf) (.splitP 11787026741242634453385216 .leaf
  .leaf)))))) (.splitA 114944 (.splitP 13298184015760920921767936 (.splitP 12693721105953606334414848 (.splitA 106880 .leaf (.splitA
  110912 .leaf .leaf)) (.splitA 106880 .leaf .leaf)) .leaf) (.splitP 13298184015760920921767936 (.splitP 12693721105953606334414848
  (.splitA 123008 (.splitA 118976 .leaf (.splitP 12391489651049949040738304 .leaf .leaf)) (.splitA 127040 (.splitP
  12391489651049949040738304 .leaf .leaf) (.splitP 12391489651049949040738304 .leaf .leaf))) (.splitA 123008 (.splitA 118976 .leaf
  .leaf) (.splitA 127040 (.splitP 12995952560857263628091392 .leaf .leaf) (.splitP 12995952560857263628091392 .leaf .leaf))))
  (.splitP 13902646925568235509121024 (.splitA 123008 .leaf (.splitA 127040 (.splitP 13600415470664578215444480 .leaf .leaf)
  (.splitP 13600415470664578215444480 .leaf .leaf))) (.splitA 123008 .leaf (.splitA 127040 .leaf (.splitP 14204878380471892802797568
  .leaf .leaf)))))))))

def outwardRoot4 : Box := ⟨9671406556917033397649408,14507109835375550096474112,2048,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardTree4_pass :
    check (outwardLeafOK 4 (2^84)) outwardTree4 outwardRoot4 = true := by
  simp only [outwardTree4,outwardRoot4,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem outward_rectangle_4 {p a : ℝ} (hp : 1/2≤p) (hq : 1≤(4:ℝ)*(1-p))
    (ha : 1/(16*(4:ℝ))≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 4 p) (1-a) ≤ 2/exp 1 := by
  apply outward_of_tree outwardTree4 outwardTree4_pass
  constructor
  · norm_num [outwardRoot4]; exact hp
  constructor
  · norm_num [outwardRoot4] at hq ⊢
    linarith only [hq]
  constructor
  · norm_num [outwardRoot4,tiltScale17] at ha ⊢
    linarith only [ha]
  · norm_num [outwardRoot4,tiltScale17]; exact ha'

def outwardTree5 : Tree :=
  (.splitA 66355 .leaf (.splitP 12572828523992143443787776 (.splitA 98713 (.splitA 82534 (.splitP 11122117540454588420718592
  (.splitA 74444 (.splitP 10396762048685810909184000 .leaf .leaf) (.splitP 10396762048685810909184000 .leaf .leaf)) (.splitA 74444
  .leaf (.splitP 11847473032223365932253184 .leaf .leaf))) (.splitP 11122117540454588420718592 (.splitP 10396762048685810909184000
  (.splitA 90623 .leaf .leaf) (.splitA 90623 .leaf (.splitA 94668 .leaf .leaf))) (.splitP 11847473032223365932253184 (.splitA 90623
  .leaf (.splitA 94668 .leaf .leaf)) (.splitA 90623 .leaf (.splitA 94668 .leaf .leaf))))) (.splitA 114892 (.splitP
  11122117540454588420718592 (.splitP 10396762048685810909184000 (.splitA 106802 .leaf .leaf) (.splitA 106802 .leaf .leaf)) (.splitP
  11847473032223365932253184 (.splitA 106802 (.splitA 102757 .leaf .leaf) (.splitA 110847 .leaf .leaf)) (.splitA 106802 (.splitA
  102757 .leaf (.splitP 12210150778107754688020480 .leaf .leaf)) (.splitA 110847 (.splitP 12210150778107754688020480 .leaf .leaf)
  (.splitP 12210150778107754688020480 .leaf .leaf))))) (.splitP 11122117540454588420718592 (.splitP 10396762048685810909184000 .leaf
  (.splitA 122982 .leaf .leaf)) (.splitP 11847473032223365932253184 (.splitA 122982 (.splitA 118937 .leaf .leaf) .leaf) (.splitA
  122982 (.splitA 118937 (.splitP 12210150778107754688020480 .leaf .leaf) (.splitP 12210150778107754688020480 .leaf .leaf)) (.splitA
  127027 (.splitP 12210150778107754688020480 .leaf .leaf) (.splitP 12210150778107754688020480 .leaf .leaf))))))) (.splitA 98713
  (.splitA 82534 .leaf (.splitP 14023539507529698466856960 (.splitP 13298184015760920955322368 (.splitA 90623 .leaf .leaf) .leaf)
  .leaf)) (.splitA 114892 (.splitP 14023539507529698466856960 (.splitP 13298184015760920955322368 (.splitA 106802 (.splitA 102757
  .leaf (.splitP 12935506269876532199555072 .leaf .leaf)) (.splitA 110847 (.splitP 12935506269876532199555072 .leaf .leaf) (.splitP
  12935506269876532199555072 .leaf .leaf))) (.splitA 106802 (.splitA 102757 .leaf .leaf) (.splitA 110847 (.splitP
  13660861761645309711089664 .leaf .leaf) (.splitP 13660861761645309711089664 .leaf .leaf)))) (.splitP 14748894999298475978391552
  (.splitA 106802 .leaf .leaf) .leaf)) (.splitP 14023539507529698466856960 (.splitP 13298184015760920955322368 (.splitA 122982
  (.splitA 118937 (.splitP 12935506269876532199555072 .leaf .leaf) (.splitP 12935506269876532199555072 .leaf .leaf)) (.splitA 127027
  (.splitP 12935506269876532199555072 .leaf .leaf) (.splitP 12935506269876532199555072 .leaf .leaf))) (.splitP
  13660861761645309711089664 (.splitA 122982 (.splitA 118937 .leaf .leaf) (.splitP 13479522888703115333206016 .leaf (.splitA 127027
  .leaf .leaf))) (.splitA 122982 (.splitA 118937 .leaf .leaf) (.splitP 13842200634587504088973312 (.splitA 127027 .leaf .leaf)
  (.splitA 127027 .leaf .leaf))))) (.splitP 14748894999298475978391552 (.splitA 122982 (.splitA 118937 (.splitP
  14386217253414087222624256 .leaf .leaf) (.splitP 14386217253414087222624256 .leaf .leaf)) (.splitA 127027 (.splitP
  14386217253414087222624256 (.splitP 14204878380471892844740608 .leaf .leaf) .leaf) (.splitP 14386217253414087222624256 (.splitP
  14204878380471892844740608 .leaf .leaf) (.splitP 14567556126356281600507904 .leaf .leaf)))) (.splitA 122982 .leaf (.splitA 127027
  (.splitP 15111572745182864734158848 .leaf .leaf) (.splitP 15111572745182864734158848 (.splitP 14930233872240670356275200 .leaf
  .leaf) (.splitP 15292911618125059112042496 .leaf .leaf))))))))))

def outwardRoot5 : Box := ⟨9671406556917033397649408,15474250491067253489926144,1638,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardTree5_pass :
    check (outwardLeafOK 5 (2^84)) outwardTree5 outwardRoot5 = true := by
  simp only [outwardTree5,outwardRoot5,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem outward_rectangle_5 {p a : ℝ} (hp : 1/2≤p) (hq : 1≤(5:ℝ)*(1-p))
    (ha : 1/(16*(5:ℝ))≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 5 p) (1-a) ≤ 2/exp 1 := by
  apply outward_of_tree outwardTree5 outwardTree5_pass
  constructor
  · norm_num [outwardRoot5]; exact hp
  constructor
  · norm_num [outwardRoot5] at hq ⊢
    linarith only [hq]
  constructor
  · norm_num [outwardRoot5,tiltScale17] at ha ⊢
    linarith only [ha]
  · norm_num [outwardRoot5,tiltScale17]; exact ha'

def outwardTree6 : Tree :=
  (.splitA 66218 (.splitA 33791 .leaf (.splitP 12895208742556044619677696 (.splitA 50004 .leaf (.splitP 11283307649736539008663552
  (.splitA 58111 .leaf (.splitP 10477357103326786203156480 .leaf .leaf)) .leaf)) .leaf)) (.splitP 12895208742556044619677696
  (.splitA 98645 (.splitA 82431 (.splitP 11283307649736539008663552 (.splitA 74324 (.splitP 10477357103326786203156480 .leaf .leaf)
  (.splitP 10477357103326786203156480 .leaf (.splitA 78377 .leaf .leaf))) (.splitP 12089258196146291814170624 (.splitA 74324 .leaf
  (.splitA 78377 .leaf .leaf)) (.splitA 74324 .leaf .leaf))) (.splitP 11283307649736539008663552 (.splitP 10477357103326786203156480
  (.splitA 90538 .leaf .leaf) (.splitA 90538 (.splitA 86484 .leaf .leaf) (.splitA 94591 .leaf .leaf))) (.splitP
  12089258196146291814170624 (.splitA 90538 (.splitA 86484 .leaf .leaf) (.splitA 94591 .leaf .leaf)) (.splitA 90538 (.splitA 86484
  .leaf .leaf) (.splitA 94591 (.splitP 12492233469351168216924160 .leaf .leaf) (.splitP 12492233469351168216924160 .leaf .leaf))))))
  (.splitA 114858 (.splitP 11283307649736539008663552 (.splitP 10477357103326786203156480 (.splitA 106751 .leaf .leaf) (.splitA
  106751 .leaf .leaf)) (.splitP 12089258196146291814170624 (.splitA 106751 (.splitA 102698 .leaf .leaf) (.splitA 110804 .leaf
  .leaf)) (.splitA 106751 (.splitA 102698 (.splitP 12492233469351168216924160 .leaf .leaf) (.splitP 12492233469351168216924160 .leaf
  .leaf)) (.splitA 110804 (.splitP 12492233469351168216924160 .leaf .leaf) (.splitP 12492233469351168216924160 .leaf .leaf)))))
  (.splitP 11283307649736539008663552 (.splitP 10477357103326786203156480 .leaf .leaf) (.splitP 12089258196146291814170624 (.splitP
  11686282922941415411417088 .leaf .leaf) (.splitP 12492233469351168216924160 (.splitA 122965 .leaf .leaf) (.splitA 122965 .leaf
  .leaf)))))) (.splitA 98645 (.splitA 82431 .leaf (.splitP 14507109835375550230691840 (.splitP 13701159288965797425184768 (.splitA
  90538 .leaf (.splitA 94591 .leaf (.splitP 13298184015760921022431232 .leaf .leaf))) (.splitA 90538 .leaf (.splitA 94591 .leaf
  .leaf))) .leaf)) (.splitA 114858 (.splitP 14507109835375550230691840 (.splitP 13701159288965797425184768 (.splitA 106751 (.splitA
  102698 (.splitP 13298184015760921022431232 .leaf .leaf) (.splitP 13298184015760921022431232 .leaf .leaf)) (.splitA 110804 (.splitP
  13298184015760921022431232 .leaf .leaf) (.splitP 13298184015760921022431232 .leaf .leaf))) (.splitA 106751 (.splitA 102698
  (.splitP 14104134562170673827938304 .leaf .leaf) (.splitP 14104134562170673827938304 .leaf .leaf)) (.splitA 110804 (.splitP
  14104134562170673827938304 .leaf .leaf) (.splitP 14104134562170673827938304 (.splitP 13902646925568235626561536 .leaf .leaf)
  (.splitP 14305622198773112029315072 .leaf .leaf))))) (.splitP 15313060381785303036198912 (.splitA 106751 .leaf (.splitA 110804
  (.splitP 14910085108580426633445376 .leaf .leaf) (.splitP 14910085108580426633445376 .leaf .leaf))) .leaf)) (.splitP
  14507109835375550230691840 (.splitP 13701159288965797425184768 (.splitP 13298184015760921022431232 (.splitA 122965 (.splitP
  13096696379158482821054464 .leaf .leaf) .leaf) (.splitA 122965 (.splitP 13499671652363359223808000 .leaf .leaf) (.splitP
  13499671652363359223808000 .leaf .leaf))) (.splitP 14104134562170673827938304 (.splitA 122965 (.splitP 13902646925568235626561536
  (.splitA 118911 .leaf .leaf) (.splitA 118911 .leaf .leaf)) (.splitP 13902646925568235626561536 (.splitA 127018 .leaf .leaf)
  (.splitA 127018 .leaf .leaf))) (.splitA 122965 (.splitP 14305622198773112029315072 (.splitA 118911 .leaf .leaf) (.splitA 118911
  .leaf .leaf)) (.splitP 14305622198773112029315072 (.splitA 127018 .leaf .leaf) (.splitA 127018 .leaf .leaf))))) (.splitP
  15313060381785303036198912 (.splitP 14910085108580426633445376 (.splitA 122965 (.splitP 14708597471977988432068608 (.splitA 118911
  .leaf .leaf) (.splitA 118911 .leaf .leaf)) (.splitP 14708597471977988432068608 (.splitA 127018 .leaf .leaf) (.splitA 127018 .leaf
  (.splitP 14809341290279207532756992 .leaf .leaf)))) (.splitA 122965 (.splitP 15111572745182864834822144 (.splitA 118911 .leaf
  .leaf) .leaf) (.splitP 15111572745182864834822144 (.splitA 127018 .leaf (.splitP 15010828926881645734133760 .leaf .leaf)) (.splitA
  127018 .leaf (.splitP 15212316563484083935510528 .leaf .leaf))))) (.splitA 122965 (.splitA 118911 .leaf (.splitP
  15716035654990179438952448 .leaf .leaf)) (.splitA 127018 (.splitP 15716035654990179438952448 (.splitP 15514548018387741237575680
  .leaf .leaf) .leaf) (.splitP 15716035654990179438952448 (.splitP 15514548018387741237575680 (.splitP 15413804200086522136887296
  .leaf .leaf) (.splitP 15615291836688960338264064 .leaf .leaf)) (.splitP 15917523291592617640329216 (.splitA 129045 .leaf (.splitA
  130058 .leaf .leaf)) (.splitA 129045 .leaf (.splitA 130058 .leaf .leaf))))))))))))

def outwardRoot6 : Box := ⟨9671406556917033397649408,16119010928195055841705984,1365,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardTree6_pass :
    check (outwardLeafOK 6 (2^84)) outwardTree6 outwardRoot6 = true := by
  simp only [outwardTree6,outwardRoot6,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem outward_rectangle_6 {p a : ℝ} (hp : 1/2≤p) (hq : 1≤(6:ℝ)*(1-p))
    (ha : 1/(16*(6:ℝ))≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 6 p) (1-a) ≤ 2/exp 1 := by
  apply outward_of_tree outwardTree6 outwardTree6_pass
  constructor
  · norm_num [outwardRoot6]; exact hp
  constructor
  · norm_num [outwardRoot6] at hq ⊢
    linarith only [hq]
  constructor
  · norm_num [outwardRoot6,tiltScale17] at ha ⊢
    linarith only [ha]
  · norm_num [outwardRoot6,tiltScale17]; exact ha'

def outwardTree7 : Tree :=
  (.splitA 66121 (.splitA 33645 .leaf (.splitP 13125480327244545402077184 (.splitA 49883 .leaf (.splitP 11398443442080789399863296
  (.splitA 58002 (.splitP 10534924999498911398756352 .leaf .leaf) (.splitP 10534924999498911398756352 (.splitA 62061 .leaf .leaf)
  .leaf)) (.splitA 58002 .leaf (.splitP 12261961884662667400970240 .leaf .leaf)))) .leaf)) (.splitP 13125480327244545402077184
  (.splitA 98596 (.splitA 82358 (.splitP 11398443442080789399863296 (.splitP 10534924999498911398756352 (.splitA 74239 (.splitA
  70180 .leaf .leaf) .leaf) (.splitA 74239 (.splitA 70180 .leaf .leaf) (.splitA 78298 .leaf .leaf))) (.splitP
  12261961884662667400970240 (.splitA 74239 (.splitA 70180 .leaf .leaf) (.splitA 78298 .leaf (.splitP 11830202663371728400416768
  .leaf .leaf))) (.splitA 74239 .leaf (.splitA 78298 .leaf (.splitP 12693721105953606401523712 .leaf .leaf))))) (.splitP
  11398443442080789399863296 (.splitP 10534924999498911398756352 (.splitA 90477 .leaf .leaf) (.splitA 90477 (.splitA 86417 .leaf
  .leaf) .leaf)) (.splitP 12261961884662667400970240 (.splitA 90477 (.splitA 86417 (.splitP 11830202663371728400416768 .leaf .leaf)
  (.splitP 11830202663371728400416768 .leaf .leaf)) (.splitA 94536 (.splitP 11830202663371728400416768 .leaf .leaf) .leaf)) (.splitA
  90477 (.splitA 86417 (.splitP 12693721105953606401523712 .leaf .leaf) (.splitP 12693721105953606401523712 .leaf .leaf)) (.splitA
  94536 (.splitP 12693721105953606401523712 .leaf .leaf) (.splitP 12693721105953606401523712 .leaf .leaf)))))) (.splitA 114834
  (.splitP 11398443442080789399863296 (.splitP 10534924999498911398756352 (.splitA 106715 .leaf .leaf) (.splitA 106715 .leaf .leaf))
  (.splitP 12261961884662667400970240 (.splitA 106715 (.splitA 102655 .leaf .leaf) .leaf) (.splitP 12693721105953606401523712
  (.splitA 106715 .leaf .leaf) (.splitA 106715 (.splitP 12909600716599075901800448 .leaf .leaf) .leaf)))) (.splitP
  11398443442080789399863296 (.splitP 10534924999498911398756352 .leaf .leaf) (.splitP 12261961884662667400970240 (.splitP
  11830202663371728400416768 .leaf .leaf) (.splitP 12693721105953606401523712 (.splitA 122953 .leaf .leaf) (.splitA 122953 .leaf
  .leaf)))))) (.splitA 98596 (.splitA 82358 (.splitP 14852517212408301404291072 (.splitP 13988998769826423403184128 (.splitA 74239
  .leaf .leaf) .leaf) .leaf) (.splitP 14852517212408301404291072 (.splitP 13988998769826423403184128 (.splitA 90477 (.splitA 86417
  .leaf (.splitP 13557239548535484402630656 .leaf .leaf)) (.splitA 94536 (.splitP 13557239548535484402630656 .leaf .leaf) (.splitP
  13557239548535484402630656 .leaf .leaf))) (.splitA 90477 .leaf (.splitA 94536 (.splitP 14420757991117362403737600 .leaf .leaf)
  (.splitP 14420757991117362403737600 .leaf .leaf)))) .leaf)) (.splitA 114834 (.splitP 14852517212408301404291072 (.splitP
  13988998769826423403184128 (.splitP 13557239548535484402630656 (.splitA 106715 (.splitP 13341359937890014902353920 .leaf .leaf)
  (.splitP 13341359937890014902353920 .leaf .leaf)) (.splitA 106715 (.splitA 102655 .leaf .leaf) (.splitP 13773119159180953902907392
  .leaf .leaf))) (.splitP 14420757991117362403737600 (.splitA 106715 (.splitP 14204878380471892903460864 .leaf .leaf) (.splitP
  14204878380471892903460864 (.splitA 110774 .leaf .leaf) (.splitA 110774 .leaf .leaf))) (.splitA 106715 (.splitP
  14636637601762831904014336 .leaf .leaf) (.splitP 14636637601762831904014336 (.splitA 110774 .leaf .leaf) (.splitA 110774 .leaf
  .leaf))))) (.splitP 15716035654990179405398016 (.splitP 15284276433699240404844544 (.splitA 106715 (.splitP
  15068396823053770904567808 .leaf .leaf) (.splitP 15068396823053770904567808 (.splitA 110774 .leaf .leaf) (.splitA 110774 .leaf
  .leaf))) (.splitA 106715 .leaf (.splitP 15500156044344709905121280 .leaf .leaf))) .leaf)) (.splitP 14852517212408301404291072
  (.splitP 13988998769826423403184128 (.splitP 13557239548535484402630656 (.splitA 122953 .leaf .leaf) (.splitA 122953 (.splitP
  13773119159180953902907392 .leaf .leaf) (.splitP 13773119159180953902907392 .leaf .leaf))) (.splitP 14420757991117362403737600
  (.splitA 122953 (.splitP 14204878380471892903460864 (.splitA 118893 .leaf .leaf) (.splitA 118893 .leaf .leaf)) (.splitP
  14204878380471892903460864 .leaf (.splitA 127012 .leaf .leaf))) (.splitA 122953 (.splitP 14636637601762831904014336 (.splitA
  118893 .leaf .leaf) (.splitA 118893 .leaf .leaf)) (.splitP 14636637601762831904014336 (.splitA 127012 .leaf .leaf) (.splitA 127012
  .leaf .leaf))))) (.splitP 15716035654990179405398016 (.splitP 15284276433699240404844544 (.splitA 122953 (.splitP
  15068396823053770904567808 (.splitA 118893 .leaf (.splitP 14960457017731036154429440 .leaf .leaf)) (.splitA 118893 .leaf (.splitP
  15176336628376505654706176 .leaf .leaf))) (.splitP 15068396823053770904567808 (.splitA 127012 (.splitP 14960457017731036154429440
  .leaf .leaf) (.splitP 14960457017731036154429440 .leaf .leaf)) (.splitA 127012 (.splitP 15176336628376505654706176 .leaf .leaf)
  (.splitP 15176336628376505654706176 .leaf .leaf)))) (.splitA 122953 (.splitP 15500156044344709905121280 (.splitA 118893 .leaf
  (.splitP 15392216239021975154982912 .leaf .leaf)) (.splitA 118893 .leaf .leaf)) (.splitP 15500156044344709905121280 (.splitA
  127012 (.splitP 15392216239021975154982912 .leaf .leaf) (.splitP 15392216239021975154982912 .leaf .leaf)) (.splitA 127012 (.splitP
  15608095849667444655259648 .leaf .leaf) (.splitP 15608095849667444655259648 .leaf .leaf))))) (.splitP 16147794876281118405951488
  (.splitA 122953 (.splitP 15931915265635648905674752 .leaf .leaf) (.splitP 15931915265635648905674752 (.splitA 127012 (.splitP
  15823975460312914155536384 .leaf .leaf) (.splitP 15823975460312914155536384 .leaf (.splitA 129042 .leaf .leaf))) (.splitA 127012
  .leaf (.splitP 16039855070958383655813120 (.splitA 129042 .leaf .leaf) (.splitA 129042 .leaf .leaf))))) (.splitA 122953 .leaf
  (.splitA 127012 .leaf (.splitP 16363674486926587906228224 (.splitP 16255734681603853156089856 (.splitA 129042 .leaf .leaf)
  (.splitA 129042 .leaf .leaf)) (.splitA 129042 .leaf (.splitA 130057 .leaf (.splitP 16471614292249322656366592 .leaf
  .leaf)))))))))))))

def outwardRoot7 : Box := ⟨9671406556917033397649408,16579554097572057406504960,1170,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardTree7_pass :
    check (outwardLeafOK 7 (2^84)) outwardTree7 outwardRoot7 = true := by
  simp only [outwardTree7,outwardRoot7,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem outward_rectangle_7 {p a : ℝ} (hp : 1/2≤p) (hq : 1≤(7:ℝ)*(1-p))
    (ha : 1/(16*(7:ℝ))≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 7 p) (1-a) ≤ 2/exp 1 := by
  apply outward_of_tree outwardTree7 outwardTree7_pass
  constructor
  · norm_num [outwardRoot7]; exact hp
  constructor
  · norm_num [outwardRoot7] at hq ⊢
    linarith only [hq]
  constructor
  · norm_num [outwardRoot7,tiltScale17] at ha ⊢
    linarith only [ha]
  · norm_num [outwardRoot7,tiltScale17]; exact ha'

def outwardTree8 : Tree :=
  (.splitA 66048 (.splitA 33536 .leaf (.splitP 13298184015760920921767936 (.splitA 49792 (.splitP 11484795286338977159708672
  (.splitA 41664 .leaf (.splitP 10578100921628005278679040 .leaf .leaf)) .leaf) (.splitP 11484795286338977159708672 (.splitA 57920
  (.splitP 10578100921628005278679040 (.splitA 53856 .leaf .leaf) .leaf) (.splitP 10578100921628005278679040 (.splitA 61984 .leaf
  .leaf) (.splitA 61984 .leaf .leaf))) (.splitA 57920 .leaf (.splitP 12391489651049949040738304 (.splitA 61984 .leaf .leaf)
  .leaf)))) .leaf)) (.splitP 13298184015760920921767936 (.splitA 98560 (.splitA 82304 (.splitP 11484795286338977159708672 (.splitP
  10578100921628005278679040 (.splitA 74176 (.splitA 70112 .leaf .leaf) (.splitA 78240 .leaf .leaf)) (.splitA 74176 (.splitA 70112
  .leaf .leaf) (.splitA 78240 .leaf .leaf))) (.splitP 12391489651049949040738304 (.splitA 74176 (.splitA 70112 .leaf .leaf) (.splitA
  78240 (.splitP 11938142468694463100223488 .leaf .leaf) (.splitP 11938142468694463100223488 .leaf .leaf))) (.splitA 74176 (.splitA
  70112 .leaf (.splitP 12844836833405434981253120 .leaf .leaf)) (.splitA 78240 (.splitP 12844836833405434981253120 .leaf .leaf)
  (.splitP 12844836833405434981253120 .leaf .leaf))))) (.splitP 11484795286338977159708672 (.splitP 10578100921628005278679040
  (.splitA 90432 .leaf .leaf) (.splitA 90432 (.splitA 86368 .leaf .leaf) .leaf)) (.splitP 12391489651049949040738304 (.splitA 90432
  (.splitA 86368 (.splitP 11938142468694463100223488 .leaf .leaf) .leaf) (.splitA 94496 .leaf .leaf)) (.splitA 90432 (.splitA 86368
  (.splitP 12844836833405434981253120 .leaf .leaf) (.splitP 12844836833405434981253120 .leaf .leaf)) (.splitA 94496 (.splitP
  12844836833405434981253120 .leaf .leaf) (.splitP 12844836833405434981253120 .leaf .leaf)))))) (.splitA 114816 (.splitP
  11484795286338977159708672 (.splitP 10578100921628005278679040 .leaf (.splitP 11031448103983491219193856 .leaf .leaf)) (.splitP
  12391489651049949040738304 (.splitP 11938142468694463100223488 .leaf (.splitA 106688 .leaf .leaf)) (.splitP
  12844836833405434981253120 (.splitA 106688 .leaf .leaf) (.splitA 106688 (.splitP 13071510424583177951510528 .leaf .leaf) .leaf))))
  (.splitP 11484795286338977159708672 (.splitP 10578100921628005278679040 .leaf .leaf) (.splitP 12391489651049949040738304 (.splitP
  11938142468694463100223488 .leaf .leaf) (.splitP 12844836833405434981253120 .leaf (.splitA 122944 .leaf .leaf)))))) (.splitP
  15111572745182864683827200 (.splitA 98560 (.splitA 82304 (.splitP 14204878380471892802797568 (.splitA 74176 .leaf (.splitA 78240
  .leaf (.splitP 13751531198116406862282752 .leaf .leaf))) .leaf) (.splitP 14204878380471892802797568 (.splitA 90432 (.splitA 86368
  (.splitP 13751531198116406862282752 .leaf .leaf) (.splitP 13751531198116406862282752 .leaf .leaf)) (.splitA 94496 (.splitP
  13751531198116406862282752 .leaf .leaf) (.splitP 13751531198116406862282752 .leaf .leaf))) (.splitA 90432 (.splitA 86368 .leaf
  (.splitP 14658225562827378743312384 .leaf .leaf)) (.splitA 94496 (.splitP 14658225562827378743312384 .leaf .leaf) (.splitP
  14658225562827378743312384 .leaf .leaf))))) (.splitP 14204878380471892802797568 (.splitA 114816 (.splitP
  13751531198116406862282752 (.splitA 106688 (.splitP 13524857606938663892025344 .leaf .leaf) (.splitP 13524857606938663892025344
  .leaf .leaf)) (.splitA 106688 (.splitP 13978204789294149832540160 .leaf .leaf) (.splitP 13978204789294149832540160 .leaf .leaf)))
  (.splitP 13751531198116406862282752 (.splitA 122944 .leaf .leaf) (.splitA 122944 (.splitP 13978204789294149832540160 .leaf .leaf)
  (.splitP 13978204789294149832540160 .leaf .leaf)))) (.splitA 114816 (.splitP 14658225562827378743312384 (.splitA 106688 (.splitP
  14431551971649635773054976 .leaf (.splitA 102624 .leaf .leaf)) (.splitP 14431551971649635773054976 .leaf (.splitA 110752 .leaf
  .leaf))) (.splitA 106688 (.splitP 14884899154005121713569792 (.splitA 102624 .leaf .leaf) (.splitA 102624 .leaf .leaf)) (.splitP
  14884899154005121713569792 (.splitA 110752 .leaf .leaf) (.splitA 110752 .leaf .leaf)))) (.splitP 14658225562827378743312384
  (.splitA 122944 (.splitP 14431551971649635773054976 .leaf (.splitA 118880 .leaf .leaf)) (.splitP 14431551971649635773054976 .leaf
  .leaf)) (.splitA 122944 (.splitP 14884899154005121713569792 (.splitA 118880 .leaf .leaf) (.splitA 118880 .leaf .leaf)) (.splitP
  14884899154005121713569792 (.splitA 127008 .leaf .leaf) (.splitA 127008 .leaf .leaf))))))) (.splitA 98560 (.splitA 82304 .leaf
  (.splitP 16018267109893836564856832 (.splitP 15564919927538350624342016 (.splitA 90432 .leaf .leaf) .leaf) .leaf)) (.splitP
  16018267109893836564856832 (.splitA 114816 (.splitP 15564919927538350624342016 (.splitA 106688 (.splitP 15338246336360607654084608
  .leaf .leaf) (.splitP 15338246336360607654084608 (.splitA 110752 .leaf .leaf) (.splitA 110752 .leaf .leaf))) (.splitA 106688 .leaf
  (.splitP 15791593518716093594599424 (.splitA 110752 .leaf .leaf) .leaf))) (.splitP 15564919927538350624342016 (.splitA 122944
  (.splitP 15338246336360607654084608 (.splitA 118880 (.splitP 15224909540771736168955904 .leaf .leaf) (.splitP
  15224909540771736168955904 .leaf .leaf)) (.splitA 118880 (.splitP 15451583131949479139213312 .leaf .leaf) (.splitP
  15451583131949479139213312 .leaf .leaf))) (.splitP 15338246336360607654084608 (.splitA 127008 (.splitP 15224909540771736168955904
  .leaf .leaf) (.splitP 15224909540771736168955904 .leaf .leaf)) (.splitA 127008 (.splitP 15451583131949479139213312 .leaf .leaf)
  (.splitP 15451583131949479139213312 .leaf .leaf)))) (.splitA 122944 (.splitP 15791593518716093594599424 (.splitA 118880 (.splitP
  15678256723127222109470720 .leaf .leaf) (.splitP 15678256723127222109470720 .leaf .leaf)) (.splitA 118880 .leaf (.splitP
  15904930314304965079728128 .leaf .leaf))) (.splitP 15791593518716093594599424 (.splitA 127008 (.splitP 15678256723127222109470720
  .leaf .leaf) (.splitP 15678256723127222109470720 .leaf (.splitA 129040 .leaf .leaf))) (.splitA 127008 (.splitP
  15904930314304965079728128 .leaf .leaf) (.splitP 15904930314304965079728128 (.splitA 129040 .leaf .leaf) (.splitA 129040 .leaf
  .leaf))))))) (.splitA 114816 .leaf (.splitP 16471614292249322505371648 (.splitA 122944 (.splitP 16244940701071579535114240
  (.splitA 118880 .leaf (.splitP 16131603905482708049985536 .leaf .leaf)) .leaf) (.splitP 16244940701071579535114240 (.splitA 127008
  (.splitP 16131603905482708049985536 .leaf .leaf) (.splitP 16131603905482708049985536 (.splitA 129040 .leaf .leaf) (.splitA 129040
  .leaf .leaf))) (.splitA 127008 (.splitP 16358277496660451020242944 .leaf .leaf) (.splitP 16358277496660451020242944 (.splitA
  129040 .leaf .leaf) (.splitA 129040 .leaf (.splitP 16414945894454886762807296 .leaf .leaf)))))) (.splitA 122944 .leaf (.splitP
  16698287883427065475629056 (.splitA 127008 .leaf (.splitP 16584951087838193990500352 (.splitA 129040 .leaf (.splitP
  16528282690043758247936000 .leaf .leaf)) (.splitA 129040 .leaf (.splitP 16641619485632629733064704 .leaf .leaf)))) (.splitA 127008
  .leaf (.splitA 129040 .leaf (.splitA 130056 (.splitP 16811624679015936960757760 .leaf .leaf) (.splitP 16811624679015936960757760
  .leaf (.splitP 16868293076810372703322112 .leaf .leaf))))))))))))))

def outwardRoot8 : Box := ⟨9671406556917033397649408,16924961474604808445886464,1024,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardTree8_pass :
    check (outwardLeafOK 8 (2^84)) outwardTree8 outwardRoot8 = true := by
  simp only [outwardTree8,outwardRoot8,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem outward_rectangle_8 {p a : ℝ} (hp : 1/2≤p) (hq : 1≤(8:ℝ)*(1-p))
    (ha : 1/(16*(8:ℝ))≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 8 p) (1-a) ≤ 2/exp 1 := by
  apply outward_of_tree outwardTree8 outwardTree8_pass
  constructor
  · norm_num [outwardRoot8]; exact hp
  constructor
  · norm_num [outwardRoot8] at hq ⊢
    linarith only [hq]
  constructor
  · norm_num [outwardRoot8,tiltScale17] at ha ⊢
    linarith only [ha]
  · norm_num [outwardRoot8,tiltScale17]; exact ha'

def outwardTree9 : Tree :=
  (.splitA 65991 (.splitA 33450 .leaf (.splitP 13432509106829213111943168 (.splitA 49720 (.splitP 11551957831873123254796288
  (.splitA 41585 .leaf (.splitP 10611682194395078326222848 (.splitA 45652 .leaf .leaf) .leaf)) .leaf) (.splitP
  11551957831873123254796288 (.splitA 57855 (.splitP 10611682194395078326222848 (.splitA 53787 .leaf .leaf) (.splitA 53787 .leaf
  .leaf)) (.splitP 10611682194395078326222848 (.splitA 61923 .leaf .leaf) (.splitA 61923 .leaf .leaf))) (.splitP
  12492233469351168183369728 (.splitA 57855 (.splitA 53787 .leaf .leaf) (.splitA 61923 .leaf .leaf)) (.splitA 57855 .leaf (.splitA
  61923 .leaf .leaf))))) .leaf)) (.splitP 13432509106829213111943168 (.splitA 98531 (.splitA 82261 (.splitP
  11551957831873123254796288 (.splitP 10611682194395078326222848 (.splitA 74126 (.splitA 70058 .leaf .leaf) .leaf) (.splitA 74126
  (.splitA 70058 .leaf .leaf) (.splitA 78193 .leaf .leaf))) (.splitP 12492233469351168183369728 (.splitA 74126 (.splitA 70058
  (.splitP 12022095650612145719083008 .leaf .leaf) (.splitP 12022095650612145719083008 .leaf .leaf)) (.splitA 78193 (.splitP
  12022095650612145719083008 .leaf .leaf) (.splitP 12022095650612145719083008 .leaf .leaf))) (.splitA 74126 (.splitA 70058 (.splitP
  12962371288090190647656448 .leaf .leaf) (.splitP 12962371288090190647656448 .leaf .leaf)) (.splitA 78193 (.splitP
  12962371288090190647656448 .leaf .leaf) (.splitP 12962371288090190647656448 .leaf .leaf))))) (.splitP 11551957831873123254796288
  (.splitP 10611682194395078326222848 (.splitA 90396 .leaf .leaf) (.splitA 90396 (.splitA 86328 .leaf .leaf) .leaf)) (.splitP
  12492233469351168183369728 (.splitA 90396 (.splitA 86328 (.splitP 12022095650612145719083008 .leaf .leaf) .leaf) (.splitA 94463
  .leaf .leaf)) (.splitA 90396 (.splitA 86328 (.splitP 12962371288090190647656448 .leaf .leaf) (.splitP 12962371288090190647656448
  .leaf .leaf)) (.splitA 94463 (.splitP 12962371288090190647656448 .leaf .leaf) (.splitP 12962371288090190647656448 .leaf
  .leaf)))))) (.splitA 114801 (.splitP 11551957831873123254796288 (.splitP 10611682194395078326222848 .leaf (.splitP
  11081820013134100790509568 .leaf .leaf)) (.splitP 12492233469351168183369728 (.splitP 12022095650612145719083008 .leaf (.splitA
  106666 .leaf .leaf)) (.splitP 12962371288090190647656448 (.splitA 106666 .leaf .leaf) (.splitA 106666 .leaf .leaf)))) (.splitP
  11551957831873123254796288 (.splitP 10611682194395078326222848 .leaf .leaf) (.splitP 12492233469351168183369728 (.splitP
  12022095650612145719083008 .leaf .leaf) (.splitP 12962371288090190647656448 .leaf .leaf))))) (.splitP 15313060381785302969090048
  (.splitA 98531 (.splitA 82261 (.splitP 14372784744307258040516608 (.splitA 74126 (.splitA 70058 .leaf (.splitP
  13902646925568235576229888 .leaf .leaf)) (.splitA 78193 (.splitP 13902646925568235576229888 .leaf .leaf) (.splitP
  13902646925568235576229888 .leaf .leaf))) (.splitA 74126 .leaf (.splitA 78193 .leaf .leaf))) (.splitP 14372784744307258040516608
  (.splitP 13902646925568235576229888 (.splitA 90396 (.splitA 86328 .leaf .leaf) (.splitP 13667578016198724344086528 .leaf .leaf))
  (.splitA 90396 (.splitP 14137715834937746808373248 .leaf .leaf) (.splitP 14137715834937746808373248 .leaf .leaf))) (.splitP
  14842922563046280504803328 (.splitA 90396 (.splitP 14607853653676769272659968 .leaf .leaf) (.splitP 14607853653676769272659968
  .leaf .leaf)) (.splitA 90396 .leaf (.splitP 15077991472415791736946688 .leaf .leaf))))) (.splitP 14372784744307258040516608
  (.splitA 114801 (.splitP 13902646925568235576229888 (.splitA 106666 (.splitP 13667578016198724344086528 .leaf .leaf) (.splitP
  13667578016198724344086528 .leaf .leaf)) (.splitA 106666 (.splitP 14137715834937746808373248 .leaf .leaf) (.splitP
  14137715834937746808373248 .leaf .leaf))) (.splitP 13902646925568235576229888 (.splitA 122936 .leaf .leaf) (.splitA 122936
  (.splitP 14137715834937746808373248 .leaf .leaf) .leaf))) (.splitA 114801 (.splitP 14842922563046280504803328 (.splitA 106666
  (.splitP 14607853653676769272659968 (.splitA 102598 .leaf .leaf) (.splitA 102598 .leaf .leaf)) (.splitP 14607853653676769272659968
  .leaf (.splitA 110733 .leaf .leaf))) (.splitA 106666 (.splitP 15077991472415791736946688 (.splitA 102598 .leaf .leaf) (.splitA
  102598 .leaf .leaf)) (.splitP 15077991472415791736946688 (.splitA 110733 .leaf .leaf) (.splitA 110733 .leaf .leaf)))) (.splitP
  14842922563046280504803328 (.splitA 122936 (.splitP 14607853653676769272659968 .leaf .leaf) (.splitP 14607853653676769272659968
  .leaf .leaf)) (.splitA 122936 (.splitP 15077991472415791736946688 (.splitA 118868 .leaf .leaf) (.splitA 118868 .leaf .leaf))
  (.splitP 15077991472415791736946688 .leaf (.splitA 127004 .leaf .leaf))))))) (.splitA 98531 (.splitA 82261 .leaf (.splitP
  16253336019263347897663488 (.splitP 15783198200524325433376768 (.splitA 90396 .leaf (.splitP 15548129291154814201233408 .leaf
  .leaf)) .leaf) .leaf)) (.splitP 16253336019263347897663488 (.splitA 114801 (.splitP 15783198200524325433376768 (.splitA 106666
  (.splitP 15548129291154814201233408 (.splitA 102598 .leaf .leaf) (.splitA 102598 .leaf .leaf)) (.splitP 15548129291154814201233408
  (.splitA 110733 .leaf (.splitP 15430594836470058585161728 .leaf .leaf)) (.splitA 110733 .leaf (.splitP 15665663745839569817305088
  .leaf .leaf)))) (.splitA 106666 (.splitP 16018267109893836665520128 .leaf .leaf) (.splitP 16018267109893836665520128 (.splitA
  110733 .leaf (.splitP 15900732655209081049448448 .leaf .leaf)) (.splitA 110733 .leaf .leaf)))) (.splitP 15783198200524325433376768
  (.splitA 122936 (.splitP 15548129291154814201233408 (.splitA 118868 (.splitP 15430594836470058585161728 .leaf .leaf) (.splitP
  15430594836470058585161728 .leaf .leaf)) (.splitA 118868 (.splitP 15665663745839569817305088 .leaf .leaf) (.splitP
  15665663745839569817305088 .leaf .leaf))) (.splitP 15548129291154814201233408 (.splitA 127004 (.splitP 15430594836470058585161728
  .leaf .leaf) (.splitP 15430594836470058585161728 .leaf .leaf)) (.splitP 15665663745839569817305088 (.splitA 127004 .leaf .leaf)
  (.splitA 127004 .leaf .leaf)))) (.splitA 122936 (.splitP 16018267109893836665520128 (.splitA 118868 (.splitP
  15900732655209081049448448 .leaf .leaf) (.splitP 15900732655209081049448448 .leaf .leaf)) (.splitA 118868 (.splitP
  16135801564578592281591808 .leaf .leaf) (.splitP 16135801564578592281591808 .leaf .leaf))) (.splitP 16018267109893836665520128
  (.splitP 15900732655209081049448448 (.splitA 127004 .leaf (.splitA 129038 .leaf .leaf)) (.splitA 127004 (.splitA 124970 .leaf
  .leaf) (.splitA 129038 .leaf .leaf))) (.splitP 16135801564578592281591808 (.splitA 127004 (.splitA 124970 .leaf .leaf) (.splitA
  129038 .leaf .leaf)) (.splitA 127004 (.splitA 124970 .leaf .leaf) (.splitA 129038 .leaf (.splitP 16194568791920970089627648 .leaf
  .leaf)))))))) (.splitA 114801 (.splitP 16723473838002370361950208 (.splitA 106666 .leaf (.splitP 16488404928632859129806848 .leaf
  .leaf)) .leaf) (.splitP 16723473838002370361950208 (.splitA 122936 (.splitP 16488404928632859129806848 (.splitA 118868 .leaf
  (.splitP 16370870473948103513735168 .leaf .leaf)) (.splitA 118868 .leaf (.splitP 16605939383317614745878528 .leaf .leaf)))
  (.splitP 16488404928632859129806848 (.splitP 16370870473948103513735168 (.splitA 127004 (.splitA 124970 .leaf .leaf) (.splitA
  129038 .leaf (.splitP 16312103246605725705699328 .leaf .leaf))) (.splitA 127004 (.splitA 124970 .leaf .leaf) (.splitA 129038 .leaf
  (.splitP 16429637701290481321771008 .leaf .leaf)))) (.splitP 16605939383317614745878528 (.splitA 127004 (.splitA 124970 .leaf
  .leaf) (.splitA 129038 .leaf (.splitP 16547172155975236937842688 .leaf .leaf))) (.splitA 127004 .leaf (.splitA 129038 .leaf
  (.splitP 16664706610659992553914368 .leaf .leaf)))))) (.splitA 122936 .leaf (.splitP 16958542747371881594093568 (.splitA 127004
  (.splitP 16841008292687125978021888 .leaf .leaf) (.splitP 16841008292687125978021888 (.splitA 129038 .leaf (.splitP
  16782241065344748169986048 .leaf .leaf)) (.splitA 129038 .leaf (.splitP 16899775520029503786057728 .leaf .leaf)))) (.splitA 127004
  .leaf (.splitA 129038 .leaf (.splitA 130055 (.splitP 17076077202056637210165248 .leaf .leaf) (.splitP 17076077202056637210165248
  (.splitP 17017309974714259402129408 .leaf .leaf) (.splitP 17134844429399015018201088 .leaf .leaf))))))))))))))

def outwardRoot9 : Box := ⟨9671406556917033397649408,17193611656741392826236928,910,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardTree9_pass :
    check (outwardLeafOK 9 (2^84)) outwardTree9 outwardRoot9 = true := by
  simp only [outwardTree9,outwardRoot9,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem outward_rectangle_9 {p a : ℝ} (hp : 1/2≤p) (hq : 1≤(9:ℝ)*(1-p))
    (ha : 1/(16*(9:ℝ))≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 9 p) (1-a) ≤ 2/exp 1 := by
  apply outward_of_tree outwardTree9 outwardTree9_pass
  constructor
  · norm_num [outwardRoot9]; exact hp
  constructor
  · norm_num [outwardRoot9] at hq ⊢
    linarith only [hq]
  constructor
  · norm_num [outwardRoot9,tiltScale17] at ha ⊢
    linarith only [ha]
  · norm_num [outwardRoot9,tiltScale17]; exact ha'

theorem outward_up_to_nine {n : ℕ} (hn : 3≤n) (hn9 : n≤9) {p a : ℝ}
    (hp : 1/2≤p) (hp' : p<1) (ha : 0≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  have hn0 : 0<n := by omega
  have hp0 : 0<p := by linarith only [hp]
  by_cases hT : a≤1/(16*(n:ℝ))
  · exact small_tilt_all_orders hn0 hp0 hp' ha hT
  by_cases hq : (n:ℝ)*(1-p)≤1
  · exact endpoint_only_sharp hn0 hp0 hp' ha' hq
  have hQ := le_of_not_ge hq
  have hA := le_of_not_ge hT
  interval_cases n
  · exact outward_rectangle_3 hp hQ hA ha'
  · exact outward_rectangle_4 hp hQ hA ha'
  · exact outward_rectangle_5 hp hQ hA ha'
  · exact outward_rectangle_6 hp hQ hA ha'
  · exact outward_rectangle_7 hp hQ hA ha'
  · exact outward_rectangle_8 hp hQ hA ha'
  · exact outward_rectangle_9 hp hQ hA ha'

theorem both_signs_up_to_nine {n : ℕ} (hn : 0<n) (hn9 : n≤9) {p a : ℝ}
    (hp : 0≤p) (hp' : p≤1) (ha : 0≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a) ≤ 2/exp 1 := by
  by_cases hn2 : n≤2
  · exact both_signs_up_to_two hn hn2 hp hp' ha ha'
  have upper (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) :
      2*a*sqrt a*deriv (signedMoment n q) (1-a) ≤ 2/exp 1 := by
    rcases hq0.eq_or_lt with he|hq
    · subst q
      rw [signedMoment_zero_deriv,mul_zero]
      positivity
    rcases hq1.eq_or_lt with he|hq1'
    · subst q
      rw [signedMoment_one_deriv,mul_zero]
      positivity
    rcases le_total q (1/2:ℝ) with h|h
    · exact derivative_inward_up_to_32 hn (by omega) hq h ha ha'
    · exact outward_up_to_nine (by omega) hn9 h hq1' ha ha'
  rw [lowerSignedMoment_reflect]
  exact ⟨upper p hp hp',upper (1-p) (by linarith only [hp']) (by linarith only [hp])⟩

#print axioms both_signs_up_to_nine
end SharpKL
