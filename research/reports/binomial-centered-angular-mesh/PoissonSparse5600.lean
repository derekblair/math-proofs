namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 12000
def capPath0 : List ℕ := [54,109,163,218,272,327,381,436,490,545,599,654,763,872,981,1090]
theorem capGood0 : poissonRouteCheck 0 1090 capPath0=true := by decide +kernel
#print axioms capGood0
def capPath1 : List ℕ := [1199,1308,1417,1526,1635,1744,1853,1962,2071,2180,2289,2398,2507,2616,2725,2834]
theorem capGood1 : poissonRouteCheck 1090 2834 capPath1=true := by decide +kernel
#print axioms capGood1
def capPath2 : List ℕ := [3052,3270,3488,3706,3924,4142,4360,4578,4796,5014,5232,5450,5668,5886,6104,6322]
theorem capGood2 : poissonRouteCheck 2834 6322 capPath2=true := by decide +kernel
#print axioms capGood2
def capPath3 : List ℕ := [6540,6758,6976,7194,7412,7630,7848,8066,8284,8502,8720,8938,9156,9374,9592,9810]
theorem capGood3 : poissonRouteCheck 6322 9810 capPath3=true := by decide +kernel
#print axioms capGood3
def capPath4 : List ℕ := [10028,10246,10464,10682,10900,11336,11554,11772,12208,12644,13080,13516,13952,14388,14824,15260]
theorem capGood4 : poissonRouteCheck 9810 15260 capPath4=true := by decide +kernel
#print axioms capGood4
def capPath5 : List ℕ := [15696,16132,16568,17004,17440,17876,18312,18748,19184,19620,20056,20492,20928,21364,21800,22236]
theorem capGood5 : poissonRouteCheck 15260 22236 capPath5=true := by decide +kernel
#print axioms capGood5
def capPath6 : List ℕ := [22672,23108,23544,23980,24416,24852,25288,25724,26160,26596,27032,27468,27904,28340,28776,29212]
theorem capGood6 : poissonRouteCheck 22236 29212 capPath6=true := by decide +kernel
#print axioms capGood6
def capPath7 : List ℕ := [29648,30084,30520,30956,31392,31828,32264,32700,33136,33572,34008,34444,34880,35316,35752,36188]
theorem capGood7 : poissonRouteCheck 29212 36188 capPath7=true := by decide +kernel
#print axioms capGood7
def capPath8 : List ℕ := [36624,37060,37496,37932,38368,38804,39240,39676,40112,40548,40984,41420,41856,42292,42728,43164]
theorem capGood8 : poissonRouteCheck 36188 43164 capPath8=true := by decide +kernel
#print axioms capGood8
def capPath9 : List ℕ := [43600,44036,44472,44908,45344,45780,46216,47088,47524,47960,48396,48832,49704,50576,51448,52320]
theorem capGood9 : poissonRouteCheck 43164 52320 capPath9=true := by decide +kernel
#print axioms capGood9
def capPath10 : List ℕ := [53192,54064,54936,55808,56680,57552,58424,59296,60168,61040,61912,62784,63656,64528,65400,66272]
theorem capGood10 : poissonRouteCheck 52320 66272 capPath10=true := by decide +kernel
#print axioms capGood10
def capPath11 : List ℕ := [67144,68016,68888,69760,70632,71504,72376,73248,74120,74992,75864,76736,77608,78480,79352,80224]
theorem capGood11 : poissonRouteCheck 66272 80224 capPath11=true := by decide +kernel
#print axioms capGood11
def capPath12 : List ℕ := [81096,81968,82840,83712,84584,85456,86328,87200,88072,88944,89816,90688,91560,92432,93304,94176]
theorem capGood12 : poissonRouteCheck 80224 94176 capPath12=true := by decide +kernel
#print axioms capGood12
def capPath13 : List ℕ := [95048,95920,96792,97664,98536,99408,100280,101152,102024,102896,103768,104640,105512,106384,107256,108128]
theorem capGood13 : poissonRouteCheck 94176 108128 capPath13=true := by decide +kernel
#print axioms capGood13
def capPath14 : List ℕ := [109000,109872,110744,111616,112488,113360,114232,115104,115976,116848,117720,118592,119464,120336,121208,122080]
theorem capGood14 : poissonRouteCheck 108128 122080 capPath14=true := by decide +kernel
#print axioms capGood14
def capPath15 : List ℕ := [122952,123824,124696,125568,126440,127312,128184,129056,129928,130800,131672,132544,133416,134288,135160,136032]
theorem capGood15 : poissonRouteCheck 122080 136032 capPath15=true := by decide +kernel
#print axioms capGood15
def capPath16 : List ℕ := [136904,137776,138648,139520,140392,141264,142136,143008,143880,144752,145624,146496,147368,148240,149112,149984]
theorem capGood16 : poissonRouteCheck 136032 149984 capPath16=true := by decide +kernel
#print axioms capGood16
def capPath17 : List ℕ := [150856,151728,152600,153472,154344,155216,156088,156960,157832,158704,159576,160448,161320,162192,163064,163936]
theorem capGood17 : poissonRouteCheck 149984 163936 capPath17=true := by decide +kernel
#print axioms capGood17
def capPath18 : List ℕ := [164808,165680,166552,167424,168296,169168,170040,170912,171784,172656,173528,174400,175272,176144,177016,177888]
theorem capGood18 : poissonRouteCheck 163936 177888 capPath18=true := by decide +kernel
#print axioms capGood18
def capPath19 : List ℕ := [178760,179632,180504,181376,182248,183120,183992,184864,185736,186608,187480,188352,189224,190096,190968,191840]
theorem capGood19 : poissonRouteCheck 177888 191840 capPath19=true := by decide +kernel
#print axioms capGood19
def capPath20 : List ℕ := [192712,193584,194456,195328,196200,197072,197944,198816,199688,200560,201432,202304,203176,204048,204920,205792]
theorem capGood20 : poissonRouteCheck 191840 205792 capPath20=true := by decide +kernel
#print axioms capGood20
def capPath21 : List ℕ := [206664,207536,208408,209280,210152,211024,211896,212768,213640,214512,215384,216256,217128,218000,218872,219744]
theorem capGood21 : poissonRouteCheck 205792 219744 capPath21=true := by decide +kernel
#print axioms capGood21
def capPath22 : List ℕ := [220616,221488,222360,223232,224104,224976,225848,226720,227592,228464,229336,230208,231080,231952,232824,233696]
theorem capGood22 : poissonRouteCheck 219744 233696 capPath22=true := by decide +kernel
#print axioms capGood22
def capPath23 : List ℕ := [234568,235440,236312,237184,238056,238928,239800,240672,241544,242416,243288,244160,245032,245904,246776,247648]
theorem capGood23 : poissonRouteCheck 233696 247648 capPath23=true := by decide +kernel
#print axioms capGood23
def capPath24 : List ℕ := [248520,249392,250264,251136,252008,252880,253752,254624,255496,256368,257240,258112,258984,259856,260728,261600]
theorem capGood24 : poissonRouteCheck 247648 261600 capPath24=true := by decide +kernel
#print axioms capGood24
def capPath25 : List ℕ := [262472,263344,264216,265088,265960,266832,267704,268576,269448,270320,271192,272064,272936,273808,274680,275552]
theorem capGood25 : poissonRouteCheck 261600 275552 capPath25=true := by decide +kernel
#print axioms capGood25
def capPath26 : List ℕ := [276424,277296,278168,279040,279912,280784,281656,282528,283400,284272,285144,286016,286888,287760,288632,289504]
theorem capGood26 : poissonRouteCheck 275552 289504 capPath26=true := by decide +kernel
#print axioms capGood26
def capPath27 : List ℕ := [290376,291248,292120,292992,293864,294300,294736,295608,296480,297352,298224,299096,299968,300840,301712,302584]
theorem capGood27 : poissonRouteCheck 289504 302584 capPath27=true := by decide +kernel
#print axioms capGood27
def capPath28 : List ℕ := [303456,304328,305200,306072,306508,306944,307816,308252,308688,309124,309560,310432,310868,311304,311740,312176]
theorem capGood28 : poissonRouteCheck 302584 312176 capPath28=true := by decide +kernel
#print axioms capGood28
def capPath29 : List ℕ := [312612,313048,313484,313920,314356,314792,315228,315664,316100,316536,316972,317408,317844,318280,318716,319152]
theorem capGood29 : poissonRouteCheck 312176 319152 capPath29=true := by decide +kernel
#print axioms capGood29
def capPath30 : List ℕ := [319588,320024,320460,320896,321332,321768,322204,322640,323076,323512,323948,324384,324820,325256,325692,326128]
theorem capGood30 : poissonRouteCheck 319152 326128 capPath30=true := by decide +kernel
#print axioms capGood30
def capPath31 : List ℕ := [326564,327000,327436,327872,328308,328744,329180,329616,330052,330488,330924,331360,331796,332232,332668,333104]
theorem capGood31 : poissonRouteCheck 326128 333104 capPath31=true := by decide +kernel
#print axioms capGood31
def capPath32 : List ℕ := [333540,333976,334412,334848,335284,335720,336156,336592,337028,337464,337900,338336,338772,339208,339644,340080]
theorem capGood32 : poissonRouteCheck 333104 340080 capPath32=true := by decide +kernel
#print axioms capGood32
def capPath33 : List ℕ := [340516,340952,341388,341824,342260,342696,343132,343568,344004,344440,344876,345312,345748,346184,346620,347056]
theorem capGood33 : poissonRouteCheck 340080 347056 capPath33=true := by decide +kernel
#print axioms capGood33
def capPath34 : List ℕ := [347492,347928,348364,348800,349236,349672,350108,350544,350980,351416,351852,352288,352724,353160,353596,354032]
theorem capGood34 : poissonRouteCheck 347056 354032 capPath34=true := by decide +kernel
#print axioms capGood34
def capPath35 : List ℕ := [354468,354904,355340,355776,356212,356648,357084,357520,357956,358392,358828,359264,359700,360136,360572,361008]
theorem capGood35 : poissonRouteCheck 354032 361008 capPath35=true := by decide +kernel
#print axioms capGood35
def capPath36 : List ℕ := [361444,361880,362316,362752,363188,363624,364060,364496,364932,365368,365804,366240,366676,367112,367548,367984]
theorem capGood36 : poissonRouteCheck 361008 367984 capPath36=true := by decide +kernel
#print axioms capGood36
def capPath37 : List ℕ := [368420,368856,369292,369728,370164,370600,371036,371472,371908,372344,372780,373216,373652,374088,374524,374960]
theorem capGood37 : poissonRouteCheck 367984 374960 capPath37=true := by decide +kernel
#print axioms capGood37
def capPath38 : List ℕ := [375396,375832,376268,376704,377140,377576,378012,378448,378884,379320,379756,380192,380628,381064,381500,381936]
theorem capGood38 : poissonRouteCheck 374960 381936 capPath38=true := by decide +kernel
#print axioms capGood38
def capPath39 : List ℕ := [382372,382808,383244,383680,384116,384552,384988,385424,385860,386296,386732,387168,387604,388040,388476,388912]
theorem capGood39 : poissonRouteCheck 381936 388912 capPath39=true := by decide +kernel
#print axioms capGood39
def capPath40 : List ℕ := [389348,389784,390220,390656,391092,391528,391746,391964,392400,392618,392836,393272,393708,394144,394580,395016]
theorem capGood40 : poissonRouteCheck 388912 395016 capPath40=true := by decide +kernel
#print axioms capGood40
def capPath41 : List ℕ := [395234,395452,395670,395888,396106,396324,396760,396978,397196,397632,397850,398068,398286,398504,398722,398940]
theorem capGood41 : poissonRouteCheck 395016 398940 capPath41=true := by decide +kernel
#print axioms capGood41
def capPath42 : List ℕ := [399158,399376,399594,399812,400030,400248,400466,400684,400902,401120,401338,401556,401774,401992,402210,402428]
theorem capGood42 : poissonRouteCheck 398940 402428 capPath42=true := by decide +kernel
#print axioms capGood42
def capPath43 : List ℕ := [402646,402864,403082,403300,403518,403736,403954,404172,404390,404608,404826,405044,405262,405480,405698,405916]
theorem capGood43 : poissonRouteCheck 402428 405916 capPath43=true := by decide +kernel
#print axioms capGood43
def capPath44 : List ℕ := [406134,406352,406570,406788,407006,407224,407442,407660,407878,408096,408314,408532,408750,408968,409186,409404]
theorem capGood44 : poissonRouteCheck 405916 409404 capPath44=true := by decide +kernel
#print axioms capGood44
def capPath45 : List ℕ := [409622,409840,410058,410276,410494,410712,410930,411148,411366,411584,411802,412020,412238,412456,412674,412892]
theorem capGood45 : poissonRouteCheck 409404 412892 capPath45=true := by decide +kernel
#print axioms capGood45
def capPath46 : List ℕ := [413110,413328,413546,413764,413982,414200,414418,414636,414854,415072,415290,415508,415726,415944,416162,416380]
theorem capGood46 : poissonRouteCheck 412892 416380 capPath46=true := by decide +kernel
#print axioms capGood46
def capPath47 : List ℕ := [416598,416816,417034,417252,417470,417688,417906,418124,418342,418560,418778,418996,419214,419432,419650,419868]
theorem capGood47 : poissonRouteCheck 416380 419868 capPath47=true := by decide +kernel
#print axioms capGood47
def capPath48 : List ℕ := [420086,420304,420522,420740,420958,421176,421394,421612,421830,422048,422266,422484,422702,422920,423138,423356]
theorem capGood48 : poissonRouteCheck 419868 423356 capPath48=true := by decide +kernel
#print axioms capGood48
def capPath49 : List ℕ := [423574,423792,424010,424228,424446,424664,424882,425100,425318,425536,425754,425972,426190,426408,426626,426844]
theorem capGood49 : poissonRouteCheck 423356 426844 capPath49=true := by decide +kernel
#print axioms capGood49
def capPath50 : List ℕ := [427062,427280,427498,427716,427934,428152,428370,428588,428806,429024,429242,429460,429678,429896,430114,430332]
theorem capGood50 : poissonRouteCheck 426844 430332 capPath50=true := by decide +kernel
#print axioms capGood50
def capPath51 : List ℕ := [430550,430768,430986,431204,431422,431640,431858,432076,432294,432512,432730,432948,433166,433384,433493,433602]
theorem capGood51 : poissonRouteCheck 430332 433602 capPath51=true := by decide +kernel
#print axioms capGood51
def capPath52 : List ℕ := [433711,433820,433929,434038,434256,434365,434474,434692,434910,435128,435346,435455,435564,435782,436000,436218]
theorem capGood52 : poissonRouteCheck 433602 436218 capPath52=true := by decide +kernel
#print axioms capGood52
def capPath53 : List ℕ := [436436,436545,436654,436763,436872,436981,437090,437308,437417,437526,437635,437744,437853,437962,438071,438180]
theorem capGood53 : poissonRouteCheck 436218 438180 capPath53=true := by decide +kernel
#print axioms capGood53
def capPath54 : List ℕ := [438289,438398,438507,438616,438725,438834,438943,439052,439161,439270,439379,439488,439597,439706,439815,439924]
theorem capGood54 : poissonRouteCheck 438180 439924 capPath54=true := by decide +kernel
#print axioms capGood54
def capPath55 : List ℕ := [440033,440142,440251,440360,440469,440578,440687,440796,440905,441014,441123,441232,441341,441450,441559,441668]
theorem capGood55 : poissonRouteCheck 439924 441668 capPath55=true := by decide +kernel
#print axioms capGood55
def capPath56 : List ℕ := [441777,441886,441995,442104,442213,442322,442431,442540,442649,442758,442867,442976,443085,443194,443303,443412]
theorem capGood56 : poissonRouteCheck 441668 443412 capPath56=true := by decide +kernel
#print axioms capGood56
def capPath57 : List ℕ := [443521,443630,443739,443848,443957,444066,444175,444284,444393,444502,444556,444611,444720,444829,444938,445047]
theorem capGood57 : poissonRouteCheck 443412 445047 capPath57=true := by decide +kernel
#print axioms capGood57
def capPath58 : List ℕ := [445156,445265,445374,445483,445592,445701,445810,445919,446028,446137,446246,446355,446464]
theorem capGood58 : poissonRouteCheck 445047 446464 capPath58=true := by decide +kernel
#print axioms capGood58
def capJoin0_0 : List ℕ := capPath0 ++ capPath1
theorem capJoin0_0_ok : poissonRouteCheck 0 2834 capJoin0_0=true := by
  change poissonRouteCheck 0 2834 (capPath0 ++ capPath1) = true
  exact poissonRoute_append (m:=1090) capGood0 capGood1
def capJoin0_2 : List ℕ := capPath2 ++ capPath3
theorem capJoin0_2_ok : poissonRouteCheck 2834 9810 capJoin0_2=true := by
  change poissonRouteCheck 2834 9810 (capPath2 ++ capPath3) = true
  exact poissonRoute_append (m:=6322) capGood2 capGood3
def capJoin0_4 : List ℕ := capPath4 ++ capPath5
theorem capJoin0_4_ok : poissonRouteCheck 9810 22236 capJoin0_4=true := by
  change poissonRouteCheck 9810 22236 (capPath4 ++ capPath5) = true
  exact poissonRoute_append (m:=15260) capGood4 capGood5
def capJoin0_6 : List ℕ := capPath6 ++ capPath7
theorem capJoin0_6_ok : poissonRouteCheck 22236 36188 capJoin0_6=true := by
  change poissonRouteCheck 22236 36188 (capPath6 ++ capPath7) = true
  exact poissonRoute_append (m:=29212) capGood6 capGood7
def capJoin0_8 : List ℕ := capPath8 ++ capPath9
theorem capJoin0_8_ok : poissonRouteCheck 36188 52320 capJoin0_8=true := by
  change poissonRouteCheck 36188 52320 (capPath8 ++ capPath9) = true
  exact poissonRoute_append (m:=43164) capGood8 capGood9
def capJoin0_10 : List ℕ := capPath10 ++ capPath11
theorem capJoin0_10_ok : poissonRouteCheck 52320 80224 capJoin0_10=true := by
  change poissonRouteCheck 52320 80224 (capPath10 ++ capPath11) = true
  exact poissonRoute_append (m:=66272) capGood10 capGood11
def capJoin0_12 : List ℕ := capPath12 ++ capPath13
theorem capJoin0_12_ok : poissonRouteCheck 80224 108128 capJoin0_12=true := by
  change poissonRouteCheck 80224 108128 (capPath12 ++ capPath13) = true
  exact poissonRoute_append (m:=94176) capGood12 capGood13
def capJoin0_14 : List ℕ := capPath14 ++ capPath15
theorem capJoin0_14_ok : poissonRouteCheck 108128 136032 capJoin0_14=true := by
  change poissonRouteCheck 108128 136032 (capPath14 ++ capPath15) = true
  exact poissonRoute_append (m:=122080) capGood14 capGood15
def capJoin0_16 : List ℕ := capPath16 ++ capPath17
theorem capJoin0_16_ok : poissonRouteCheck 136032 163936 capJoin0_16=true := by
  change poissonRouteCheck 136032 163936 (capPath16 ++ capPath17) = true
  exact poissonRoute_append (m:=149984) capGood16 capGood17
def capJoin0_18 : List ℕ := capPath18 ++ capPath19
theorem capJoin0_18_ok : poissonRouteCheck 163936 191840 capJoin0_18=true := by
  change poissonRouteCheck 163936 191840 (capPath18 ++ capPath19) = true
  exact poissonRoute_append (m:=177888) capGood18 capGood19
def capJoin0_20 : List ℕ := capPath20 ++ capPath21
theorem capJoin0_20_ok : poissonRouteCheck 191840 219744 capJoin0_20=true := by
  change poissonRouteCheck 191840 219744 (capPath20 ++ capPath21) = true
  exact poissonRoute_append (m:=205792) capGood20 capGood21
def capJoin0_22 : List ℕ := capPath22 ++ capPath23
theorem capJoin0_22_ok : poissonRouteCheck 219744 247648 capJoin0_22=true := by
  change poissonRouteCheck 219744 247648 (capPath22 ++ capPath23) = true
  exact poissonRoute_append (m:=233696) capGood22 capGood23
def capJoin0_24 : List ℕ := capPath24 ++ capPath25
theorem capJoin0_24_ok : poissonRouteCheck 247648 275552 capJoin0_24=true := by
  change poissonRouteCheck 247648 275552 (capPath24 ++ capPath25) = true
  exact poissonRoute_append (m:=261600) capGood24 capGood25
def capJoin0_26 : List ℕ := capPath26 ++ capPath27
theorem capJoin0_26_ok : poissonRouteCheck 275552 302584 capJoin0_26=true := by
  change poissonRouteCheck 275552 302584 (capPath26 ++ capPath27) = true
  exact poissonRoute_append (m:=289504) capGood26 capGood27
def capJoin0_28 : List ℕ := capPath28 ++ capPath29
theorem capJoin0_28_ok : poissonRouteCheck 302584 319152 capJoin0_28=true := by
  change poissonRouteCheck 302584 319152 (capPath28 ++ capPath29) = true
  exact poissonRoute_append (m:=312176) capGood28 capGood29
def capJoin0_30 : List ℕ := capPath30 ++ capPath31
theorem capJoin0_30_ok : poissonRouteCheck 319152 333104 capJoin0_30=true := by
  change poissonRouteCheck 319152 333104 (capPath30 ++ capPath31) = true
  exact poissonRoute_append (m:=326128) capGood30 capGood31
def capJoin0_32 : List ℕ := capPath32 ++ capPath33
theorem capJoin0_32_ok : poissonRouteCheck 333104 347056 capJoin0_32=true := by
  change poissonRouteCheck 333104 347056 (capPath32 ++ capPath33) = true
  exact poissonRoute_append (m:=340080) capGood32 capGood33
def capJoin0_34 : List ℕ := capPath34 ++ capPath35
theorem capJoin0_34_ok : poissonRouteCheck 347056 361008 capJoin0_34=true := by
  change poissonRouteCheck 347056 361008 (capPath34 ++ capPath35) = true
  exact poissonRoute_append (m:=354032) capGood34 capGood35
def capJoin0_36 : List ℕ := capPath36 ++ capPath37
theorem capJoin0_36_ok : poissonRouteCheck 361008 374960 capJoin0_36=true := by
  change poissonRouteCheck 361008 374960 (capPath36 ++ capPath37) = true
  exact poissonRoute_append (m:=367984) capGood36 capGood37
def capJoin0_38 : List ℕ := capPath38 ++ capPath39
theorem capJoin0_38_ok : poissonRouteCheck 374960 388912 capJoin0_38=true := by
  change poissonRouteCheck 374960 388912 (capPath38 ++ capPath39) = true
  exact poissonRoute_append (m:=381936) capGood38 capGood39
def capJoin0_40 : List ℕ := capPath40 ++ capPath41
theorem capJoin0_40_ok : poissonRouteCheck 388912 398940 capJoin0_40=true := by
  change poissonRouteCheck 388912 398940 (capPath40 ++ capPath41) = true
  exact poissonRoute_append (m:=395016) capGood40 capGood41
def capJoin0_42 : List ℕ := capPath42 ++ capPath43
theorem capJoin0_42_ok : poissonRouteCheck 398940 405916 capJoin0_42=true := by
  change poissonRouteCheck 398940 405916 (capPath42 ++ capPath43) = true
  exact poissonRoute_append (m:=402428) capGood42 capGood43
def capJoin0_44 : List ℕ := capPath44 ++ capPath45
theorem capJoin0_44_ok : poissonRouteCheck 405916 412892 capJoin0_44=true := by
  change poissonRouteCheck 405916 412892 (capPath44 ++ capPath45) = true
  exact poissonRoute_append (m:=409404) capGood44 capGood45
def capJoin0_46 : List ℕ := capPath46 ++ capPath47
theorem capJoin0_46_ok : poissonRouteCheck 412892 419868 capJoin0_46=true := by
  change poissonRouteCheck 412892 419868 (capPath46 ++ capPath47) = true
  exact poissonRoute_append (m:=416380) capGood46 capGood47
def capJoin0_48 : List ℕ := capPath48 ++ capPath49
theorem capJoin0_48_ok : poissonRouteCheck 419868 426844 capJoin0_48=true := by
  change poissonRouteCheck 419868 426844 (capPath48 ++ capPath49) = true
  exact poissonRoute_append (m:=423356) capGood48 capGood49
def capJoin0_50 : List ℕ := capPath50 ++ capPath51
theorem capJoin0_50_ok : poissonRouteCheck 426844 433602 capJoin0_50=true := by
  change poissonRouteCheck 426844 433602 (capPath50 ++ capPath51) = true
  exact poissonRoute_append (m:=430332) capGood50 capGood51
def capJoin0_52 : List ℕ := capPath52 ++ capPath53
theorem capJoin0_52_ok : poissonRouteCheck 433602 438180 capJoin0_52=true := by
  change poissonRouteCheck 433602 438180 (capPath52 ++ capPath53) = true
  exact poissonRoute_append (m:=436218) capGood52 capGood53
def capJoin0_54 : List ℕ := capPath54 ++ capPath55
theorem capJoin0_54_ok : poissonRouteCheck 438180 441668 capJoin0_54=true := by
  change poissonRouteCheck 438180 441668 (capPath54 ++ capPath55) = true
  exact poissonRoute_append (m:=439924) capGood54 capGood55
def capJoin0_56 : List ℕ := capPath56 ++ capPath57
theorem capJoin0_56_ok : poissonRouteCheck 441668 445047 capJoin0_56=true := by
  change poissonRouteCheck 441668 445047 (capPath56 ++ capPath57) = true
  exact poissonRoute_append (m:=443412) capGood56 capGood57
def capJoin1_0 : List ℕ := capJoin0_0 ++ capJoin0_2
theorem capJoin1_0_ok : poissonRouteCheck 0 9810 capJoin1_0=true := by
  change poissonRouteCheck 0 9810 (capJoin0_0 ++ capJoin0_2) = true
  exact poissonRoute_append (m:=2834) capJoin0_0_ok capJoin0_2_ok
def capJoin1_4 : List ℕ := capJoin0_4 ++ capJoin0_6
theorem capJoin1_4_ok : poissonRouteCheck 9810 36188 capJoin1_4=true := by
  change poissonRouteCheck 9810 36188 (capJoin0_4 ++ capJoin0_6) = true
  exact poissonRoute_append (m:=22236) capJoin0_4_ok capJoin0_6_ok
def capJoin1_8 : List ℕ := capJoin0_8 ++ capJoin0_10
theorem capJoin1_8_ok : poissonRouteCheck 36188 80224 capJoin1_8=true := by
  change poissonRouteCheck 36188 80224 (capJoin0_8 ++ capJoin0_10) = true
  exact poissonRoute_append (m:=52320) capJoin0_8_ok capJoin0_10_ok
def capJoin1_12 : List ℕ := capJoin0_12 ++ capJoin0_14
theorem capJoin1_12_ok : poissonRouteCheck 80224 136032 capJoin1_12=true := by
  change poissonRouteCheck 80224 136032 (capJoin0_12 ++ capJoin0_14) = true
  exact poissonRoute_append (m:=108128) capJoin0_12_ok capJoin0_14_ok
def capJoin1_16 : List ℕ := capJoin0_16 ++ capJoin0_18
theorem capJoin1_16_ok : poissonRouteCheck 136032 191840 capJoin1_16=true := by
  change poissonRouteCheck 136032 191840 (capJoin0_16 ++ capJoin0_18) = true
  exact poissonRoute_append (m:=163936) capJoin0_16_ok capJoin0_18_ok
def capJoin1_20 : List ℕ := capJoin0_20 ++ capJoin0_22
theorem capJoin1_20_ok : poissonRouteCheck 191840 247648 capJoin1_20=true := by
  change poissonRouteCheck 191840 247648 (capJoin0_20 ++ capJoin0_22) = true
  exact poissonRoute_append (m:=219744) capJoin0_20_ok capJoin0_22_ok
def capJoin1_24 : List ℕ := capJoin0_24 ++ capJoin0_26
theorem capJoin1_24_ok : poissonRouteCheck 247648 302584 capJoin1_24=true := by
  change poissonRouteCheck 247648 302584 (capJoin0_24 ++ capJoin0_26) = true
  exact poissonRoute_append (m:=275552) capJoin0_24_ok capJoin0_26_ok
def capJoin1_28 : List ℕ := capJoin0_28 ++ capJoin0_30
theorem capJoin1_28_ok : poissonRouteCheck 302584 333104 capJoin1_28=true := by
  change poissonRouteCheck 302584 333104 (capJoin0_28 ++ capJoin0_30) = true
  exact poissonRoute_append (m:=319152) capJoin0_28_ok capJoin0_30_ok
def capJoin1_32 : List ℕ := capJoin0_32 ++ capJoin0_34
theorem capJoin1_32_ok : poissonRouteCheck 333104 361008 capJoin1_32=true := by
  change poissonRouteCheck 333104 361008 (capJoin0_32 ++ capJoin0_34) = true
  exact poissonRoute_append (m:=347056) capJoin0_32_ok capJoin0_34_ok
def capJoin1_36 : List ℕ := capJoin0_36 ++ capJoin0_38
theorem capJoin1_36_ok : poissonRouteCheck 361008 388912 capJoin1_36=true := by
  change poissonRouteCheck 361008 388912 (capJoin0_36 ++ capJoin0_38) = true
  exact poissonRoute_append (m:=374960) capJoin0_36_ok capJoin0_38_ok
def capJoin1_40 : List ℕ := capJoin0_40 ++ capJoin0_42
theorem capJoin1_40_ok : poissonRouteCheck 388912 405916 capJoin1_40=true := by
  change poissonRouteCheck 388912 405916 (capJoin0_40 ++ capJoin0_42) = true
  exact poissonRoute_append (m:=398940) capJoin0_40_ok capJoin0_42_ok
def capJoin1_44 : List ℕ := capJoin0_44 ++ capJoin0_46
theorem capJoin1_44_ok : poissonRouteCheck 405916 419868 capJoin1_44=true := by
  change poissonRouteCheck 405916 419868 (capJoin0_44 ++ capJoin0_46) = true
  exact poissonRoute_append (m:=412892) capJoin0_44_ok capJoin0_46_ok
def capJoin1_48 : List ℕ := capJoin0_48 ++ capJoin0_50
theorem capJoin1_48_ok : poissonRouteCheck 419868 433602 capJoin1_48=true := by
  change poissonRouteCheck 419868 433602 (capJoin0_48 ++ capJoin0_50) = true
  exact poissonRoute_append (m:=426844) capJoin0_48_ok capJoin0_50_ok
def capJoin1_52 : List ℕ := capJoin0_52 ++ capJoin0_54
theorem capJoin1_52_ok : poissonRouteCheck 433602 441668 capJoin1_52=true := by
  change poissonRouteCheck 433602 441668 (capJoin0_52 ++ capJoin0_54) = true
  exact poissonRoute_append (m:=438180) capJoin0_52_ok capJoin0_54_ok
def capJoin1_56 : List ℕ := capJoin0_56 ++ capPath58
theorem capJoin1_56_ok : poissonRouteCheck 441668 446464 capJoin1_56=true := by
  change poissonRouteCheck 441668 446464 (capJoin0_56 ++ capPath58) = true
  exact poissonRoute_append (m:=445047) capJoin0_56_ok capGood58
def capJoin2_0 : List ℕ := capJoin1_0 ++ capJoin1_4
theorem capJoin2_0_ok : poissonRouteCheck 0 36188 capJoin2_0=true := by
  change poissonRouteCheck 0 36188 (capJoin1_0 ++ capJoin1_4) = true
  exact poissonRoute_append (m:=9810) capJoin1_0_ok capJoin1_4_ok
def capJoin2_8 : List ℕ := capJoin1_8 ++ capJoin1_12
theorem capJoin2_8_ok : poissonRouteCheck 36188 136032 capJoin2_8=true := by
  change poissonRouteCheck 36188 136032 (capJoin1_8 ++ capJoin1_12) = true
  exact poissonRoute_append (m:=80224) capJoin1_8_ok capJoin1_12_ok
def capJoin2_16 : List ℕ := capJoin1_16 ++ capJoin1_20
theorem capJoin2_16_ok : poissonRouteCheck 136032 247648 capJoin2_16=true := by
  change poissonRouteCheck 136032 247648 (capJoin1_16 ++ capJoin1_20) = true
  exact poissonRoute_append (m:=191840) capJoin1_16_ok capJoin1_20_ok
def capJoin2_24 : List ℕ := capJoin1_24 ++ capJoin1_28
theorem capJoin2_24_ok : poissonRouteCheck 247648 333104 capJoin2_24=true := by
  change poissonRouteCheck 247648 333104 (capJoin1_24 ++ capJoin1_28) = true
  exact poissonRoute_append (m:=302584) capJoin1_24_ok capJoin1_28_ok
def capJoin2_32 : List ℕ := capJoin1_32 ++ capJoin1_36
theorem capJoin2_32_ok : poissonRouteCheck 333104 388912 capJoin2_32=true := by
  change poissonRouteCheck 333104 388912 (capJoin1_32 ++ capJoin1_36) = true
  exact poissonRoute_append (m:=361008) capJoin1_32_ok capJoin1_36_ok
def capJoin2_40 : List ℕ := capJoin1_40 ++ capJoin1_44
theorem capJoin2_40_ok : poissonRouteCheck 388912 419868 capJoin2_40=true := by
  change poissonRouteCheck 388912 419868 (capJoin1_40 ++ capJoin1_44) = true
  exact poissonRoute_append (m:=405916) capJoin1_40_ok capJoin1_44_ok
def capJoin2_48 : List ℕ := capJoin1_48 ++ capJoin1_52
theorem capJoin2_48_ok : poissonRouteCheck 419868 441668 capJoin2_48=true := by
  change poissonRouteCheck 419868 441668 (capJoin1_48 ++ capJoin1_52) = true
  exact poissonRoute_append (m:=433602) capJoin1_48_ok capJoin1_52_ok
def capJoin3_0 : List ℕ := capJoin2_0 ++ capJoin2_8
theorem capJoin3_0_ok : poissonRouteCheck 0 136032 capJoin3_0=true := by
  change poissonRouteCheck 0 136032 (capJoin2_0 ++ capJoin2_8) = true
  exact poissonRoute_append (m:=36188) capJoin2_0_ok capJoin2_8_ok
def capJoin3_16 : List ℕ := capJoin2_16 ++ capJoin2_24
theorem capJoin3_16_ok : poissonRouteCheck 136032 333104 capJoin3_16=true := by
  change poissonRouteCheck 136032 333104 (capJoin2_16 ++ capJoin2_24) = true
  exact poissonRoute_append (m:=247648) capJoin2_16_ok capJoin2_24_ok
def capJoin3_32 : List ℕ := capJoin2_32 ++ capJoin2_40
theorem capJoin3_32_ok : poissonRouteCheck 333104 419868 capJoin3_32=true := by
  change poissonRouteCheck 333104 419868 (capJoin2_32 ++ capJoin2_40) = true
  exact poissonRoute_append (m:=388912) capJoin2_32_ok capJoin2_40_ok
def capJoin3_48 : List ℕ := capJoin2_48 ++ capJoin1_56
theorem capJoin3_48_ok : poissonRouteCheck 419868 446464 capJoin3_48=true := by
  change poissonRouteCheck 419868 446464 (capJoin2_48 ++ capJoin1_56) = true
  exact poissonRoute_append (m:=441668) capJoin2_48_ok capJoin1_56_ok
def capJoin4_0 : List ℕ := capJoin3_0 ++ capJoin3_16
theorem capJoin4_0_ok : poissonRouteCheck 0 333104 capJoin4_0=true := by
  change poissonRouteCheck 0 333104 (capJoin3_0 ++ capJoin3_16) = true
  exact poissonRoute_append (m:=136032) capJoin3_0_ok capJoin3_16_ok
def capJoin4_32 : List ℕ := capJoin3_32 ++ capJoin3_48
theorem capJoin4_32_ok : poissonRouteCheck 333104 446464 capJoin4_32=true := by
  change poissonRouteCheck 333104 446464 (capJoin3_32 ++ capJoin3_48) = true
  exact poissonRoute_append (m:=419868) capJoin3_32_ok capJoin3_48_ok
def capJoin5_0 : List ℕ := capJoin4_0 ++ capJoin4_32
theorem capJoin5_0_ok : poissonRouteCheck 0 446464 capJoin5_0=true := by
  change poissonRouteCheck 0 446464 (capJoin4_0 ++ capJoin4_32) = true
  exact poissonRoute_append (m:=333104) capJoin4_0_ok capJoin4_32_ok
def fullRoute5600 : List ℕ := capJoin5_0
theorem fullRoute5600_ok : poissonRouteCheck 0 (436*1024) fullRoute5600=true := capJoin5_0_ok
theorem agrawal_IV1_sparse_from_5600
    {n : ℕ} {p a : ℝ} (hn : 5600 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a :=
  sparse_from_5600_of_local_head hn hp hp₂ hvar ha ha₁ (localPoisson5600_of_route fullRoute5600_ok)
#print axioms agrawal_IV1_sparse_from_5600
end AgrawalIV1
