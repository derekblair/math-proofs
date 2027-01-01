"""Resume from a published pair of ordered complements.

Supply only later logs from the chosen published restart. This incremental
check trusts the previous digests and counts. check_probe_replay.py can
rebuild independently from the original intervals and all the old logs.
For an already published destination, check both stops before writing it.
Neither comparison proves that the native processes actually ran.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import sys

from check_affine import START, W, seed
from check_affine_focus import seek
from check_column_index import Columns
from check_div_receipts import validate
from check_order_tables import interior
from check_probe_slices import address, compare, cuts
from check_sample_order import check

BASE = ((6783, 36461305839558285, "5060774b9f14639c5759a9e8f540e858caeb7de83c899ae37bda967b71b9091a"),
        (72978, 41586727182870237, "24947d82d6e34af35bbc89d7982136af609e295c615f72100a74af7b31157a56"))
BASES = {
    4: BASE,
    6: ((6781, 40188856942715944, "34eae30142acd6051a60a294f01a772f0b0288dafd10a64cbd4a20732003822e"),
        (72976, 45314278286027896, "ced3273ad682b94ee88f0c92b08120484a456540011135f640c60776ac40c364")),
    8: ((6779, 42751567548725271, "bc046d4a69deb82070fb4da968cf61da612c3058b38685b6b481a5173d48ce02"),
        (72974, 47876988892037223, "c73946a5fa2c0aba56938d32fa34f94909469d98e57e2dd26dda2d791a426441")),
    9: ((6778, 44906553224591494, "7d6f447f02128cc5396a955d2d0e775dbb463003b2716f46aad920e879236c72"),
        (72973, 50031974567903446, "2dcc27ded9bcfbbbfc5b6889f1764cf8b03875131dcdbd2a5dbbb840b18fc23c")),
    10: ((6777, 45896698403309173, "bc01be05d020a6826abd0991491e433ba9956670b1a13c2c95d07e42a854f6b0"),
         (72972, 51022119746621125, "f1b862067b1e8f3d39fe2c97cc7b86159e5f0f489e10acc17e0897e24538fee4")),
    11: ((6776, 47469263830601225, "4137e28fcd797cd91fa222264d341eeae8866ff718ee5f38113000bbd2f34447"),
         (72971, 52594685173913177, "7075eaa1c31943726208509dd0337e8d545ed513cd9d23a2e6776a35320317d7")),
    12: ((6775, 49624249506467650, "f6cccc0dfe3a038b8c4f3be5fbccdd164fc4a552a93ca88d9f62946bd24ce46c"),
         (72970, 54749670849779602, "af2eee8168c0cb3cd15013a7b2951f0a4f1909af45af4bab7df0bc941ec4549b")),
    13: ((6774, 50614394685185527, "f6bee86128643eb132d524e78a71e9f221f2ffc2cfe9fc8a9817702ec9a865ec"),
         (72969, 55739816028497479, "69a501d6bdea98b2ec15e4e87a10888d3714dd6344cb9f889f19a1cf7aa3d1e6")),
    14: ((6773, 52186960112477777, "a3e024f89b9faff47467c4c8fe6ecc1e0e0491d7dde7db8cab18784e6202a763"),
         (72968, 57312381455789729, "9f627701dff37840e06cb6d0d19246730db8ffacd3504d23d1f8fb49de948dcc")),
    15: ((6772, 54341945788344400, "43677c3e1f31eadf70502a44b373b1741a24e72787256340887bfe29e9cfaa9b"),
         (72967, 59467367131656352, "972337f84288f45fe2096cb7076669953f74beac655380d555873f7238269c1e")),
    16: ((6771, 55332090967062470, "057f3d008986fda2f2cc5c7cda6b84e602949479da8f05e209907f4acc872c4e"),
         (72966, 60457512310374422, "3453106e66825f3b62c86537c92f98a49db3eac447feaa8169a494549ec151d8")),
    17: ((6770, 56904656394354913, "16767ec16d534ac1265f0f1ebce78e47299350cfefc6bc261455a37c8828637d"),
         (72965, 62030077737666865, "6406cd951366f2c7eede8e54900d1fc2c4a76bde25864587b4f5fd32f266fe56")),
    18: ((6769, 59059642070221729, "37c660f25a55cd0a22654d89faab9e8f35c0a78a4668648526115d1cfdd61349"),
         (72964, 64185063413533681, "747f7d961aff717fa757964121a79f4ad673e0411ea41350cfa23156f1d4077c")),
    19: ((6768, 60049787248939988, "6df1f4fcb5bd8c3548f33b37cd9f42e0bbc7451f34ca7add0706a6d730495dc4"),
         (72963, 65175208592251940, "ab2d88e6b93cce90d40abb93d60ee0873ec8ff30d35144408d53bc23949a8a55")),
    20: ((6767, 61622352676232620, "a79bc0d0720231596b3590b9146ae45311dfff8a28ee418917faec1fdb62e05a"),
         (72962, 66747774019544572, "9d578de7f86c7ab37ac9dad4a797148e5db156607f26a79981964c36331e48e0")),
    21: ((6766, 63777338352099625, "cddec4feaa8d0e20c82993f0a3f5a722f343ad0bc86f60f43e2a0695bea8d82c"),
         (72961, 68902759695411577, "7f7abf2f6fe4b21c9b62aff999cae13adbad06469159ccc3dfda981149e55a3c")),
    22: ((6765, 64767483530818068, "6525ae646f441a4e5ff075e0a927d30c6a8dade30d54b78efde235194202219e"),
         (72960, 69892904874130020, "e3bffa8639c3cd90e6803de6682a8d524b5dd23a57826395ca111cf997133e6e")),
    23: ((6764, 66340048958110884, "e9e9bf6a27957e4ebef78e4d58614913e9ae4a280db07759e6495e14b228c49f"),
         (72959, 71465470301422836, "7472c7e37fb72cd8375f6843f7ffb6736a7e24000be2e6182860bdeb38293904")),
    24: ((6763, 68495034633978073, "d0f72737385b26a62ef0d7e5cc6bd1dc94843b5813f8b628082ed3ef80ea20cb"),
         (72958, 73620455977290025, "a61b109b99e7017307d009bce2c25d8f3de6bdf4effc70bbde227a83b2f9a4d4")),
    25: ((6762, 69485179812696696, "311c529af85c9d006c1da4707ad6cc127fcb96c8801100ed3862108e225de7c5"),
         (72957, 74610601156008648, "a4ce327f953e9e7295cbcbe63cef9d13c610a15a3330fee578bae7e87858ce8f")),
    26: ((6761, 71057745239989692, "3959957ca12e820a7ba46ba02e86037f6ecc4cc3f8ed1dbb75b380acf6883ba0"),
         (72956, 76183166583301644, "11d52ae3c1731c05fe61fbd6f9af460effa8dfdc776a80f35cbdc8eebd530343")),
    27: ((6760, 73212730915857061, "5e46a8773b14a0697cc7d69fe0e58cfc2ddae09b19c75321aae7f3d20efad396"),
         (72955, 78338152259169013, "0fcc30df42677a50ed8561bc9286d8ad480e959d64da7d7391427929a0c3f225")),
    28: ((6759, 74202876094575859, "c5436f82bfa565bafeadb18d9de952369da689e36e74120497074e38de06e97d"),
         (72954, 79328297437887811, "c39bb87f6809aaac795602378ffd711c0ff0fd5983d4890b055e66a267345e89")),
    29: ((6758, 75775441521869030, "a6a2ee0990c45b73243ceb894404dad99bfe7ee3c4b13c394163b784ad3853ec"),
         (72953, 80900862865180982, "03eedb4f66b4d2234e9f0505b4d317c2e7a740971c2ac42d0b3e8fa08979e7ce")),
    30: ((6757, 77930427197736574, "c4bee13ec1776c44788b8dbb4f1026fda8817ec8ef12742a25158542158b4a2a"),
         (72952, 83055848541048526, "a1851cd694bb94931c789259e662c0164cd631aeb65d9847e8f6108470629e9e")),
    31: ((6756, 78920572376455543, "e3acaa62bd31c155a48371424092494e8c2216bb1c9b6ecaf32bb95e015bc6ec"),
         (72951, 84045993719767495, "188a755d65d7e40cbff5fb9c5300a4ff4a85209a79928e31aebee629d8733a1c")),
    32: ((6755, 80493137803748885, "f6acc7365dba96037f535f5fb9c8adf83888e22ca5bebf1435862cc00a6a6ad4"),
         (72950, 85618559147060837, "78c96210b2215eef900653c74c03f651063e2b50dfb747ae6489904a6a35e1d8")),
    33: ((6754, 82648123479616600, "75f68a0bed916b90eb5fb643ee18602c0764ef71fc760124b42aef032b5351ec"),
         (72949, 87773544822928552, "36a752122f53c415ab1b531e98c03fa58b09604733ae9f0d6bee163110b93307")),
    34: ((6753, 83638268658335735, "2594ef6ffe1b4ede144acc0e82a8ca0719980756f46c9f1b6254938076e077f4"),
         (72948, 88763690001647687, "a12588d8b156c2c2c3b7513e92b3ed9f428b706bcba688690267e4e5f10ca896")),
    35: ((6752, 85210834085629243, "1f0490323c34b8db2b705cf3b6f0eb6bd8752082383bcf9808d3b63c9c121354"),
         (72947, 90336255428941195, "13103be07c0a00345a9456363f0c7c3792f49b1aec44d60cce043805b3b4a606")),
    36: ((6751, 87365819761497124, "eed86b10743ff75b865ac8b341dd9ed83ed24eaad03fc730d7973c70c0c2bcf0"),
         (72946, 92491241104809076, "00d03ad9ab992734e1fbda9c6ffe505b76077f67298074607d2fa97dee2eb8d9")),
    37: ((6750, 88355964940216421, "cdcf4fa36612cc88ec5c44a21c495da9c88462e53161b5f13c93e8c4f8b2c71f"),
         (72945, 93481386283528373, "3ee99239dfa1e3bd96c71e729f090b15be56c760bcc03020a3814e7b6c214804")),
    38: ((6749, 89928530367510091, "7fe885f3f1448b9e444c9881f82683e6c12fc56c715885a864fbcb27f109979f"),
         (72944, 95053951710822043, "a0cfece5eecba6fef4f36bda3f93baa7a31830e866b8d67e7de72e8fd7a0c061")),
    39: ((6748, 92083516043378134, "6f9e20c13e4f3bc31d8d18226b22b71b5defd102ff1ffcaa13839e45579f914e"),
         (72943, 97208937386690086, "bc8d6ffb6a202be41c278d97d8a481fc54ac9f1363a6176fd9c2281fc75489b3")),
    40: ((6747, 93073661222097588, "08b5ad9b242f2e8dbaf15e7181b8e211973d4ecb60e5f420cc235f21106cb877"),
         (72942, 98199082565409540, "7e2c8a92a9e904e4081915a667d1585385f2212e1835e8b793414fea85d543d4")),
    41: ((6746, 94646226649391415, "f43820f4bd276da1799ff9af8c447e43b502eeb90c5c35ab7a13ed3229fae0c7"),
         (72941, 99771647992703367, "68e22d0cf728d8696e0afcb8574e8101981b9a037cce23799770faa8d547d412")),
    42: ((6745, 96801212325259615, "6f30ebe9c6f084a2e69cbf03388831b90f7a06075e2d270adbee6b6b3e4dd8a6"),
         (72940, 101926633668571567, "f28468bfc4f60c5586af6219d703c5d7696cc06404fe9e91e080456175d056f2")),
    43: ((6744, 97791357503979222, "e7643074d0d565e1eeca4cfb3acda65c4b7d9696648123252fa86307c2b39d32"),
         (72939, 102916778847291174, "8197bbaa38cda64d22b2cd555307a776bb1bc2bab59a99fa4b11dd24a6930bc2")),
    44: ((6743, 99363922931273202, "ccff304a75b796d65e058ef05b18e16f189135bbe70a74bbe63cee8cc77d6d99"),
         (72938, 104489344274585154, "e21026a32c7f25f773632f845005eb1ff0cf21999f17a6e8826b73c05f42f8f2")),
    45: ((6742, 101518908607141555, "638b3ad9d286da015d5ed4261f459e2e82475e74ab0b914b9647c8a90ebaec4b"),
         (72937, 106644329950453507, "7184988469c6b9400a4aef12ceca8c862f8caae0d08cd7daf49978bedb742eae")),
    46: ((6741, 102509053785861310, "1fe35987fce28e69d26a59534a2755c21c83dd151a82d4728873e11241da43da"),
         (72936, 107634475129173262, "cf0b34ea585ef0fe6a48c3cb05f176b16321b96bb4f05ff76e6cf982b3976412")),
    47: ((6740, 104081619213155438, "c6aa490bbe0eebb7e40394b77235d08b3c79a166f8bbbaaa877ff7c906dd473e"),
         (72935, 109207040556467390, "f5e7acc1895fe23c0ef55a38b2aa7928df80974d86657a40472a11b2469d3a32")),
    48: ((6739, 106236604889023939, "2d9c7ec34b220d88de61a264ca363537346a0a40f5a9eee28748df3b14377eec"),
         (72934, 111362026232335891, "359e23be65f4d738870fe87ad423fd55cf436297419f730e1c26b09472b24ae4")),
    49: ((6738, 107226750067743838, "cdd0e677e5a442e33a530dfe2930fa0a15a9bd5d3def77057629ddfd73f2cc0b"),
         (72933, 112352171411055790, "1f666e7b8c06e5913d3abc58f67fe88565c2cd17af1f1b8f22c53b33de0a220d")),
    50: ((6737, 108799315495038110, "ee25e1699de82bbe3da798842eeb3a4f829b80e4094e5049cd3d1be72fe38105"),
         (72932, 113924736838350062, "b3a92cce8b9d384bf7b554bff6dc92c7ff02791d39b10753716a4404d6eaaf21")),
    51: ((6736, 110954301170906755, "c8aab91dce9a5cf997f0a279714e433b30e75862c85b3b5147d4ba1b62b855c3"),
         (72931, 116079722514218707, "b8d65141d566ab0a0498bf1ac9ed1f36386c195dafc28b637dfc1865948c7b42")),
    52: ((6735, 111944446349626793, "ad5242e062028d7a9473050811c6910aba9274f9eb360971c5ca21be5ca8e3ac"),
         (72930, 117069867692938745, "c46418ab1606793331bc5ff62149f01d09cb2b99ec178d7bc904a61360ebf17d")),
    53: ((6734, 113517011776921204, "bab76df6a6f5d085b1a6ff729e386fc9251c793da2cadb6fa57bbd7a73203f45"),
         (72929, 118642433120233156, "8c04b6c5d89faec15d364a8661a9122812138bdddb18fe2cea20f193f71db822")),
    54: ((6733, 115671997452789988, "98594f1c5e66d2fca4fde0914f59493ef7cca335ed714549b6957c1eda145c2a"),
         (72928, 120797418796101940, "002e1a398eed2fa0bdd1a3ef68188e02eed625f432dc6a60fab0495b361ac87f")),
    55: ((6732, 116662142631510161, "a993c87a65404988ce5233f6013c4105ca053a160563e50567f64e520fc0313d"),
         (72927, 121787563974822113, "9a37b33463ce41384986def53c84ee8e5400941039a5f51e5dc52a6e30bba0e9")),
    56: ((6731, 118234708058804707, "671acb5e72eb15d255b3b135553fff79b99652b6c766907c6e7087fdae5a1a7f"),
         (72926, 123360129402116659, "6205206680db5295b974a827354df8311962623c3821fdd6504b3c3e0bfa0999")),
    57: ((6730, 120389693734673626, "22867360086f302b915163fd5551645e888f294573a8beb6dc97943c0407415a"),
         (72925, 125515115077985578, "25dc708ca4363226adbe7f11e0f9f606628a23cfd512d6e341a0bbc400240c25")),
    58: ((6729, 121379838913393929, "1db7d190573db9325cabbbc7e34c0283e35b5cac0b608815650d1ddf171eac81"),
         (72924, 126505260256705881, "a3da8ece317788fe470be333bbf016074f101118534394d19d314c34ebba76b7")),
    59: ((6728, 122952404340688605, "6535432d98334e9c565d7f46393bfb90e912be30089563ba50fffd355d18a4ec"),
         (72923, 128077825684000557, "4490cd5d96626c9eca6c0cd44449baf10cc57694a8e5a1306e7602b5b94acc60")),
    60: ((6727, 125107390016557654, "9b57301f54f50382ab99b341782f0fe7e8f4b297e3661a0fa2ac7e319ee83823"),
         (72922, 130232811359869606, "da20ad8562feba37c7d3fbcd53fe054a62896bf54ce261eac3ff4724bd813a37")),
    61: ((6726, 126097535195278083, "db53a4587bf9bcee6b0c4e20801f13d6e59b9279f1b71b98b4e2e64905fbddb8"),
         (72921, 131222956538590035, "726b5d757b989296914b3cf9ebdc2002feef757c99296e0c1027c7090991f354")),
    62: ((6725, 127670100622572885, "b41c67d585d2c5949a7aead3f481bb940fca9bfa97823e1d816b3509200019a0"),
         (72920, 132795521965884837, "097988f2e6782a7344131e1bbbc3b7f29922da88cbd2b77c7876746630a739c0")),
    63: ((6724, 129825086298442060, "168993bda5ddab3197caeae5865143fa7a8a1c8532902d13b603f541b5fb6144"),
         (72919, 134950507641754012, "4bc5e0da41cf1446dea4c5097dda32396f67e9a87e38e327a23b86a26ca723dc")),
    64: ((6723, 130815231477162610, "9c764fbb55b41931995e47b0f8e9b80973b0619b22100dbf023d2dd0f23b916c"),
         (72918, 135940652820474562, "2c3a83f00966a46c00b9e36b8ed53dc249933c0e9b551e71500102d038c8c2f2")),
    65: ((6722, 132387796904457533, "76ee119ac3060a379d8983ae2978297c60ec91e89b5c869eda9c2c770b9d6dd9"),
         (72917, 137513218247769485, "ef435bdb04d3f0a6e4680cdc6e8c1c184bae15ae8c4615073e3c481f013c426e")),
    66: ((6721, 134542782580326829, "e6b2c11f2e1fbbb8c3104d47772c74b665b84ef18833b378bee1d46c2c881b90"),
         (72916, 139668203923638781, "f31d0836a6222e32d5e88569ad8ad8321010c4ea254f753447aaaca17bfb8abd")),
    67: ((6720, 135532927759047496, "12a2788cf1c6f7b7ebcb761103c7135b0810c4b92ba12538f0149d22a56a12d0"),
         (72915, 140658349102359448, "2f287eb97ce942cc38906f26b46fc561bf5054176d00c1482fcbedc307539193")),
    68: ((6719, 137105493186342536, "517745bdf45fe2b3275929de0321a4cd0aa79380d4524181d335a8e21067ba9e"),
         (72914, 142230914529654488, "2ae25c7aa562467964e3c1d6fc396f871cc70c9824fbf24bd4482e67f9d55cb5")),
    69: ((6718, 139260478862211949, "711cbf82417c385119ce5d5e9bf65ac08b9ba9ad62e5e460b1a3b6ae3daf0ecb"),
         (72913, 144385900205523901, "cdfbe2d2550cbc1fbdda154b98a85b0068489ce567296bd3eee498b8da349e47")),
    70: ((6717, 140250624040932728, "e8d55d805d79d157522436e5c66898bc251234d7b58a842bf874d677fb29c4b0"),
         (72912, 145376045384244680, "dbef0d1801418829edb3588ece88cfe24d51c4945b209b30043df2268c9729af")),
    71: ((6716, 141823189468227880, "cf3d9d46528ec6836dae398f8b352b7e6e60d437627b166544d2ae41155b2625"),
         (72911, 146948610811539832, "e1632d703afea11006c703ac8f7e463ea751afff24f2ebcd2e5263fe0528e279")),
    72: ((6715, 143978175144097405, "429f9ef8723ef91a0389e5382ddf45519a53bb9a58152c15a4d171cc8affc86b"),
         (72910, 149103596487409357, "312542aa854b69f26391eb19c255baf8bf175bbd464f26fdfef684d4df7ed22f")),
    73: ((6714, 144968320322818292, "bf1be8637d40f743282325ae15a1f2c4e0a549252c049fd76de7c0ae367a826f"),
         (72909, 150093741666130244, "0cb2528e7c44d83ce9534ce26af101d019095650196ad8fc75c58e58264c18ea")),
    74: ((6713, 146540885750113552, "586343ec2e6fa608cd793dc8fb6a3c34365b5245ec967f4cd0c8c59e2b7e2244"),
         (72908, 151666307093425504, "77ab7c7bba58bce5a0afcd9e4a33a7b6980bfe626fd3f2df66e6c2830d2a9177")),
    75: ((6712, 148695871425983185, "dbca2779e9663a6712870df5fba991aae9b115f4475458498df0ad025048ba84"),
         (72907, 153821292769295137, "01209d49a713f86f2bff6727cb57e692135af7b909a29655ff9b3291a5f39825")),
    76: ((6711, 149686016604704175, "37a680ff993502a7e1bce0e8feaa55198875b96d4337b5524f9384d5ba5c8196"),
         (72906, 154811437948016127, "275e5c128a7bf0148418c7b252c68de52d429324704ae783f69fdc337f07259c")),
    77: ((6710, 151258582031999538, "264b96ce16ac5e383985548500d5bfad4adbf3d8b120472d672a9ab8e25e804f"),
         (72905, 156384003375311490, "be03616f57dffa7740178a3d0f2c098b23acd15395b3035702e710e7c93808eb")),
    78: ((6709, 153413567707869274, "7bdc65ec4fe75aac2b37e7d894826ac131d28459452f583099d94ef425357864"),
         (72904, 158538989051181226, "ea10baf9ce74657a64bd8068ad4e7ab0eaf0ef7feb64d6115e40579a94c39cf2")),
    79: ((6708, 154403712886590363, "0c7365b15120c75756c1aed4291f78dc8a2f8ace99f63c2e944dd462824c8df6"),
         (72903, 159529134229902315, "ea0afb38bc88d2d2e420b14d8731bb29af1592156913837b5e5f65ccf0dae28e")),
    80: ((6707, 155976278313885825, "6ead8aea242d2339feed2c2f52e2175a1f897583d117946dc1ca0960122321fb"),
         (72902, 161101699657197777, "e50361f5778a010c38c9f7117abae615125fd1eeb7c435011de21c926b473153")),
    81: ((6706, 158131263989755660, "101fd97d7bf34935215f1e8ac9cb3902085c75c1dbefd96769132cce15ff94bc"),
         (72901, 163256685333067612, "0a65fdd66cfd2604e4fcc1accc7ce65b1916fbadf10fcf6070b3531e0ddd343d")),
    82: ((6705, 159121409168476843, "36bea8858de6087d190bc9fc7fc36f2a6b1d92c7031b4f4e42a57ab51b59b732"),
         (72900, 164246830511788795, "91b8cbe5cef08256e683aad409439a5fad44fd8ee0421a1732c1122412aa015f")),
    83: ((6704, 160693974595772399, "4c88416aafdcb8be1809cfad954abd6e7be5916f1c0de25489f0feb99e3baee7"),
         (72899, 165819395939084351, "bc4b06ce79b9cffa453ef86ab7347ef67de01a9faafa618eae35d8cb2da1168d")),
    84: ((6703, 162848960271642328, "72149d63e9c0311949bcf50e606c23421cabfaacd7c1d838dde3d80e98386c5d"),
         (72898, 167974381614954280, "0157426e36b0bf2b7a6856d21d7705ae08f4cc9783fd2c3ca54dad48946a40b5")),
    85: ((6702, 163839105450363601, "795427954b4cede3723e802efc13cfb940ac00d258f4701de07b8d7bdc541da7"),
         (72897, 168964526793675553, "4f4f48c5414f368e75e9fe2090962c2ebcda03d5e21e3d945de845c43afd77d9")),
    86: ((6701, 165411670877659247, "8d64afcee68edd1f762fd088e84f93f6d1adf01295b6cd273cfdd4e8ad7d2a8b"),
         (72896, 170537092220971199, "04d7375561fcfb178cff1d392361f8c621f5c279180b05ba91f2441bd741f4f8")),
    87: ((6700, 167566656553529266, "df749170e893901e9dfb1a1caf3df29b8cd423df736332a606f54913332b9529"),
         (72895, 172692077896841218, "50c8109442749891210b10f859fac95b90241e17ca524b98595d48302c22a6db")),
    88: ((6699, 168556801732250624, "d63e36698561619d1175dbcf203e2bf14f372a3033fd0a17c7646567e1ff5a91"),
         (72894, 173682223075562576, "4a40673379592d89813625028004b54d98960cb0157ef9b193838c77f61509d8")),
    89: ((6698, 170129367159546355, "bf5d063f1d97f3d3a3f17ad2b68e2f0f83cdba30806369312194b31bc414b73f"),
         (72893, 175254788502858307, "2067a4b443b90830afec9a2f15ee38094344163ad5cc5fa37faaa4026d51fd18")),
    90: ((6697, 172284352835416459, "d11a3dcff1f594dce67669c5aefbcd7dc90648dd1c31d4596df049abcbc8b0ec"),
         (72892, 177409774178728411, "c7568106b65046d9fc52bd4a4d76c88a3969592a5cc4690fa9a3f9cfa2e7ad92")),
    91: ((6696, 173274498014137898, "238cfc0c5fbe11c86fdec2eaa8eb4f1dc75718c67d49d14d2af104c5bc80b1df"),
         (72891, 178399919357449850, "8fdeb4d564eac70991fda3326753feb13e347a64d6a2e0f2a940db73fe3de2d2")),
    92: ((6695, 174847063441433710, "609004e70504e3d6d5441e189886c4c2820a148689a022bcef72c9dc21f61997"),
         (72890, 179972484784745662, "5ec38bd2de3fb2d3f4eaf64a88911bb213eaa057576605e14481238dab42268e")),
    93: ((6694, 177002049117303895, "9c908af54e676eda70f7bd23df72aca6bae3fd74f9517ccab606155fde9929e7"),
         (72889, 182127470460615847, "c7675d3331e3f6b23ffab0750111780bff637462d3f5677e0508021fa9e8443f")),
    94: ((6693, 177992194296025410, "4c8d5abbbfc52f8e0d8ae8c519d086eb0692d818b39207bfa5ce446c07c0a565"),
         (72888, 183117615639337362, "713d30673aa4198a14263fab0887f46454c29302bbb742effb09fb7a60c8410d")),
    95: ((6692, 179564759723321298, "cd02aa8dbe126aaa51b0f1ccf60eef0c1898915192cedc7a4ad60c620f651c36"),
         (72887, 184690181066633250, "0baf7c3d38560ac9fc6b6ece0283467697989a70960da5108e353f3f961c3243")),
    96: ((6691, 181719745399191559, "0ce67576b6380fd35cc15adc793460ecd7b19aafa527e92b3cca04c51c197ead"),
         (72886, 186845166742503511, "c217b39afee77d13419d899b7d550be8ff44d786d60b9f2ab933aead4a67c4d0")),
    97: ((6690, 182709890577913146, "fd5f45953050152969bca4ef1e02a281fe6666600bae88ee65f121ca08589033"),
         (72885, 187835311921225098, "f4d1435abd0229225917dbbdbed0ae4a628b8837658db32f2bc15debf5ba09d5")),
    98: ((6689, 184282456005209106, "79e0801bba5f1d64e09ae09b91b3e812655ad1beecaba3a256cb73831770029a"),
         (72884, 189407877348521058, "5ece4fbabe723c01f9842bbe209455f2d174e752bfa7c190402d661ba815fbb1")),
    99: ((6688, 186437441681079439, "62fa685d6762047e246fa56e0e8034db00c54d39169032a077ba270bad4f7d12"),
         (72883, 191562863024391391, "65cf025b8afeead426f922f2bd857971f6b0f2536541a7aa6476c01af74f9f53")),
    100: ((6687, 187427586859801093, "f9f86875ce08cf214d1279af2f9785739c8f5f30d6aeebb6d5c961653e887c50"),
         (72882, 192553008203113045, "2feed6dd33bd1a8721bb13f18d03548538b56c5745e30c82d0527623b6b9035c")),
    101: ((6686, 189000152287097120, "0aa0e1d5a95e01327eff1b8e63817fd5b2ed3707ca304b4c46483158efd78015"),
         (72881, 194125573630409072, "9b9355069c5be01474af5f59e7c0de15c778571dd5c722a070f315a242b90499")),
    102: ((6685, 191155137962967520, "0a011be3caae025182717b0053c4f5ff47cdc50ab183aec50be08b688544f914"),
         (72880, 196280559306279472, "2064243848ee76a7041b6c13e04d9ae81229ef5548d643f66c0a75dba20f43f9")),
    103: ((6684, 192145283141689237, "a39a237c33802905a112197ae36866cbdb9aa7bdd3ab9807f2cf17ea8b91c2a4"),
         (72879, 197270704485001189, "2dab905bfcf5ddc81ac35919045926537469df2018986977c26367efb9fa927d")),
    104: ((6683, 193717848568985327, "b94e877e98af6bd4633a573c2800524011b43156faf5010aeb556f3f76397614"),
         (72878, 198843269912297279, "077667e786fe1d0d16838a58c69d9309ca75c3f6cae90ee6c3e73549af2e017d")),
}
LATER = [p for p in range(196) if p % 4]
UNIT = Columns(True, W, 1, 1)


def next_job(end):
    """Read the phase from the cut. The probe number alone does not select it."""
    if end == len(LATER):
        return "All later sample probes complete."
    p = LATER[end]
    a, b, _, _, scan = address(p)
    phase = ("comparison", "first rewind", "subtraction", "second rewind")[scan]
    return f"Next job {end}, probe {p}, sample {p//4}, {phase}, {b-a} positions."


def price(n):
    """Total length of the first n later jobs by pairs of samples."""
    assert 0 <= n <= 147
    k, t = divmod(n, 3)
    u, v = divmod(k, 2)
    a, d = 407724930142686, W//4-1
    base = a+427*u-9*u*u
    pairs = u*(6*a+12*d+633)+(2553-36*u)*(u*(u-1)//2)
    return pairs+v*(3*base+6*d)+t*(base+v*(211-9*u))+d*(t*(t+1)//2)


def advances(full):
    """Predict the three global schedules from the independent address cuts."""
    for terms, (gaps, old, _) in zip((2, 49), BASES[6], strict=True):
        delta = 0
        for k in (7, 8, 9):
            a, b, *_ = address(LATER[k-1])
            delta += b-a
            assert delta == price(k)-price(6)
            yield f"PairedProbeAdvance {terms} {k} {b} {delta} {old+delta} {gaps-(k-6)}."
        if not full:
            break


def direct(clock):
    """Invert the floor-rounded cuts using the clock alone."""
    origin = W*W//3 + W//5 + 1
    p, delta = divmod(clock-origin, W*W)
    if not 0 <= p < 196:
        return None
    a, b, *_ = address(p)
    if clock >= b:
        return None
    count = 56 if p % 4 else 32
    j = ((delta+1)*count-1)//(b-a)
    offset = delta-(b-a)*j//count
    page, low = divmod(offset, 8192)
    vector, bit = divmod(low, 256)
    return p, j, page, vector, bit


def dispatch(p):
    """Check every complete tape, including the two buried ones, at each cut."""
    a, b, start, i, scan = address(p)
    entry = seed(1, 1, W)
    at, label, tapes = start, START, entry
    expected = (("cmp", 0, 0, 0), ("restore", 0, 0), ("sub", 0, 0, 0), ("restore",))[scan]
    assert direct(a-1) is None and direct(b) is None
    for j, (pos, fields) in enumerate(cuts(p, 56 if p % 4 else 32)):
        assert at < pos and UNIT.word(pos-start) == 793
        if j:
            n = pos-at
            for k in (0, 255, 256, 8191, 8192, n//2, n-8192, n-256, n-1):
                assert 0 <= k < n and direct(at+k) == (p, j-1, k//8192, k%8192//256, k%256)
        label, tapes, spare = seek(True, label, tapes, pos-at)
        assert (label, spare) == (expected, 0)
        assert (label, tapes, spare) == seek(True, START, entry, pos-start)
        assert len(tapes) == 6 and len(fields) == 12
        for k, tape in enumerate(tapes):
            height, zeros = fields[2*k:2*k+2]
            suffix = ((1, 1, 0),) if k in (0, 3) else ()
            assert height == zeros+len(suffix) and zeros > 0
            assert tape == ((0, zeros, 0),)+suffix
        at = pos
    assert at == b
    return p, a, b, start, UNIT, i, scan


def batch(lines, end, *, first=4):
    """Require 56 fresh records per whole gap, in schedule order."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert first in BASES and first < end <= len(LATER)
    plan = [dispatch(p) for p in LATER[first:end]]
    compare(plan, False, 56)
    spans, lanes = validate(plan, lines, 56)
    removed = [(a, b) for _, a, b, *_ in plan]
    assert len(spans) == 56*len(removed)
    assert sum(b-a for a, b in spans) == sum(b-a for a, b in removed)
    for j, (a, b) in enumerate(removed, first):
        assert b-a == price(j+1)-price(j)
    pages, vectors, bits = lanes
    assert 8192*pages+256*vectors+bits == price(end)-price(first)
    return removed, lanes


def retain(rows, removed):
    """Consume the next interiors in order, without touching any other byte."""
    keep = []
    pending = iter(removed)
    target = next(pending, None)
    for line in rows:
        a, b, tag, body = line.split(b" ", 3)
        if tag == b"sample-interior" and target is not None:
            lo, hi = target
            assert (int(a), int(b)) == target
            assert interior(body.decode("ascii")) == ((793, hi-lo),)
            target = next(pending, None)
        else:
            keep.append(line)
    assert target is None
    return keep


def check_destination(end, full, gaps, distinct, digest):
    """A fresh stop has no receipt yet. A replay must reproduce its receipt."""
    if end in BASES and (gaps, distinct, digest) != BASES[end][full]:
        terms = 49 if full else 2
        raise ValueError(f"restart {end} disagrees with published stop at {terms} terms")


def resume(path, lines, end, save=None, *, first=4):
    removed, lanes = batch(lines, end, first=first)
    base = BASES[first]
    rows = path.read_bytes().splitlines(keepends=True)
    assert len(rows) == base[-1][0]
    for n, _, digest in base:
        assert sha256(b"".join(rows[:n])).hexdigest() == digest
    kept = retain(rows, removed)
    amount = sum(b-a for a, b in removed)
    assert len(rows)-len(kept) == end-first
    assert kept[:base[0][0]-len(removed)] == retain(rows[:base[0][0]], removed)
    consumed = {address(p)[:2] for p in LATER[:end]}
    samples = check((line.decode("ascii") for line in kept), consumed)
    assert samples[0] == 980-end
    for p, (a, b) in zip(LATER[first:end], removed, strict=True):
        print("Probe", p, "start", a, "end", b, "positions", b-a)
    print("Added", amount, "page, vector, bit pairs", lanes, "sample gaps, positions", samples)
    for full, (n, old, _) in enumerate(base):
        left = n-len(removed)
        result = b"".join(kept[:left])
        digest = sha256(result).hexdigest()
        check_destination(end, full, left, old+amount, digest)
        print("Distinct", old+amount, "gaps", left, "bytes", len(result), "SHA-256", digest)
    if save is not None:
        with save.open("xb") as output:
            output.writelines(kept)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("stream", type=Path, help="ordered complement through first halt")
    parser.add_argument("logs", type=Path, nargs="+", help="later logs from first to end, exclusive")
    parser.add_argument("--first", type=int, choices=sorted(BASES), default=4,
                        help="first fresh job after the supplied checkpoint")
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    resume(args.stream, (line for log in args.logs for line in log.read_text().splitlines()),
           args.end, args.save, first=args.first)
    print(next_job(args.end), file=sys.stderr)
