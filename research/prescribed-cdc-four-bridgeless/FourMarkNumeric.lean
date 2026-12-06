import Mathlib.Data.Fin.Basic
import Std.Data.HashMap

namespace FourMarkNumeric

abbrev Row := UInt64 × UInt64
def top : UInt64 := ~~~0
def digit (v : UInt64) (i : Nat) : UInt64 := (v >>> UInt64.ofNat (3*i)) &&& 7
def bit (i : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat i

def perms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[0, 2, 1, 3], #[0, 2, 3, 1], #[0, 3, 1, 2], #[0, 3, 2, 1], #[1, 0, 2, 3], #[1, 0, 3, 2], #[1, 2, 0, 3], #[1, 2, 3, 0], #[1, 3, 0, 2], #[1, 3, 2, 0], #[2, 0, 1, 3], #[2, 0, 3, 1], #[2, 1, 0, 3], #[2, 1, 3, 0], #[2, 3, 0, 1], #[2, 3, 1, 0], #[3, 0, 1, 2], #[3, 0, 2, 1], #[3, 1, 0, 2], #[3, 1, 2, 0], #[3, 2, 0, 1], #[3, 2, 1, 0]]

def table0 : Array Row := #[
  (0x1,0x249249000000),
  (0xc,0x249249208208),
  (0xd,0x249249410410),
  (0xf,0x30c30c820820),
  (0x22c0,0x291291248248),
  (0x22cc,0x291291288288),
  (0x22ec,0x291291488488),
  (0x33cc,0x321321320320),
  (0x33ed,0x2d92d9490490),
  (0x59ff,0x2da2da690690),
  (0x6ac0,0x292292248248),
  (0x6ace,0x29a29a288288),
  (0x6ae0,0x292292448448),
  (0x6aee,0x292292688688),
  (0x7bde,0x322322320320),
  (0x7bff,0x2da2da690690),
  (0xa6cc,0x2912914c84c8),
  (0xa6ec,0x2912914c84c8),
  (0xb7cd,0x2d92d94d84d8),
  (0xb7ed,0x321321520520),
  (0xb7ff,0x2db2db690690),
  (0xffdf,0x2db2db6d86d8),
  (0xffef,0x31b31b918918),
  (0xffff,0x324324920920),
  (0x6000a06a000000,0x292489451448),
  (0x6000a06a00a600,0x29348945a448),
  (0x6000a06ac0a600,0x29348949a448),
  (0x6a00a66a00a600,0x2a4909464908),
  (0x6a00a66ac0a60c,0x29b6c949a688),
  (0x7000b07b00b700,0x29348945a650),
  (0x7000b07bd0b700,0x2d348949a650),
  (0x7b00b77b00b700,0x2a4909464910)]
def table1 : Array Row := #[
  (0x7b00b77bd0b70d,0x2db6c94a2890),
  (0xf000f0fff0ff00,0x31450c8a2860),
  (0xff00ffff00ff00,0x32490c864920),
  (0xff00fffff0ff0f,0x31c70c8a28a0),
  (0x26220a26acea6cc,0x29b4914da688),
  (0x26a20a66ac2a62c,0x29b6d149a688),
  (0x27b20b77bdcb7cd,0x2d34d14da690),
  (0x27b20b77bdcb7ed,0x2d36d14da890),
  (0x3f030f0fff0ffd0,0x2d44d26e2650),
  (0x3ff30fffff3ff3f,0x2dc7126a2890),
  (0x3ff30fffffdffdf,0x2d45126e2890),
  (0x3ff30fffffdffff,0x2d47126e2890),
  (0xc20c02022000000,0x292491251448),
  (0xc20c020220022c0,0x293691252448),
  (0xc20c02048c084e0,0x2924914da448),
  (0xc22c022220c22c0,0x2a4911264908),
  (0xc22c02248ce84ec,0x2924d14da488),
  (0xc22c0226ace84ec,0x29b4d14da488),
  (0xc30c03033000000,0x292491251450),
  (0xc30c030330033c0,0x293691252650),
  (0xc30c03059d00000,0x2d2491499450),
  (0xc30c03059d095e0,0x2d24914da450),
  (0xc30c0307bd095e0,0x2d34914da450),
  (0xc33c033330c33c0,0x2a4911264910),
  (0xc33c03359de0000,0x2d24d14d9490),
  (0xc33c03359de95ed,0x2d24d14da490),
  (0xc33c0337bde95ed,0x2db4d14e2490),
  (0xc50c09059000000,0x252491459650),
  (0xc50c090590095c0,0x25269145a650),
  (0xc50c0907bd033e0,0x2d34914da650),
  (0xc59c095590c95c0,0x264911464910),
  (0xc59c0957bde33ed,0x2db4914da690)]
def table2 : Array Row := #[
  (0xc70c0b07b000000,0x292491459658),
  (0xc70c0b07b00b7c0,0x29369145a858),
  (0xc70c0b07bd0b7e0,0x3134914da658),
  (0xc73c0b37bdeb7ed,0x2db4d14e2690),
  (0xc79c0b57bdeb7ed,0x2db4d14e2690),
  (0xc7bc0b77b0cb7c0,0x2a4911464918),
  (0xc7bc0b77bdcb7cd,0x2db6d14a2890),
  (0xc7bc0b77bdeb7ed,0x31b6d14e2898),
  (0xdb0d070b7000000,0x2d34d2251450),
  (0xdb0d070b7007bd0,0x2d46d2252650),
  (0xdb0d070ddf00000,0x2d24d2699450),
  (0xdb0d070ddf0ddf0,0x2d24d26e2450),
  (0xdb0d070fff0ddf0,0x2d34d26e2450),
  (0xdb7d07bb70d7bd0,0x2e4912264910),
  (0xdb7d07bddffddff,0x2d25126e2490),
  (0xdb7d07bffffddff,0x2db5126e2490),
  (0xdf0d0f0ff000000,0x2d4513661858),
  (0xdf0d0f0ff00ffd0,0x2d4713662858),
  (0xdf0d0f0fff0fff0,0x3145138e2858),
  (0xdf7d0fbffffffff,0x2dc5126e2690),
  (0xdffd0ffff0dffd0,0x2e4913664918),
  (0xdffd0fffffdffdf,0x2dc7126a2890),
  (0xdffd0ffffffffff,0x31c7138e2898),
  (0xe02e0026acea6cc,0x29a6d14da688),
  (0xe03e0037bdeb7ed,0x2db6d14da890),
  (0xe06e00aeeeeeeee,0x29c7126da688),
  (0xe0be0077bdeb7ed,0x31b6d14e2898),
  (0xe30e03033000000,0x292491459650),
  (0xe30e030330033e0,0x29369145a650),
  (0xe30e03059d095e0,0x2d34914da650),
  (0xe33e033330e33e0,0x2a4911464910),
  (0xe33e03359de0000,0x2d24d14d9690)]
def table3 : Array Row := #[
  (0xe33e03359de95ed,0x2d34d14da690),
  (0xe33e0337bde95ed,0x2db4d14e2690),
  (0xe50e09059000000,0x292491459650),
  (0xe50e090590095e0,0x29369145a650),
  (0xe59e095590e95e0,0x2a4911464910),
  (0xe59e0957bde33ed,0x2db4d14e2690),
  (0xe70e0b07b000000,0x292491459658),
  (0xe70e0b07b00b7e0,0x29369145a858),
  (0xe70e0b07bd00000,0x2d2491499658),
  (0xe70e0b07bd0b7e0,0x3134914da658),
  (0xe7be0b77b0eb7e0,0x2a4911464918),
  (0xe7be0b77bdeb7ed,0x31b6d14e2898),
  (0xf07f00bffffffff,0x2dc7126da890),
  (0xf0ff00fffffffdf,0x2dc7126e2890),
  (0xf0ff00fffffffff,0x31c7148e28a0),
  (0xfb0f070b7000000,0x2934d2659650),
  (0xfb0f070b7007bf0,0x2936d2662650),
  (0xfb0f070ddf0ddf0,0x2d44d26da650),
  (0xfb7f07bb70f7bf0,0x2a4912664910),
  (0xfb7f07bddffddff,0x2d44d26da890),
  (0xfb7f07bffffddff,0x2dc4d26e2890),
  (0xff0f0f0ff000000,0x314514861860),
  (0xff0f0f0ff00fff0,0x314714862860),
  (0xff0f0f0fff00000,0x3145148a1860),
  (0xff0f0f0fff0fff0,0x3145148e2860),
  (0xffff0ffff0ffff0,0x324914864920),
  (0xffff0ffffffffff,0x31c7148e28a0),
  (0x127b21b77bccb7ed,0x2db6d94da890),
  (0x127b21b77bceb7ed,0x2db6d94da690),
  (0x1e10e1107bc0b7c0,0x2926994da650),
  (0x1e13e1137bce0000,0x29a4d94d9690),
  (0x1e13e1137bceb7cd,0x29a6d94da690)]
def table4 : Array Row := #[
  (0x1e13e1137bde11ed,0x2db4d951a690),
  (0x1e19e1157bce0000,0x2da4d94d1690),
  (0x1e19e1157bceb7cd,0x2db6d94d2690),
  (0x1e19e1157bde11ed,0x2db4d9522690),
  (0x1e1be1177bde11ed,0x2dc4d9523690),
  (0x1e33e1337bceb7cd,0x29b6d94da890),
  (0x1e33e1337bceb7ed,0x29a6d94e2690),
  (0x1e3be1377bccb7ed,0x29b6d94e2890),
  (0x1e4be1877bceb7ed,0x2db6e14e2898),
  (0x1e53e1937bceb7cd,0x29a6d94e2690),
  (0x1e59e1957bceb7cd,0x2db6d94da690),
  (0x1e5be1977bde95cd,0x2db8d9523690),
  (0x1e70e1b07bc00000,0x2d2499499658),
  (0x1e70e1b07bc0b7e0,0x2d36a14da658),
  (0x1e70e1b07bd0b7e0,0x3134994da658),
  (0x1e7be1b77b1eb7ed,0x2db6d951a690),
  (0x1e7be1b77bceb7ed,0x2db6e14e2898),
  (0x1e7be1b77bdeb7ed,0x31b6e1522898),
  (0x1ffff1ffff1fffff,0x2dc72351a690),
  (0x32ff23fffffffff3,0x2db6e271a690),
  (0x33ff33ffffcfffff,0x2dc722722890),
  (0x33ff33ffffdfffff,0x2dc722522890),
  (0x3f00f3009500ff00,0x2cb6da6da650),
  (0x3f05f309950fff0f,0x2cb71a71a890),
  (0x3f37f33bffcfffff,0x29c7226e2890),
  (0x3f3ff33fffcdffff,0x29b7226e2890),
  (0x3f3ff33fffcfffff,0x29c7236e2890),
  (0x3f3ff33fffefffff,0x29c7238e2890),
  (0x3f90f350ffc00000,0x2d34da699650),
  (0x3f90f350ffc0ffd0,0x2d36e26da650),
  (0x3f90f350fff059f0,0x2d44da723650),
  (0x3f97f35bffcf0000,0x29a4e26d9690)]
def table5 : Array Row := #[
  (0x3f97f35bffcfffdf,0x29a6e26da690),
  (0x3f97f35bffff0000,0x2db4e26d9690),
  (0x3f97f35bffff59ff,0x2dc4e2722690),
  (0x3f9ff35fffcf59ff,0x2dc4e2722690),
  (0x3f9ff35fffff59ff,0x2dc4e2723690),
  (0x3fb0f370ffc0ffd0,0x2936e26da650),
  (0x3fb0f370ffe0fff0,0x2936da6e2650),
  (0x3fb7f37bffcf0000,0x29b4e26d9690),
  (0x3fb7f37bffcfffdf,0x29c6e26da890),
  (0x3fb7f37bffef0000,0x29a4e26d9690),
  (0x3fb7f37bffef7bdf,0x29c6e271a890),
  (0x3fb7f37bffefffff,0x29b6e26e2890),
  (0x3fb7f37bffffb7ff,0x2dc6e26da890),
  (0x3fb7f37bffffddff,0x2dc4e271a690),
  (0x3fbdf37dffcf0000,0x2db4e24d1690),
  (0x3fbdf37dffcfffdf,0x2dc6e24d2890),
  (0x3fbdf37dffffddff,0x2db4e2722690),
  (0x3fbff37fffed0000,0x29b4da6d9890),
  (0x3fbff37fffed7bdf,0x29b6e271a890),
  (0x3fbff37fffedffff,0x29c6da6e2890),
  (0x3fbff37fffef7bdf,0x29c8e271b890),
  (0x3fbff37fffef7bff,0x29c8e2723890),
  (0x3fbff37fffffddff,0x2dc4da71a890),
  (0x3ff0f3f0ff3059f0,0x2d48da6e3650),
  (0x3ff0f3f0ff30fff0,0x2d48da6e4650),
  (0x3ff0f3f0ffc00000,0x2d34db699658),
  (0x3ff0f3f0ffc0fff0,0x2d36e36da658),
  (0x3ff0f3f0ffd00000,0x3134da499658),
  (0x3ff0f3f0ffd0fff0,0x3146e24da658),
  (0x3ff0f3f0fff00000,0x31451b8a1858),
  (0x3ff0f3f0fff0b7f0,0x2d46e38da650),
  (0x3ff0f3f0fff0fff0,0x314923924858)]
def table6 : Array Row := #[
  (0x3ff5f3f9ff3ffff3,0x2e451a6e28d0),
  (0x3ff5f3f9fffffff3,0x2e451a7228d0),
  (0x3ff7f3fbffcfffdf,0x29b7226e2690),
  (0x3ff7f3fbffcfffff,0x29c6e26da890),
  (0x3ffbf3f7fffffffd,0x2dc523922690),
  (0x3ffbf3f7ffffffff,0x2db7238e2690),
  (0x3ffff3ffff0ffff3,0x2dc71a6e2890),
  (0x3ffff3ffff3ffff3,0x2e491a6e4910),
  (0x3ffff3ffff3fffff,0x2dc722722890),
  (0x3ffff3ffffcdffff,0x2dc7226e2890),
  (0x3ffff3ffffcfffff,0x2dc7236e2898),
  (0x3ffff3ffffddffff,0x2dc71a4e2890),
  (0x3ffff3ffffdffffd,0x2dc72371a690),
  (0x3ffff3ffffdfffff,0x31c722522898),
  (0x3ffff3ffffffffff,0x324923924918),
  (0x4c20c82022c022c0,0x293691293448),
  (0x4c22c82222cc22cc,0x2a491129b6c8),
  (0x4c22c82248ce84ec,0x2926d14da488),
  (0x4c22c8226a0ea62c,0x29a6d14da488),
  (0x4c22c8226acea6ec,0x29a4d14da4c8),
  (0x4c33c83333cc33cc,0x3249212db6d8),
  (0x4c33c83359de95ed,0x2d26d951a490),
  (0x4c33c8337bdeb7ed,0x3225215224d8),
  (0x4c40c880480084c0,0x25269149a448),
  (0x4c48c884480c84cc,0x25b6d149a688),
  (0x4c50c890591095c0,0x25269949a650),
  (0x4c59c895591c95cd,0x25b6d94a2890),
  (0x4c59c8957bde33ed,0x2db49951a690),
  (0x4c5bc8977bdcb7cd,0x2da6d94e2690),
  (0x4c5bc8977bdeb7cd,0x2d26d951a690),
  (0x4c70c8b07b10b7e0,0x2926a14da658),
  (0x4c73c8b37b1eb7ed,0x29a6d94e2690)]
def table7 : Array Row := #[
  (0x4c7bc8b77b12b7ed,0x29a6d94e2690),
  (0x4c7bc8b77b1cb7cd,0x29b6d94a2890),
  (0x4c7bc8b77b1eb7ed,0x29b6e14e2898),
  (0x4c7bc8b77bdeb7ed,0x31b6e151a698),
  (0x4ca6c86accee0000,0x2924da6d1488),
  (0x4ca6c86acceeccee,0x29271a71a488),
  (0x4ca6c86aeeeeeeee,0x29b4da6da488),
  (0x4cc0c8c0cc000000,0x25249a691448),
  (0x4cc0c8c0cc00ccc0,0x25269a6da448),
  (0x4cccc8cccc0ccccc,0x25b6da6da688),
  (0x4d77d8bbffffffff,0x2dc6e26da890),
  (0x4db0d870ddf00000,0x2d24da699450),
  (0x4db0d870ddf0ddf0,0x2d26e26da450),
  (0x4db0d870fff0fff0,0x2d34da6e2450),
  (0x4db7d87bddff0000,0x2d251a6d9490),
  (0x4db7d87bddffddff,0x2d272271a490),
  (0x4db7d87bffffffff,0x2db51a6e2490),
  (0x4dd0d8d0dd100000,0x25249a699650),
  (0x4dd0d8d0dd10ddd0,0x2526a26da650),
  (0x4dd0d8d0fff07bf0,0x2d449a6da650),
  (0x4dddd8dddd1ddddd,0x25b6e26e2890),
  (0x4dddd8ddffff7bff,0x2dc4a271a690),
  (0x4df5d8f9ffffffff,0x2dc6e26da890),
  (0x4df7d8fbffffffff,0x2dc51a6e2690),
  (0x4dffd8fffffdffdf,0x2dc71a6a2890),
  (0x4dffd8ffffffffff,0x2dc71a6e2890),
  (0x4e3be8377bdeb7ed,0x31b6e14e2898),
  (0x4e40e8806ac022e0,0x2934914db448),
  (0x4e40e8806ac0a6c0,0x2936914db448),
  (0x4e42e882480ea6cc,0x2926d14da688),
  (0x4e48e884480e84ec,0x29b6d149a688),
  (0x4e4ae8864802a6cc,0x29a6d14da488)]
def table8 : Array Row := #[
  (0x4e4ae8866ace22ec,0x29c4914db688),
  (0x4e4ae8866acea6cc,0x29b8d14db688),
  (0x4e4ae8866acea6ec,0x29c6914db688),
  (0x4e5be897591cb7cd,0x29a6994da690),
  (0x4e5be897591cb7ed,0x29b6994da890),
  (0x4e60e8a06ac022e0,0x2936914db448),
  (0x4e62e8a26acea6ec,0x2a37114da6c8),
  (0x4e6ae8a66acea6ec,0x2a49114db6c8),
  (0x4e7be8b77b1eb7ed,0x29b6e14e2898),
  (0x4e7be8b77bdeb7ed,0x31b6e1522898),
  (0x4fbff87fddffddff,0x2dc6e26e2890),
  (0x5c5bc9977bceb7cd,0x2da6d9522690),
  (0x5dbfd97fffffddff,0x2dc6e26da890),
  (0x5df0d9f0fff0fff0,0x2d47238e2650),
  (0x5dffd9ffffffffff,0x2dc723922890),
  (0x5e4be987591cb72d,0x2db699512890),
  (0x5e5be997590cb7ed,0x2db6d94da890),
  (0x5e5be997590eb7ed,0x2db6d94da690),
  (0x5e5be9977bdeb7cd,0x2db8d9523690),
  (0x5e5be9977bdeb7ed,0x2dc8d9523890),
  (0x5e7be9b77bdeb7ed,0x3249215238d8),
  (0x5fdff9dfdd1ffff3,0x2dc72271a690),
  (0x5ffff9ffffdffffd,0x2dc7236e2890),
  (0x6ca0ca60a6c06ac0,0x2938da293448),
  (0x6ca6ca6aa6cc6ace,0x2a491a29b6c8),
  (0x6ca6ca6aeeceeeee,0x29b71a4da488),
  (0x6ca6ca6aeeee0000,0x29a4da7114c8),
  (0x6ca6ca6aeeeeeeee,0x2a34da71a4c8),
  (0x6ce6caeaeeeeeeee,0x2a471a71a8c8),
  (0x6ceecaeeee2ceece,0x29c71a69a688),
  (0x6ceecaeeeecceece,0x29c71a6da688),
  (0x6db7da7bb7cd7bde,0x3249222db6d8)]
def table9 : Array Row := #[
  (0x6db7da7bffdfffff,0x2db7224da490),
  (0x6db7da7bffff0000,0x3225227214d8),
  (0x6db7da7bffffffff,0x3235227224d8),
  (0x6dbfda7fffddffdf,0x2dc71a6e2890),
  (0x6ddfdadfffdd0000,0x2da51a6d9690),
  (0x6ddfdadfffddffdf,0x2da71a6e2690),
  (0x6ddfdadfffdf0000,0x2d251a6d9690),
  (0x6ddfdadfffdfffdf,0x2d2722722690),
  (0x6ddfdadfffff7bff,0x2dc51a722690),
  (0x6ddfdadfffffffff,0x2dc7226e2690),
  (0x6de0dae0ffd0ffd0,0x2d36da6da650),
  (0x6defdaefffdd0000,0x2db51a6d9690),
  (0x6defdaefffddffdf,0x2db71a6da690),
  (0x6defdaefffffeeff,0x2dc51a722690),
  (0x6df0daf0ff300000,0x29249a699658),
  (0x6df0daf0ff307bf0,0x2936a26da650),
  (0x6df0daf0ff30ff30,0x29369a6da650),
  (0x6df0daf0ff30ffd0,0x2936da6a2650),
  (0x6df0daf0ff30fff0,0x2936a26da858),
  (0x6df0daf0ffd0ffd0,0x2d46da49a650),
  (0x6df0daf0fff0fff0,0x31449a6da858),
  (0x6df7dafbff3fffff,0x29b7226e2690),
  (0x6df7dafbffdfffff,0x2dc7224da690),
  (0x6df7dafbfff3ffff,0x2dc71a6da890),
  (0x6df7dafbffffffff,0x2dc4e271a690),
  (0x6dffdaffff33ffff,0x29b71a6e2890),
  (0x6dffdaffff3dffdf,0x29c71a6a2898),
  (0x6dffdaffff3fffff,0x29c722722898),
  (0x6dffdaffffddffdf,0x2dc71a6e2890),
  (0x6dffdaffffdfffff,0x31c7226e2898),
  (0x6dffdaffffefffff,0x2dc71a722890),
  (0x6dffdafffffdffdf,0x2dc71a6a2898)]
def table10 : Array Row := #[
  (0x6dffdafffffdffff,0x2dc4da71a690),
  (0x6dffdaffffffffff,0x31c722722898),
  (0x6e8cea4ceeceeece,0x29b6da4d2688),
  (0x6eaeea6eee02eece,0x29c6da4d2688),
  (0x6eaeea6eee0ceeee,0x29b7126da688),
  (0x6eaeea6eeeceeece,0x29c8e34d3688),
  (0x6eaeea6eeeee6aee,0x29c91a723688),
  (0x6ec0eac0cc006ae0,0x2934926da448),
  (0x6ec0eac0cc00cce0,0x2936d249a448),
  (0x6ec0eac0eec0eec0,0x2938da4db448),
  (0x6ec0eac0eec0eee0,0x2938da4db448),
  (0x6ec0eac0eee06ae0,0x2934da723448),
  (0x6ec0eac0eee0eee0,0x2936da723448),
  (0x6ec6eacacc0eeece,0x2927126da688),
  (0x6ec6eacacc0eeeee,0x2937126da688),
  (0x6ecceacccc0eccee,0x29c71a69a688),
  (0x6eceeacecc02eece,0x29a71a4da488),
  (0x6eceeacecc02eeee,0x29b71a4da488),
  (0x6eceeacecc0ceeee,0x29c6da6da688),
  (0x6eceeaceeeceeece,0x29b91a4db688),
  (0x6eceeaceeeceeeee,0x29c91a4db688),
  (0x6eceeaceeeee6aee,0x29c4da723688),
  (0x6eceeaceeeeeeee2,0x29c91a71b688),
  (0x6eceeaceeeeeeeee,0x29c923923688),
  (0x6ee0eae0eec00000,0x2934dc691448),
  (0x6ee0eae0eec06ae0,0x2938da4db448),
  (0x6ee0eae0eec0eec0,0x2939236db448),
  (0x6ee0eae0eec0eee0,0x2939246db448),
  (0x6ee0eae0eee00000,0x2934dc691448),
  (0x6ee0eae0eee06ae0,0x2938da723448),
  (0x6ee0eae0eee0eee0,0x293924923448),
  (0x6ee6eaeaeeceeeee,0x2a471a4da6c8)]
def table11 : Array Row := #[
  (0x6ee6eaeaeeeeeeee,0x2a471a71a8c8),
  (0x6eeeeaeeeecceeee,0x2a47236da6c8),
  (0x6eeeeaeeeeceeeee,0x2a49246db6c8),
  (0x6eeeeaeeeeeeeee2,0x2a491a7238c8),
  (0x6eeeeaeeeeeeeeee,0x2a4924924908),
  (0x6fbffa7fff33ffff,0x29c6da6e2890),
  (0x6fbffa7fff3fffff,0x29b7226e2890),
  (0x6fbffa7fffdfffff,0x31c7224e2898),
  (0x6fbffa7fffffffff,0x31c722722898),
  (0x6fddfadddd1fddff,0x29c71a6a2890),
  (0x6fdffadfdd1dffdf,0x29a6a271a690),
  (0x6fdffadfdd1dffff,0x29c6a26da890),
  (0x6feffaefffddffdf,0x2db72271a690),
  (0x6feffaefffffffff,0x2db71a6e2898),
  (0x6ffffaffff3fffff,0x29c722722898),
  (0x6ffffaffffddffdf,0x2dc7224da690),
  (0x6ffffaffffdfffff,0x31c7224e2898),
  (0x6ffffaffffeffffe,0x31c7226e2898),
  (0x6ffffafffffdffdf,0x2dc7226da690),
  (0x6ffffaffffffffff,0x31c722722898),
  (0x7dcfdbcfffddffdf,0x2db71a4a2690),
  (0x7ddfdbdfffcfffdf,0x2da6e2722690),
  (0x7dffdbffff0dffdf,0x2dc71a6e2890),
  (0x7dffdbffffddffdf,0x2e491b4a38d0),
  (0x7dffdbffffddffff,0x2dc72371a890),
  (0x7dffdbffffefffff,0x2db6da722890),
  (0x7dffdbffffffffff,0x2dc71b9238d0),
  (0x7fcffbcfdd1dff3f,0x2dc6a2712890),
  (0x7fcffbcfdd1fff3f,0x2dc6e2512890),
  (0x7fcffbcfffddffdf,0x2db7224e2690),
  (0x7fcffbcfffdfffdf,0x2db72251a690),
  (0x7fdffbdfdd0dffff,0x2dc6da6da890)]
def table12 : Array Row := #[
  (0x7fdffbdfdd0fffff,0x2dc71a6e2890),
  (0x7fdffbdfdd1fffff,0x2dc722522890),
  (0x7fdffbdfffcfffdf,0x2db722722690),
  (0x7fdffbdfffcfffff,0x2dc722522690),
  (0x7fdffbdfffdfffdf,0x2db922523690),
  (0x7fdffbdfffdfffff,0x2dc922523890),
  (0x7fdffbdfffffeeff,0x2dc9226e3690),
  (0x7fdffbdfffffffff,0x2dc923923890),
  (0x7ffefbfefffffffe,0x3245227228d8),
  (0x7ffefbfeffffffff,0x3247227228d8),
  (0x7ffffbffffcdffff,0x2dc7234da690),
  (0x7ffffbffffcfffff,0x31c723722898),
  (0x7ffffbffffdfffff,0x3249247238d8),
  (0x7ffffbfffffffffe,0x3249227238d8),
  (0x7ffffbffffffffff,0x324924924920),
  (0xcc20cc2022c022c0,0x293691293448),
  (0xcc22cc2222cc22cc,0x2a49112a4908),
  (0xcc22cc226ace0000,0x29a4d14d14c8),
  (0xcc22cc226acea6ec,0x2a37114da4c8),
  (0xcc23cc2322cc33cc,0x31b6e12da698),
  (0xcc2acc26480ca6cc,0x29b6914d2688),
  (0xcc2acc266acc0000,0x29a4d14d16c8),
  (0xcc2acc266acca6cc,0x29b6d14d28c8),
  (0xcc2acc266acea6cc,0x29b6d14d28c8),
  (0xcc2acc266acea6ec,0x2a37114da6c8),
  (0xcc32cc3233cc33cc,0x3249213246d8),
  (0xcc33cc3333cc33cc,0x324921324920),
  (0xcc33cc337bde0000,0x322521521520),
  (0xcc33cc337bdeb7ed,0x323721522520),
  (0xcc60cca06ac0a6c0,0x2936914dc448),
  (0xcc60cca06ac0a6e0,0x2936914dc448),
  (0xcc6acca66acca6cc,0x2a49114e4908)]
def table13 : Array Row := #[
  (0xcc6acca66acea6ec,0x2a49114e4908),
  (0xcc70ccb07bd00000,0x2d2499499658),
  (0xcc70ccb07bd0b7c0,0x2d369949a858),
  (0xcc70ccb07bd0b7e0,0x3136a14da858),
  (0xcc7bccb77bdcb7cd,0x2db6d94a2898),
  (0xcc7bccb77bdeb7ed,0x31b6e1522898),
  (0xcdffdcffffdffffe,0x2dc722722898),
  (0xce0aec0600cca6cc,0x29b6d14da688),
  (0xce0aec066a0ea60c,0x28a8d14d3688),
  (0xce2aec2622cca6cc,0x29b6d14db6c8),
  (0xce2aec2622cca6ec,0x29b6d14e3488),
  (0xce2aec2622cea6ec,0x2a49114e38c8),
  (0xce2aec266a0ea62c,0x29a6d14e3488),
  (0xce2aec266a0ea6cc,0x29c6d14db688),
  (0xce2aec266a0ea6ec,0x29b6d14e3488),
  (0xce2aec266acca6cc,0x29c8d14db8c8),
  (0xce2aec266acea6cc,0x29c8d14dc8c8),
  (0xce2aec266acea6ec,0x2a49114e48c8),
  (0xce3bec377bdeb7ed,0x31b6e14e28a0),
  (0xce60eca06ac022e0,0x2936914dc448),
  (0xce60eca06ac0a6c0,0x2936914dc448),
  (0xce60eca06ac0a6e0,0x2936914dc448),
  (0xce60eca06acea6ec,0x29b7114da8c8),
  (0xce62eca26ac2a6ec,0x2a36d14da8c8),
  (0xce62eca26acea6ec,0x2a37114da908),
  (0xce6aeca66a02a6ec,0x29b7114da8c8),
  (0xce6aeca66a0ea6ec,0x29c7114e38c8),
  (0xce6aeca66ac2a6ec,0x2a37114da908),
  (0xce6aeca66acca6cc,0x2a49114e38c8),
  (0xce6aeca66acca6ec,0x2a49114e3908),
  (0xce6aeca66acea6e0,0x2a49114e38c8),
  (0xce6aeca66acea6ec,0x2a49114e4908)]
def table14 : Array Row := #[
  (0xce6aeca67bdeb7ed,0x2e36a151a8d8),
  (0xce6beca77bdea6ed,0x31c4d9523698),
  (0xce6beca77bdeb7ed,0x31b6e14e2898),
  (0xce7becb77bceb7ed,0x31b6e1522898),
  (0xce7becb77bdeb7ed,0x324921524920),
  (0xcffffcffffcfffff,0x2dc723722898),
  (0xdc3bcd3733deb7ed,0x2db6d9522890),
  (0xdc3bcd37590cb7cd,0x2db6d94da890),
  (0xdc3bcd37591e952d,0x2da8d9523690),
  (0xdc3bcd377bccb7cd,0x2db6d94da8d8),
  (0xdc3bcd377bceb7cd,0x2db6d95128d0),
  (0xdc3bcd377bdeb7ed,0x3249215248d8),
  (0xdc4bcd8748deb7ed,0x2db6e14e2898),
  (0xdc59cd9559dc95cd,0x2649194a4910),
  (0xdc59cd957bdeb7ed,0x2e369951a8d0),
  (0xdc5acd967bdeb7ed,0x2db7195228d0),
  (0xdc5bcd9759deb7ed,0x2db6e14e28a0),
  (0xdc5bcd977b0cb7cd,0x2da6d94e2690),
  (0xdc5bcd977b1eb7cd,0x2da6d951a690),
  (0xdc5bcd977bdcb7cd,0x2da7194e26d0),
  (0xdc5bcd977bdeb7cd,0x2da7195226d0),
  (0xdc5bcd977bdeb7ed,0x2e49195238d0),
  (0xdc5dcd9d59dddddd,0x25b6e38e2890),
  (0xdc7bcdb77b0cb7cd,0x2db6d94e2890),
  (0xdc7bcdb77b12b7ed,0x2e37195228d0),
  (0xdc7bcdb77bccb7cd,0x2e49194e38d8),
  (0xdc7bcdb77bdcb7cd,0x2e49194e4918),
  (0xdc7bcdb77bdcb7ed,0x2db6d9523690),
  (0xdc7bcdb77bdeb7ed,0x324921524920),
  (0xdd3fdd3fb7ffb7ff,0x2dc523722690),
  (0xdd3fdd3fdd2ddd3f,0x2da722722690),
  (0xdd3fdd3fdd3fdd3f,0x2da924924690)]
def table15 : Array Row := #[
  (0xdd3fdd3fffffb7ff,0x2dc523922690),
  (0xdd7fddbfff3fff3f,0x2db71a6e2890),
  (0xdd7fddbfffedffdf,0x2dc71a6da890),
  (0xdd7fddbfffffffff,0x2db6e391a890),
  (0xddd9ddd5dddcdddd,0x2648e39248d0),
  (0xdddddddddddddddd,0x264924924910),
  (0xddddddddffff0000,0x2e44a4911910),
  (0xddddddddffffffff,0x2e46a491a910),
  (0xddf0ddf0fff0ffd0,0x2d471b6a2650),
  (0xddf0ddf0fff0fff0,0x2d47238e2650),
  (0xddffddffff3dffdf,0x2dc71a6a2890),
  (0xddffddffff3fffff,0x2dc723922890),
  (0xddffddffffddffff,0x2dc723922890),
  (0xddffddffffedffdf,0x2dc71a6a2890),
  (0xddffddffffefffff,0x2dc71a6e2890),
  (0xddffddfffffdffdf,0x2dc71b6a2890),
  (0xddffddffffffffff,0x2dc723922890),
  (0xde5aed9659deb7ed,0x2db71951a8d0),
  (0xde5aed967bdeb7ed,0x3237215228d8),
  (0xde5bed9759dcb7cd,0x2db6d951b6d0),
  (0xde5bed9759dcb7ed,0x2dc69951b890),
  (0xde5bed9759deb7ed,0x3249215238e0),
  (0xde5bed977bceb7cd,0x2db8e1523698),
  (0xde5bed977bdeb7cd,0x2db9215246d8),
  (0xde5bed977bdeb7ed,0x324921524920),
  (0xde6aeda67bceb7ed,0x31b72151a8d8),
  (0xde6beda76adeb7ed,0x31b6e1522898),
  (0xde6beda77bccb7ed,0x31b7195228d8),
  (0xde6beda77bcea6ed,0x31b8e1523698),
  (0xde6beda77bceb7cd,0x2db8e1523898),
  (0xde6beda77bceb7ec,0x31b9215238d8),
  (0xde6beda77bceb7ed,0x31b921524918)]
def table16 : Array Row := #[
  (0xde6beda77bdeb7ed,0x324921524920),
  (0xde7aedb67bdeb7ec,0x3249215246d8),
  (0xde7aedb67bdeb7ed,0x3237215228d8),
  (0xde7bedb77bccb7cd,0x3249215238d8),
  (0xde7bedb77bccb7ed,0x3237215228d8),
  (0xde7bedb77bceb7ec,0x3249215238d8),
  (0xde7bedb77bceb7ed,0x324921524920),
  (0xde7bedb77bdeb7ec,0x3249215238d8),
  (0xde7bedb77bdeb7ed,0x324921524920),
  (0xde7bedb7ffffffff,0x323723722520),
  (0xdeffedffffdeffff,0x2d3723922898),
  (0xdeffedfffffeffff,0x313723922898),
  (0xdf7ffdbfb7ffb7ff,0x2dc523923690),
  (0xdf7ffdbfdd3fb7ff,0x2dc523922690),
  (0xdf7ffdbfffffb7ff,0x2dc523923890),
  (0xdf7ffdbfffffffff,0x2dc723922890),
  (0xdfbffd7fffcfffdf,0x2dc6e271a690),
  (0xdfbffd7fffedffdf,0x2db6e26da890),
  (0xdfbffd7fffefffdf,0x2dc6da6da890),
  (0xdfdffddfffdfffdf,0x2db723922690),
  (0xdfdffddfffffffff,0x2dc7248e2890),
  (0xdffbfdf7ffdffffd,0x2e451b8e28d0),
  (0xdffbfdf7fffeffff,0x2a37239228d0),
  (0xdffbfdf7fffffffd,0x2e451b9228d0),
  (0xdffffdffff0ffffd,0x2dc71b8e2890),
  (0xdffffdffff1fffff,0x2dc722722898),
  (0xdffffdffffcdffff,0x2db722722898),
  (0xdffffdffffcffffd,0x2dc7238e2898),
  (0xdffffdffffcfffff,0x2dc723922898),
  (0xdffffdffffddfffd,0x2e47236e28d0),
  (0xdffffdffffdefffd,0x2e47238e28d8),
  (0xdffffdffffdffffd,0x2e49238e4920)]
def table17 : Array Row := #[
  (0xdffffdffffdfffff,0x2dc7239228a0),
  (0xdffffdfffffeffff,0x3245239228d8),
  (0xdffffdffffffffff,0x324924924920),
  (0xfcbfcf7fffffffef,0x31c4e2722898),
  (0xfcbfcf7fffffffff,0x2dc722722898),
  (0xfcffcffffffeffff,0x314723922898),
  (0xfcffcfffffffffff,0x2dc723722898),
  (0xfdbfdf7fb7edffff,0x2db722722690),
  (0xfdbfdf7fb7ffffff,0x2dc724722890),
  (0xfdbfdf7fdd0dffdf,0x2dc6da6da890),
  (0xfdbfdf7fddcdffdf,0x2dc6da69a890),
  (0xfdbfdf7fddfdffdf,0x2db71a6a2690),
  (0xfdbfdf7fffcfffdf,0x2dc6e271a690),
  (0xfdbfdf7fffedffdf,0x2dc6da6da8d8),
  (0xfdbfdf7fffefffdf,0x2dc6e271a8d0),
  (0xfdbfdf7fffffffff,0x3249249248d8),
  (0xfdfbdff7ffffffff,0x2dc71a7228d0),
  (0xfdffdfffff0dffdf,0x2dc71a6e2890),
  (0xfdffdfffffddffdf,0x2e491b6e38d0),
  (0xfdffdfffffddffff,0x2dc71a723890),
  (0xfdffdfffffdfffff,0x2dc72371a690),
  (0xfdffdffffffdffd0,0x2e491a6e38d0),
  (0xfdffdffffffdffdf,0x2e491b6e4918),
  (0xfdffdffffffdffff,0x2e47227238d0),
  (0xfdffdffffffffffd,0x2dc71a7238d0),
  (0xfdffdfffffffffff,0x324924924920),
  (0xfeffefffffdeffff,0x3137239228d8),
  (0xfeffeffffffeffef,0x32491b924918),
  (0xfeffeffffffeffff,0x3147239228d8),
  (0xfeffefffffffffff,0x31c723922898),
  (0xffffffffffcdffff,0x3247239228d8),
  (0xffffffffffceffff,0x31c723922898)]
def table18 : Array Row := #[
  (0xffffffffffcfffff,0x31c7239238d8),
  (0xffffffffffdeffef,0x31c7239238d8),
  (0xffffffffffdefffe,0x3247237228d8),
  (0xffffffffffdeffff,0x3247239238d8),
  (0xffffffffffdffffe,0x3249237238d8),
  (0xffffffffffdfffff,0x324924924920),
  (0xfffffffffffeffef,0x31c7239238d8),
  (0xfffffffffffeffff,0x3247239248d8)]
def table : Array Row := table0 ++ table1 ++ table2 ++ table3 ++ table4 ++ table5 ++ table6 ++ table7 ++ table8 ++ table9 ++ table10 ++ table11 ++ table12 ++ table13 ++ table14 ++ table15 ++ table16 ++ table17 ++ table18

def forward (pm : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut sums := #[]
  let mut mins := #[]
  for z in [:64] do
    let p := #[z &&& 3, (z >>> 2) &&& 3, (z >>> 4) &&& 3]
    let p := p.push (1 ^^^ p[0]! ^^^ p[1]! ^^^ p[2]!)
    let mut q := #[0,0,0,0]
    for j in [:4] do
      q := q.set! pm[j]! p[j]!
    sums := sums.push (q[0]! + 4*q[1]! + 16*q[2]!)
  for m in [:16] do
    let mut n := 0
    for j in [:4] do
      if m.testBit j then n := n ||| (1 <<< pm[j]!)
    mins := mins.push n
  return (sums,mins)

def morphisms : Array (Array Nat × Array Nat) := perms.map forward

def transform (x : Row) (M : Array Nat × Array Nat) : Row := Id.run do
  let mut a := 0
  let mut b := 0
  for i in [:64] do
    if x.1 &&& bit i != 0 then a := a ||| bit M.1[i]!
  for i in [:16] do
    b := b ||| (digit x.2 i <<< UInt64.ofNat (3*M.2[i]!))
  return (a,b)

def orbit (x : Row) : Array Row := Id.run do
  let mut O := #[]
  for p in morphisms do
    let y := transform x p
    if !(O.contains y) then O := O.push y
  return O

def palette (p : Nat) (k : Nat) : Nat :=
  if k == 1 then p else if k == p then 1 else k

def recolor (p : Nat) (r : UInt64) : UInt64 × Array Nat := Id.run do
  let mut x : UInt64 := 0
  let mut support := #[]
  for i in [:64] do
    if r &&& bit i != 0 then
      let a := palette p (i &&& 3)
      let b := palette p ((i >>> 2) &&& 3)
      let c := palette p ((i >>> 4) &&& 3)
      let z := a + 4*b + 16*c
      x := x ||| bit z
      support := support.push z
  return (x,support)

structure Ready where
  raw : Row
  one : UInt64 × Array Nat
  two : UInt64 × Array Nat
  three : UInt64 × Array Nat

def ready (x : Row) : Ready := ⟨x,recolor 1 x.1,recolor 2 x.1,recolor 3 x.1⟩

def swap (x mask : UInt64) (b : UInt64) : UInt64 :=
  ((x &&& mask) <<< b) ||| ((x >>> b) &&& mask)

def xorTranslate (a : Nat) (x : UInt64) : UInt64 := Id.run do
  let mut r := x
  if a.testBit 0 then r := swap r 0x5555555555555555 1
  if a.testBit 1 then r := swap r 0x3333333333333333 2
  if a.testBit 2 then r := swap r 0x0f0f0f0f0f0f0f0f 4
  if a.testBit 3 then r := swap r 0x00ff00ff00ff00ff 8
  if a.testBit 4 then r := swap r 0x0000ffff0000ffff 16
  if a.testBit 5 then r := swap r 0x00000000ffffffff 32
  return r

def conv' (a : Array Nat) (b : UInt64) : UInt64 := Id.run do
  let mut c : UInt64 := 0
  for v in a do
    c := c ||| xorTranslate v b
    if c == top then return c
  return c

def conv (a b : UInt64 × Array Nat) : UInt64 :=
  if a.2.size + b.2.size > 64 then top
  else if a.2.size <= b.2.size then conv' a.2 b.1 else conv' b.2 a.1

def fullJoin (a b : Ready) : UInt64 :=
  let x := conv a.two b.three
  if x == top then top else x ||| conv a.three b.two

def leafRow : Row := Id.run do
  let mut c : UInt64 := 0
  for i in [:16] do
    if i.testBit 0 then c := c ||| (1 <<< UInt64.ofNat (3*i))
  return (2,c)

def cutOK (a b : UInt64) : Bool := Id.run do
  for i in [1:15] do
    if digit a i + digit b i < 4 then return false
  return true

def relaxedCutOK (a b : UInt64) : Bool := Id.run do
  let mut exceptions : Nat := 0
  for i in [1:15] do
    let n := digit a i + digit b i
    if n < 3 then return false
    if n == 3 then
      let x := if i &&& (i - 1) == 0 then i else 15 - i
      if x &&& (x - 1) != 0 then return false
      exceptions := exceptions ||| x
  let count := ((List.range 4).filter exceptions.testBit).length
  return count <= 2

def upperOK (a b lim : UInt64) : Bool := Id.run do
  for i in [:16] do
    let u := min 4 (min (digit a i + digit b i) (1 + digit a (15-i) + digit b (15-i)))
    if u > digit lim i then return false
  return true

def allDemand (a b : Ready) : Bool :=
  let f := conv a.one b.one
  f == top || (f ||| (recolor 2 f).1 ||| (recolor 3 f).1) == top

def exactAudit : Bool := Id.run do
  if table.size != 584 then return false
  let O := table.map (fun r => (orbit r).map ready)
  let mut limits : Std.HashMap UInt64 UInt64 := {}
  for L in O do
    for z in L do
      if let some old := limits[z.raw.1]? then
        if old != z.raw.2 then return false
      limits := limits.insert z.raw.1 z.raw.2
  if limits[leafRow.1]? != some leafRow.2 then return false
  for i in [:table.size] do
    let a := ready table[i]!
    for j in [:i+1] do
      for b in O[j]! do
        if cutOK a.raw.2 b.raw.2 && !(allDemand a b) then return false
        if a.raw.1 &&& b.raw.1 == 0 && relaxedCutOK a.raw.2 b.raw.2 then return false
        let f := fullJoin a b
        if f != top then
          match limits[f]? with
          | none => return false
          | some lim => if !(upperOK a.raw.2 b.raw.2 lim) then return false
  return true

set_option maxHeartbeats 0
set_option maxRecDepth 12000
theorem tableSize : table.size = 584 := by decide

theorem firstCanonicalFlux : table[0]!.1 = 1 := by decide

set_option maxHeartbeats 0
set_option maxRecDepth 12000
-- Native arithmetic audit, distinct from the ordinary logical induction.
theorem concreteCertificate : exactAudit = true := by native_decide
#print axioms tableSize
#print axioms firstCanonicalFlux
#print axioms concreteCertificate

end FourMarkNumeric
