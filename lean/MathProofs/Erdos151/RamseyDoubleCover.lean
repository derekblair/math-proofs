import MathProofs.Erdos151.RamseyDoublePieceA
import MathProofs.Erdos151.RamseyDoublePieceB
import MathProofs.Erdos151.RamseyDoublePieceC
import MathProofs.Erdos151.RamseyDoublePieceD
import MathProofs.Erdos151.RamseyDoublePieceE
import MathProofs.Erdos151.RamseyDoublePieceF
import MathProofs.Erdos151.RamseyDoublePieceG

/-! The kernel checks of the enumeration of the multigraphs of
double labels over the five pairs of the mark 0: the encodings,
the total, and the case analysis that joins the pieces. The
generator `double_graphs.py` of the independent check writes this
file and the piece files. -/

namespace Erdos151

/-- The encodings of the 352 multigraphs, in the order of the independent
check: the multiplicities of the pairs of marks in lexicographic order as
base four digits, least significant first. -/
def Multi.encodes : List ℕ :=
  [
    18432512, 21529088, 68715008, 269255168, 19206656, 22303232, 69489152, 270029312, 23077376, 70263296, 270803456, 34932224, 38028800,
    85214720, 285754880, 38802944, 85988864, 286529024, 54528512, 101714432, 302254592, 18481472, 21578048, 68763968, 269304128, 71860544,
    22352192, 69538112, 270078272, 25448768, 72634688, 273174848, 26222912, 73408832, 273948992, 38077760, 85263680, 285803840, 88360256,
    135546176, 336086336, 41948480, 89134400, 136320320, 289674560, 336860480, 537400640, 104859968, 152045888, 352586048, 21627008, 68812928,
    269353088, 71909504, 25497728, 72683648, 273223808, 75780224, 29368448, 76554368, 277094528, 88409216, 135595136, 336135296, 138691712,
    92279936, 139465856, 340006016, 155191424, 202377344, 402917504, 19267856, 22364432, 69550352, 270090512, 25461008, 72646928, 273187088,
    23138576, 70324496, 270864656, 26235152, 73421072, 273961232, 274735376, 38864144, 86050064, 286590224, 41960720, 89146640, 136332560,
    289686800, 336872720, 537412880, 290460944, 337646864, 538187024, 306186512, 353372432, 553912592, 22413392, 69599312, 270139472, 25509968,
    72695888, 273236048, 75792464, 26284112, 73470032, 274010192, 29380688, 76566608, 277106768, 277880912, 42009680, 89195600, 136381520,
    289735760, 336921680, 537461840, 92292176, 139478096, 340018256, 293606480, 340792400, 541332560, 356517968, 403703888, 604244048, 23199776,
    70385696, 270925856, 26296352, 73482272, 274022432, 29392928, 76578848, 277119008, 274796576, 277893152, 290522144, 337708064, 538248224,
    293618720, 340804640, 541344800, 542118944, 557844512, 605030432, 805570592, 34996484, 38093060, 85278980, 285819140, 88375556, 135561476,
    336101636, 38867204, 86053124, 286593284, 41963780, 89149700, 136335620, 289689860, 336875780, 537415940, 290464004, 337649924, 538190084,
    54592772, 101778692, 302318852, 104875268, 152061188, 352601348, 306189572, 353375492, 553915652, 369101060, 38142020, 85327940, 285868100,
    88424516, 135610436, 336150596, 138707012, 42012740, 89198660, 136384580, 289738820, 336924740, 537464900, 92295236, 139481156, 340021316,
    293609540, 340795460, 541335620, 104924228, 152110148, 352650308, 155206724, 202392644, 402932804, 356521028, 403706948, 604247108, 419432516,
    38928404, 86114324, 286654484, 42024980, 89210900, 136396820, 289751060, 336936980, 537477140, 92307476, 139493396, 340033556, 290525204,
    337711124, 538251284, 293621780, 340807700, 541347860, 542122004, 306250772, 353436692, 553976852, 356533268, 403719188, 604259348, 557847572,
    605033492, 805573652, 620759060, 54657032, 101842952, 302383112, 104939528, 152125448, 352665608, 155222024, 202407944, 402948104, 306253832,
    353439752, 553979912, 356536328, 403722248, 604262408, 557850632, 605036552, 805576712, 369165320, 419447816, 620762120, 39125249, 86311169,
    286851329, 42221825, 89407745, 136593665, 289947905, 337133825, 537673985, 42995969, 90181889, 137367809, 290722049, 337907969, 538448129,
    58721537, 105907457, 153093377, 306447617, 353633537, 554173697, 42270785, 89456705, 136642625, 289996865, 337182785, 537722945, 92553281,
    139739201, 340279361, 46141505, 93327425, 140513345, 293867585, 341053505, 541593665, 109052993, 156238913, 203424833, 356779073, 403964993,
    604505153, 43057169, 90243089, 137429009, 290783249, 337969169, 538509329, 46153745, 93339665, 140525585, 293879825, 341065745, 541605905,
    294653969, 341839889, 542380049, 310379537, 357565457, 404751377, 558105617, 605291537, 805831697, 58785797, 105971717, 153157637, 306511877,
    353697797, 554237957, 109068293, 156254213, 203440133, 356794373, 403980293, 604520453, 310382597, 357568517, 404754437, 558108677, 605294597,
    805834757, 373294085, 420480005, 621020165, 62914562, 110100482, 157286402, 204472322, 310640642, 357826562, 405012482, 558366722, 605552642,
    806092802
  ]

/-- The pieces have 352 multigraphs, as the independent check. The lengths
are those checked in the piece files. -/
theorem Multi.total_length : (Multi.piece [0, 0, 0, 0, 0]).length + (Multi.piece [0, 0, 0, 0, 1]).length + (Multi.piece [0, 0, 0, 0, 2]).length + (Multi.piece [0, 0, 0, 1, 0]).length + (Multi.piece [0, 0, 0, 1, 1]).length + (Multi.piece [0, 0, 0, 2, 0]).length + (Multi.piece [0, 0, 1, 0, 0]).length + (Multi.piece [0, 0, 1, 0, 1]).length + (Multi.piece [0, 0, 1, 1, 0]).length + (Multi.piece [0, 0, 2, 0, 0]).length + (Multi.piece [0, 1, 0, 0, 0]).length + (Multi.piece [0, 1, 0, 0, 1]).length + (Multi.piece [0, 1, 0, 1, 0]).length + (Multi.piece [0, 1, 1, 0, 0]).length + (Multi.piece [0, 2, 0, 0, 0]).length + (Multi.piece [1, 0, 0, 0, 0]).length + (Multi.piece [1, 0, 0, 0, 1]).length + (Multi.piece [1, 0, 0, 1, 0]).length + (Multi.piece [1, 0, 1, 0, 0]).length + (Multi.piece [1, 1, 0, 0, 0]).length + (Multi.piece [2, 0, 0, 0, 0]).length = 352 := by
  rw [Multi.len_00000, Multi.len_00001, Multi.len_00002, Multi.len_00010, Multi.len_00011, Multi.len_00020, Multi.len_00100, Multi.len_00101, Multi.len_00110, Multi.len_00200, Multi.len_01000, Multi.len_01001, Multi.len_01010, Multi.len_01100, Multi.len_02000, Multi.len_10000, Multi.len_10001, Multi.len_10010, Multi.len_10100, Multi.len_11000, Multi.len_20000]

set_option maxRecDepth 8000 in
/-- The encodings of the pieces, in order, are those of the independent check. The
encodings are those checked in the piece files. -/
theorem Multi.all_encodes : (Multi.piece [0, 0, 0, 0, 0]).map Multi.encode
      ++ (Multi.piece [0, 0, 0, 0, 1]).map Multi.encode
      ++ (Multi.piece [0, 0, 0, 0, 2]).map Multi.encode
      ++ (Multi.piece [0, 0, 0, 1, 0]).map Multi.encode
      ++ (Multi.piece [0, 0, 0, 1, 1]).map Multi.encode
      ++ (Multi.piece [0, 0, 0, 2, 0]).map Multi.encode
      ++ (Multi.piece [0, 0, 1, 0, 0]).map Multi.encode
      ++ (Multi.piece [0, 0, 1, 0, 1]).map Multi.encode
      ++ (Multi.piece [0, 0, 1, 1, 0]).map Multi.encode
      ++ (Multi.piece [0, 0, 2, 0, 0]).map Multi.encode
      ++ (Multi.piece [0, 1, 0, 0, 0]).map Multi.encode
      ++ (Multi.piece [0, 1, 0, 0, 1]).map Multi.encode
      ++ (Multi.piece [0, 1, 0, 1, 0]).map Multi.encode
      ++ (Multi.piece [0, 1, 1, 0, 0]).map Multi.encode
      ++ (Multi.piece [0, 2, 0, 0, 0]).map Multi.encode
      ++ (Multi.piece [1, 0, 0, 0, 0]).map Multi.encode
      ++ (Multi.piece [1, 0, 0, 0, 1]).map Multi.encode
      ++ (Multi.piece [1, 0, 0, 1, 0]).map Multi.encode
      ++ (Multi.piece [1, 0, 1, 0, 0]).map Multi.encode
      ++ (Multi.piece [1, 1, 0, 0, 0]).map Multi.encode
      ++ (Multi.piece [2, 0, 0, 0, 0]).map Multi.encode =
      Multi.encodes := by
  rw [Multi.enc_00000, Multi.enc_00001, Multi.enc_00002, Multi.enc_00010, Multi.enc_00011, Multi.enc_00020, Multi.enc_00100, Multi.enc_00101, Multi.enc_00110, Multi.enc_00200, Multi.enc_01000, Multi.enc_01001, Multi.enc_01010, Multi.enc_01100, Multi.enc_02000, Multi.enc_10000, Multi.enc_10001, Multi.enc_10010, Multi.enc_10100, Multi.enc_11000, Multi.enc_20000]
  decide

/-- Every multigraph of the enumeration is carried to the multigraph of
double labels of one of the 21 representatives. -/
theorem Multi.covered_all {χ : Fin 6 → Fin 6 → ℕ} (hχ : χ ∈ Multi.all) :
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  rw [Multi.all, Multi.pairs_eq5] at hχ
  rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get Multi.six (0, 1).1) (Multi.get Multi.six (0, 1).2) + 1) = 3 from rfl] at hχ
  rw [Multi.mem_sumTo_iff] at hχ
  obtain ⟨m, hm, hχ⟩ := hχ
  dsimp only at hχ
  interval_cases m
  ·
    rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1) (Multi.get (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).2) + 1) = 3 from rfl] at hχ
    rw [Multi.mem_sumTo_iff] at hχ
    obtain ⟨m, hm, hχ⟩ := hχ
    dsimp only at hχ
    interval_cases m
    ·
      rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1) (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).2) + 1) = 3 from rfl] at hχ
      rw [Multi.mem_sumTo_iff] at hχ
      obtain ⟨m, hm, hχ⟩ := hχ
      dsimp only at hχ
      interval_cases m
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).2) + 1) = 3 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 3 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_00000 χ hχ
          ·
            exact Multi.covered_00001 χ hχ
          ·
            exact Multi.covered_00002 χ hχ
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 1) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 1) (0, 5).2) + 1) = 2 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_00010 χ hχ
          ·
            exact Multi.covered_00011 χ hχ
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 2) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 2) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_00020 χ hχ
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).2) + 1) = 2 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 2 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_00100 χ hχ
          ·
            exact Multi.covered_00101 χ hχ
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 1) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 1) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_00110 χ hχ
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 2) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 2) (0, 4).2) + 1) = 1 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 2) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 2) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_00200 χ hχ
    ·
      rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1) (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).2) + 1) = 2 from rfl] at hχ
      rw [Multi.mem_sumTo_iff] at hχ
      obtain ⟨m, hm, hχ⟩ := hχ
      dsimp only at hχ
      interval_cases m
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).2) + 1) = 2 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 2 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_01000 χ hχ
          ·
            exact Multi.covered_01001 χ hχ
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 1) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 1) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_01010 χ hχ
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 1) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 1) (0, 4).2) + 1) = 1 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_01100 χ hχ
    ·
      rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 2) (0, 3).1) (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 2) (0, 3).2) + 1) = 1 from rfl] at hχ
      rw [Multi.mem_sumTo_iff] at hχ
      obtain ⟨m, hm, hχ⟩ := hχ
      dsimp only at hχ
      interval_cases m
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 2) (0, 3).1 (0, 3).2 0) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 2) (0, 3).1 (0, 3).2 0) (0, 4).2) + 1) = 1 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 2) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 0) (0, 2).1 (0, 2).2 2) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_02000 χ hχ
  ·
    rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1) (Multi.get (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).2) + 1) = 2 from rfl] at hχ
    rw [Multi.mem_sumTo_iff] at hχ
    obtain ⟨m, hm, hχ⟩ := hχ
    dsimp only at hχ
    interval_cases m
    ·
      rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1) (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).2) + 1) = 2 from rfl] at hχ
      rw [Multi.mem_sumTo_iff] at hχ
      obtain ⟨m, hm, hχ⟩ := hχ
      dsimp only at hχ
      interval_cases m
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).2) + 1) = 2 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 2 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_10000 χ hχ
          ·
            exact Multi.covered_10001 χ hχ
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 1) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 1) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_10010 χ hχ
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).2) + 1) = 1 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 1) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_10100 χ hχ
    ·
      rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 1) (0, 3).1) (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 1) (0, 3).2) + 1) = 1 from rfl] at hχ
      rw [Multi.mem_sumTo_iff] at hχ
      obtain ⟨m, hm, hχ⟩ := hχ
      dsimp only at hχ
      interval_cases m
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).2) + 1) = 1 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 1) (0, 2).1 (0, 2).2 1) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_11000 χ hχ
  ·
    rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).1) (Multi.get (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).2) + 1) = 1 from rfl] at hχ
    rw [Multi.mem_sumTo_iff] at hχ
    obtain ⟨m, hm, hχ⟩ := hχ
    dsimp only at hχ
    interval_cases m
    ·
      rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).1 (0, 2).2 0) (0, 3).1) (Multi.get (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).1 (0, 2).2 0) (0, 3).2) + 1) = 1 from rfl] at hχ
      rw [Multi.mem_sumTo_iff] at hχ
      obtain ⟨m, hm, hχ⟩ := hχ
      dsimp only at hχ
      interval_cases m
      ·
        rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).2) + 1) = 1 from rfl] at hχ
        rw [Multi.mem_sumTo_iff] at hχ
        obtain ⟨m, hm, hχ⟩ := hχ
        dsimp only at hχ
        interval_cases m
        ·
          rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).1) (Multi.get (Multi.consume (Multi.consume (Multi.consume (Multi.consume Multi.six (0, 1).1 (0, 1).2 2) (0, 2).1 (0, 2).2 0) (0, 3).1 (0, 3).2 0) (0, 4).1 (0, 4).2 0) (0, 5).2) + 1) = 1 from rfl] at hχ
          rw [Multi.mem_sumTo_iff] at hχ
          obtain ⟨m, hm, hχ⟩ := hχ
          dsimp only at hχ
          interval_cases m
          ·
            exact Multi.covered_20000 χ hχ

end Erdos151
