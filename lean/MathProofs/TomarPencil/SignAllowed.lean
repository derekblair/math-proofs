import MathProofs.TomarPencil.SignBad0
import MathProofs.TomarPencil.SignBad1
import MathProofs.TomarPencil.SignBad2
import MathProofs.TomarPencil.SignBad3
import MathProofs.TomarPencil.SignBad4
import MathProofs.TomarPencil.SignBad5
import MathProofs.TomarPencil.SignBad6
import MathProofs.TomarPencil.SignBad7
import MathProofs.TomarPencil.SignBad8
import MathProofs.TomarPencil.SignBad9
import MathProofs.TomarPencil.SignBad10
import MathProofs.TomarPencil.SignBad11
import MathProofs.TomarPencil.SignPath0
import MathProofs.TomarPencil.SignPath1
import MathProofs.TomarPencil.SignPath2
import MathProofs.TomarPencil.SignPath3
import MathProofs.TomarPencil.SignPath4
import MathProofs.TomarPencil.SignPath5
import MathProofs.TomarPencil.SignPath6
import MathProofs.TomarPencil.SignPath7
import MathProofs.TomarPencil.SignPath8
import MathProofs.TomarPencil.SignPath9
import MathProofs.TomarPencil.SignPath10
import MathProofs.TomarPencil.SignPath11
import MathProofs.TomarPencil.SignPath12
import MathProofs.TomarPencil.SignPath13
import MathProofs.TomarPencil.SignPath14
import MathProofs.TomarPencil.SignPath15

/-! Local rejection. Follow a strictly decreasing positive depth to
an explicitly rejected representative. -/
namespace TomarPencil.Uniform.Sign
open Cover

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem descending (w : ℕ) (b : w < 65536) : decrease w = true := by
  by_cases h0 : w < 4096
  · have e := every_at path0 (show w - 0 < 4096 by omega)
    rwa [show 0 + (w - 0) = w by omega] at e
  by_cases h1 : w < 8192
  · have e := every_at path1 (show w - 4096 < 4096 by omega)
    rwa [show 4096 + (w - 4096) = w by omega] at e
  by_cases h2 : w < 12288
  · have e := every_at path2 (show w - 8192 < 4096 by omega)
    rwa [show 8192 + (w - 8192) = w by omega] at e
  by_cases h3 : w < 16384
  · have e := every_at path3 (show w - 12288 < 4096 by omega)
    rwa [show 12288 + (w - 12288) = w by omega] at e
  by_cases h4 : w < 20480
  · have e := every_at path4 (show w - 16384 < 4096 by omega)
    rwa [show 16384 + (w - 16384) = w by omega] at e
  by_cases h5 : w < 24576
  · have e := every_at path5 (show w - 20480 < 4096 by omega)
    rwa [show 20480 + (w - 20480) = w by omega] at e
  by_cases h6 : w < 28672
  · have e := every_at path6 (show w - 24576 < 4096 by omega)
    rwa [show 24576 + (w - 24576) = w by omega] at e
  by_cases h7 : w < 32768
  · have e := every_at path7 (show w - 28672 < 4096 by omega)
    rwa [show 28672 + (w - 28672) = w by omega] at e
  by_cases h8 : w < 36864
  · have e := every_at path8 (show w - 32768 < 4096 by omega)
    rwa [show 32768 + (w - 32768) = w by omega] at e
  by_cases h9 : w < 40960
  · have e := every_at path9 (show w - 36864 < 4096 by omega)
    rwa [show 36864 + (w - 36864) = w by omega] at e
  by_cases h10 : w < 45056
  · have e := every_at path10 (show w - 40960 < 4096 by omega)
    rwa [show 40960 + (w - 40960) = w by omega] at e
  by_cases h11 : w < 49152
  · have e := every_at path11 (show w - 45056 < 4096 by omega)
    rwa [show 45056 + (w - 45056) = w by omega] at e
  by_cases h12 : w < 53248
  · have e := every_at path12 (show w - 49152 < 4096 by omega)
    rwa [show 49152 + (w - 49152) = w by omega] at e
  by_cases h13 : w < 57344
  · have e := every_at path13 (show w - 53248 < 4096 by omega)
    rwa [show 53248 + (w - 53248) = w by omega] at e
  by_cases h14 : w < 61440
  · have e := every_at path14 (show w - 57344 < 4096 by omega)
    rwa [show 57344 + (w - 57344) = w by omega] at e
  by_cases h15 : w < 65536
  · have e := every_at path15 (show w - 61440 < 4096 by omega)
    rwa [show 61440 + (w - 61440) = w by omega] at e
  omega

theorem reps_bad : ∀ w ∈ reps, ¬ Possible (decode w) := by
  unfold reps
  refine List.forall_mem_cons.mpr ⟨bad1,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad3,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad5,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad7,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad9,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad11,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad15,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad27,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad29,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad37,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad39,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad43,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad45,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad75,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad261,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad262,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad263,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad269,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad270,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad271,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad274,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad275,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad277,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad278,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad283,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad289,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad291,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad293,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad294,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad295,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad298,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad301,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad302,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad303,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad305,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad309,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad310,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad313,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad317,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad318,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad323,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad325,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad327,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad331,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad335,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad339,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad341,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad343,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad347,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad351,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad390,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad391,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad395,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad402,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad403,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad406,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad421,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad428,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad773,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad775,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad781,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad783,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad789,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad791,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad793,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad795,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad805,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad807,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad809,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad810,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad811,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad813,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad814,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad815,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad817,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad818,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad819,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad821,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad822,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad823,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad825,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad826,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad827,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad829,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad841,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad842,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad843,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad845,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad846,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad847,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad848,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad849,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad851,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad852,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad855,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad857,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad858,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad859,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad862,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad874,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad875,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad877,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad878,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad879,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad884,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad889,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad890,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad891,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad911,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad921,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad923,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad925,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad941,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad953,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad954,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad985,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad987,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad989,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1315,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1318,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1329,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1330,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1341,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1342,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1361,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1377,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1378,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1382,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1393,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1396,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1397,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1405,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1410,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1426,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1801,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1803,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1813,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1815,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1827,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1830,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1833,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1834,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1835,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1842,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1844,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1846,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1854,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1862,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1865,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1870,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1876,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1886,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1890,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1923,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1955,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1987,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad1993,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2329,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2341,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2342,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2348,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2349,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2353,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2354,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2361,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2405,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2406,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2418,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2421,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2841,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2853,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2865,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2866,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2873,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2874,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2886,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad2919,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad3863,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad3913,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad4915,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad7121,?_⟩
  refine List.forall_mem_cons.mpr ⟨bad7217,?_⟩
  simp

theorem local_depth (w : ℕ) (b : w < 65536) (p : Possible (decode w)) :
    depth w = 0 := by
  suffices ∀ n w, w < 65536 → Possible (decode w) → depth w = n → n = 0 from this _ w b p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i u v e
    have k := descending i u
    simp only [decrease,e] at k
    split at k
    · assumption
    split at k
    · exact (reps_bad i (List.contains_iff_mem.mp k) v).elim
    have a := of_decide_eq_true k
    rw [next_eq _ _ u,jump_eq] at a
    have m := (Frame.possible (gen_ok n) v).normed
    have l := ih _ a.2 _ (encode_lt _) (by rw [decode_encode]; exact m) rfl
    exact (Nat.ne_of_gt a.1 l).elim

theorem Possible.allowed {S} (p : Possible S) : depth (encode S) = 0 :=
  local_depth _ (encode_lt _) (by rw [decode_encode]; exact p.normed)

end TomarPencil.Uniform.Sign
