import MathProofs.CompressedJump.AuditStages

/-! # Integer sizes during preprocessing and scoring -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

variable [PartialOrder α] [DecidableEq α] [DecidableLT α] (types : List α) (L : α → Nat)

def partialHeights (xs : List α) :=
  Scheduler.fill 0 (fun a t => upperMax (fun b => if a < b then t b + L b else 0) types) xs

/-- Even an intermediate table, before its dependencies are complete,
is safe. The bound applies to all partial key orders. -/
theorem partial_bound {h : α → Nat}
    (above : ∀ a b, a < b → h b + L b ≤ h a) (xs : List α) :
    ∀ a, partialHeights types L xs a ≤ h a := by
  induction xs with
  | nil => exact fun _ => Nat.zero_le _
  | cons a xs ih =>
    intro y
    unfold partialHeights
    rw [Scheduler.fill]
    dsimp only
    split
    · next e =>
      subst y
      apply upperMax_le.mpr
      intro b _
      split
      · next lt => exact (Nat.add_le_add_right (ih b) _).trans (above a b lt)
      · exact Nat.zero_le _
    · exact ih _

structure TableRange (N : Nat) : Prop where
  q : types.length ≤ N
  final : ∀ a, heights types L a + L a ≤ N
  writes : ∀ xs a, partialHeights types L xs a + L a ≤ N
  keys : ∀ a, aboveCount types a ≤ N
  ordinals : ∀ a b, heights types L b - heights types L a ≤ N
  candidates : ∀ a b c,
    depth (heights types L)
      (nextIn L (label a (heights types L b - heights types L a)) c) ≤ N + N

variable [DecidableLE α]

theorem table_range (nd : types.Nodup) (all : ∀ a, a ∈ types) (pos : ∀ a, 0 < L a) :
    TableRange types L (total types L) := by
  obtain ⟨q,final⟩ := input_bounds types nd all L pos
  obtain ⟨u,e,ok⟩ := legal_order types
  let w := inflate L u
  have count : ∀ a, w.count a = L a := by
    intro a;rw [show w = inflate L u from rfl,inflate_count,e.count_eq,
      nd.count_of_mem (all a),Nat.one_mul]
  have full (a) : a ∈ w := List.count_pos_iff.mp (by rw [count];exact pos _)
  obtain ⟨h,o⟩ := exists_offsets w (inflate_legal L ok)
  have off : Offsets L h w := by rwa [show (fun a => w.count a) = L from funext count] at o
  have above (a b) (lt : a < b) : heights types L b + L b ≤ heights types L a := by
    rw [heights_eq types all L h full off]
    exact off.above a (full _) b (full _) lt
  refine ⟨q,final,fun xs a => (Nat.add_le_add_right (partial_bound types L above xs a) _).trans
    (final a),fun _ => (List.length_filter_le ..).trans q,?_,?_⟩
  · intro a b;have := final b;omega
  · intro a b c
    have := final c
    have := final b
    simp only [depth,nextIn,letter,label,ofLex_toLex,OrderDual.ofDual_toDual]
    have := final a
    by_cases eq : c = a <;> simp only [eq,↓reduceIte] <;> omega

omit [DecidableEq α] [DecidableLT α] in
theorem score_ranges {c : Code α} {N : Nat} (le : (decode c).length ≤ N)
    (p : Option α) :
    scan p c ≤ N ∧ ∀ b w n d, c = b ++ (w,n+1) :: d → ∀ x,
      score x w + n * score (last x w) w + scan (last x w) d ≤ N := by
  refine ⟨by rw [scan_eq];exact (score_le_length ..).trans le,?_⟩
  rintro b w n d rfl x
  rw [decode_append,List.length_append] at le
  change scan x ((w,n+1) :: d) ≤ N
  rw [scan_eq]
  exact (score_le_length _ (decode ((w,n+1) :: d))).trans (Nat.le_trans (Nat.le_add_left ..) le)

end CompressedJump.Scheduler.Fast.RAM
