import MathProofs.CompressedJump.Generate

/-! # Compressed generation for a specified quotient priority table -/
namespace CompressedJump.Scheduler
open Batch Priority

variable {α : Type*}

def budget (q : Nat) := 2 * ((4*q+10)*q)

def total (types : List α) (L : α → Nat) := (types.map L).sum

theorem total_eq (types : List α) (L : α → Nat) :
    total types L = (inflate L types).length := by
  induction types with
  | nil => rfl
  | cons x xs ih => simp [total,inflate] at ih ⊢

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (types : List α) (L h : α → Nat) (tie : α → α → Bool)

/-- The input contains q types, q counts, q offsets and q² bits.
Neither the literal word nor its factorization is an argument. -/
def generate : Code α :=
  emit types h tie (2*types.length) (total types L) (budget types.length)
    none (fun a => L a)

def Small (q N : Nat) (c : Code α) :=
  Narrow (2*q) c ∧ c.length ≤ budget q ∧ ∀ b ∈ c, b.2 ≤ N

theorem generate_eq (nd : types.Nodup) (all : ∀ a, a ∈ types) (sep : Separated (table h tie))
    (w : List α) (fit : Fits L w) (run : Run (table h tie) none (inventory w) w) :
    decode (generate types L h tie) = w ∧
    Small types.length (total types L) (generate types L h tie) := by
  have e : w.Perm (inflate L types) := by
    apply List.perm_iff_count.mpr
    intro a
    rw [fit.2,inflate_count,nd.count_of_mem (all a),Nat.one_mul]
  have sz := (List.nodup_dedup w).length_le_of_subset (fun a _ => all a)
  obtain ⟨c,eq,wide,lim⟩ := pack_run sep run _ sz
  by_cases zero : types.length = 0
  · have emp : w = [] := List.eq_nil_of_length_eq_zero (by
      rw [e.length_eq,← total_eq,List.eq_nil_of_length_eq_zero zero]; rfl)
    simp [generate,emp,zero,budget,emit,Small,Narrow]
  have out := emit_suffix types h tie (2*types.length) (total types L) all sep (by omega) run
    (by rw [total_eq,e.length_eq]) c wide (by rw [eq];exact ⟨[],rfl⟩) (budget types.length)
    (Nat.mul_le_mul_left _ (lim.trans (Nat.mul_le_mul_left _ sz)))
  have counts : (fun a => (L a : Int)) = inventory w := by
    funext a; simp [inventory,fit.2]
  unfold generate
  rw [counts]
  exact ⟨out.exact_word,out.width,out.size,out.exp⟩

end CompressedJump.Scheduler
