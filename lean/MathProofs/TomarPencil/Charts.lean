import MathProofs.TomarPencil.TapeSound
import MathProofs.TomarPencil.FourTypes

/-! Match the rows of a board to numbered chart rows, one direction at a
time. Their masks all use a single key. -/
namespace TomarPencil
open ExactCover

abbrev Book := List (List Tape × Entry)

namespace Book

def valid (c : List Tape × Entry) := Tape.checks c.1 c.2.choices

def verify (ts : List (List Tape)) (es : List Entry) : Bool :=
  (ts.length == es.length) && (ts.zip es).all valid

structure Good (cs : Book) (es : List Entry) : Prop where
  entries : cs.map Prod.snd = es
  all : ∀ c ∈ cs, valid c = true

theorem of_verified {ts : List (List Tape)} {es : List Entry} (h : verify ts es = true) :
    Good (ts.zip es) es := by
  rw [verify,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨List.map_snd_zip (le_of_eq h.1.symm),List.all_eq_true.mp h.2⟩

theorem Good.append {a b : Book} {e f : List Entry} (h : Good a e) (k : Good b f) :
    Good (a ++ b) (e ++ f) := by
  refine ⟨by rw [List.map_append,h.entries,k.entries],?_⟩
  intro c hc
  exact (List.mem_append.mp hc).elim (h.all c) (k.all c)

end Book

variable {P L : Type*} [DecidableEq P] [DecidableEq L]

namespace Board
variable (B : Board P L) (key : ℕ → L × L)

def Fits (i : Fin 4) (D : Tape) : Prop :=
  ∃ f : ℕ → Object P L, (∀ p < 54, f p ∈ B.objects i) ∧
    D.Ready f (fun R => mask key R 243) (B.poolRows i) (B.objects i) D.flags

def FitsAll : List Tape → List (Fin 4) → Prop
  | [], [] => True
  | t::ts, i::is => i ∉ is ∧ B.Fits key i t ∧ FitsAll ts is
  | _, _ => False

theorem listed_of_fits (choose : Fin 4 → Pivot (Object P L))
    {ts : List Tape} {dirs : List (Fin 4)} {rs : List (List ℕ)}
    (h : B.FitsAll key ts dirs) (v : Tape.checks ts rs = true) :
    B.Listed key choose rs dirs := by
  induction ts generalizing dirs rs with
  | nil =>
    cases rs <;> cases dirs <;> simp [Tape.checks,FitsAll,Listed] at *
  | cons t ts ih =>
    cases dirs with
    | nil => contradiction
    | cons i is =>
      cases rs with
      | nil => contradiction
      | cons r rs =>
        rw [Tape.checks,Bool.and_eq_true] at v
        rw [FitsAll] at h
        obtain ⟨f,e,a⟩ := h.2.1
        exact ⟨h.1,Tape.inclusion v.1 a e (choose i),ih h.2.2 v.2⟩

end Board

/-- A chart assignment only needs to account for each single admissible
row of the board. There is no assumption on solutions of exact covers. -/
def RowCensus (P L : Type*) [DecidableEq P] [DecidableEq L] (cs : Book) : Prop :=
  ∀ t ∈ Tiles.remaining, ∀ B : Board P L, B.Sieved → B.HasType t →
    ∃ c ∈ cs, ∃ key dirs, B.FitsAll key c.1 dirs

theorem four_of_rows {cs : Book} {es : List Entry} (good : Book.Good cs es)
    (h : RowCensus P L cs) : FourCensus P L es := by
  intro t ht B s k
  obtain ⟨c,hc,key,dirs,l⟩ := h t ht B s k
  refine ⟨c.2,by rw [← good.entries]; exact List.mem_map_of_mem hc,key,
    fun _ _ a => ⟨a.choose,a.choose_spec⟩,dirs,?_⟩
  exact B.listed_of_fits key _ l (good.all c hc)

end TomarPencil
