import MathProofs.DyadicRank.MomentWireRecover

/-! Sample the seed before writing any output. The signed words
can then overwrite exactly the same cells, starting at address zero. -/
noncomputable section
namespace DyadicRank.MomentWire
open Arena (Word)
open Cache.Slots.Deferred.Direct (outputBits)
open Sieve.Pinned
variable {b m : ℕ}

def seedBits (n M p : ℕ) :=
  let B := WordSieve.bound n M p
  primeWidth B * Radix.requests B

def answerBits (n M p : ℕ) := (2+p)*n*(outputBits n M p+1)
def port (n M p : ℕ) := max (seedBits n M p) (answerBits n M p)

def seed (n M p : ℕ) (s : Cells) : InitialBank (WordSieve.bound n M p) × ℕ :=
  let a := sample (seedBits n M p) s
  ((fetch (seedBits n M p) a.1).1,a.2)

structure Result (b : ℕ) where
  data : Array (Word b)
  tape : Cells
  cost : ℕ

def flush (m : ℕ) (a : Array (Word b)) (t : Cells) : Result b :=
  let w := stamp (dump (word b) a) t
  let r := sample (m*b) w.1
  ⟨(load (word b) m r.1).1,w.1,w.2+r.2⟩

theorem flush_eq {a : Array (Word b)} {t : Cells} (ha : a.size = m)
    (ht : m*b ≤ t.length) :
    let y := flush m a t
    y.data = a ∧ y.tape = dump (word b) a ++ t.drop (m*b) ∧
      y.tape.length = t.length ∧ y.cost = 6*(m*b) := by
  subst m
  have he : (dump (word b) a).length = a.size*b := dump_size _ _
  have h := he.trans_le ht
  have hr := sample_image (dump (word b) a) (t.drop (a.size*b))
  rw [he] at hr
  have hl := load_dump (word b) a []
  rw [List.append_nil] at hl
  refine ⟨?_,?_,stamp_length _ _ h,?_⟩
  · simp only [flush,stamp_eq _ _ h,he,hr,hl]
  · simp only [flush,stamp_eq _ _ h,he]
  · simp only [flush,stamp_eq _ _ h,he,hr]
    omega

def serve {n p : ℕ} (K L M : ℕ) (f : MomentSingle.Expr n p) (w : Rows n p)
    (s t : Cells) : Result (outputBits n M p+1) :=
  let z := seed n M p t
  let a := staged K L M f w s z.1
  let y := flush ((2+p)*n) a.1 t
  {y with cost := a.2 + (z.2+y.cost)}

end DyadicRank.MomentWire
