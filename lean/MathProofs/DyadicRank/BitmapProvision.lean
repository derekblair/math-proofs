import MathProofs.DyadicRank.BitmapFill
import MathProofs.DyadicRank.BitmapPlan
import MathProofs.DyadicRank.BitmapRates

/-! Convert a plan to five initialized arrays. Reject oversized
capacities before narrowing. The fee starts after plan arithmetic
and port validation, and assumes storage for each array. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Cache.Slots.Deferred (cursorWidth)
open Packed (Table headWidth dataWidth headBits vertex_fit)
variable {n : ℕ} {P : Plan}

abbrev Ports (n : ℕ) (P : Plan) :=
  P.H < 2^headWidth n ∧ P.A < 2^dataWidth n

def stock (n : ℕ) (P : Plan) : Table n × ℕ :=
  if h : 0 < n then
    let x : Fin n := ⟨0,h⟩
    let k := Packed.packHead (n := n) ((x,x),Arena.narrow _ 0)
    let l := fill k (headWidth n) (headBits n) P.H
    let r := fill x (dataWidth n) (cursorWidth n) P.A
    (⟨l.1,r.1⟩,l.2+r.2)
  else (⟨#[],#[]⟩,0)

def stockFee (n : ℕ) (P : Plan) :=
  if 0 < n then
    fillFee (headWidth n) (headBits n) P.H + fillFee (dataWidth n) (cursorWidth n) P.A
  else 0

theorem stock_spec (h : Ports n P) :
    (stock n P).1.headers.size = P.H ∧ (stock n P).1.images.size = P.A ∧
      (stock n P).2 = stockFee n P := by
  by_cases hn : 0 < n
  · let x : Fin n := ⟨0,hn⟩
    let k := Packed.packHead (n := n) ((x,x),Arena.narrow _ 0)
    have hl := fill_eq k (headWidth n) (headBits n) P.H h.1
    have hr := fill_eq x (dataWidth n) (cursorWidth n) P.A h.2
    dsimp only [k,x] at hl
    dsimp only [x] at hr
    simp [stock,stockFee,hn,hl,hr]
  · have hz : n = 0 := Nat.eq_zero_of_le_zero (le_of_not_gt hn)
    subst n
    have hh : P.H = 0 := by simpa [headWidth,cursorWidth] using h.1
    have hd : P.A = 0 := by simpa [dataWidth,cursorWidth] using h.2
    simp [stock,stockFee,hh,hd]

def setupFee (n : ℕ) (P : Plan) :=
  cursorWidth n + 1 + stockFee n P + fillFee (headWidth n) 1 P.H +
    fillFee (dataWidth n) 1 P.A + fillFee (cursorWidth P.slots) (ticketBits n) P.slots

def provision (n : ℕ) (P : Plan) : Option (Heap n × ℕ) :=
  if Ports n P then
    let a := stock n P
    let l := fill false (headWidth n) 1 P.H
    let r := fill false (dataWidth n) 1 P.A
    let t := fill (none : Option (Ticket n)) (cursorWidth P.slots) (ticketBits n) P.slots
    some (⟨a.1,l.1,r.1,t.1⟩,cursorWidth n + 1 + a.2 + l.2 + r.2 + t.2)
  else none

theorem provision_none (n : ℕ) (P : Plan) : provision n P = none ↔ ¬ Ports n P := by
  by_cases h : Ports n P <;> simp [provision,h]

theorem provision_spec (h : Ports n P) :
    ∃ a, provision n P = some (a,setupFee n P) ∧ Ready P a ∧
      ∀ i < P.slots, a.book[i]? = some none := by
  obtain ⟨hl,hr,hf⟩ := stock_spec h
  let b : Reservation.Banks n := ⟨(stock n P).1,hl.trans_lt h.1,hr.trans_lt h.2⟩
  refine ⟨init b P.slots,?_,⟨init_valid _ _,?_,?_,?_,?_⟩,?_⟩
  · simp only [provision,ite_eq_left h,fill_eq false _ 1 _ h.1,fill_eq false _ 1 _ h.2,
      fill_eq (none : Option (Ticket n)) _ (ticketBits n) _ (vertex_fit P.slots),
      init,b,hl,hr,hf,setupFee]
  · simp [init]
  · simp [init,b,hl]
  · simp [init,b,hr]
  · simp [init_slot]
  · intro i hi
    simp [init,Array.getElem?_replicate,hi]

theorem Ready.bits {a : Heap n} (h : Ready P a) :
    Bitmap.bits a = cursorWidth n*(5*P.H+P.A) + P.H + P.A + P.slots*ticketBits n := by
  simp only [Bitmap.bits,← h.valid.left,← h.valid.right,h.heads,h.data,h.slots,
    Packed.payloadBits,headBits,dataWidth]
  ring

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
