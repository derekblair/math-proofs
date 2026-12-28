import URMDirectSettlementHeads

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker.Template
open Returns (Head putBit putPair)
variable {b : ℕ}

/-- Seven free sides on entry. The plain output starts empty. -/
structure FreeSides where
  archive : List Bool
  pile : List Bool
  rows : List Bool
  keys : List Bool
  items : List Bool
  acts : List Bool
  plain : List Bool

def FreeSides.size (f : FreeSides) :=
  f.archive.length + f.pile.length + f.rows.length + f.keys.length +
    f.items.length + f.acts.length + f.plain.length

def leg (mode : Mode) (src dst : Head) (n : ℕ) (r : Transfer)
    (a d : List Bool) (idle limit : ℕ) :=
  (∃ i, drive mode i src dst n = some ⟨⟨[],a⟩,⟨r.out,d⟩,r.cost⟩) ∧
    ∀ j, pairExtent (pauseTransfer mode j src dst) + idle ≤ limit

/-- Each leg sees the actual free sides from previous legs, including
the archive destination at the second marked turn. Count the other
five heads, retaining all stale bits of each exhausted source. -/
def fiveLegs (a : Archive) (z : Bank) (f : FreeSides) :=
  let k := sealMarks z.rows z.keys z.cost
  let u := sealMarks z.items z.acts k.cost
  let r := turn true k.out a.bits u.cost
  let s := turn true u.out r.out r.cost
  let t := turn false z.pile [false] (s.cost+2)
  let limit := settleCells a z + f.size
  let arch := a.bits.length + f.archive.length
  let pile := z.pile.length + f.pile.length
  ∃ ka kd ua ud ra rd sa sd ta td : List Bool,
    leg .unary ⟨z.rows,f.rows⟩ (putPair true false ⟨z.keys,f.keys⟩) (z.cost+4) k ka kd
      (arch+pile+z.items.length+f.items.length+z.acts.length+f.acts.length+f.plain.length) limit ∧
    leg .unary ⟨z.items,f.items⟩ (putPair true false ⟨z.acts,f.acts⟩) (k.cost+4) u ua ud
      (arch+pile+ka.length+k.out.length+kd.length+f.plain.length) limit ∧
    leg .marked ⟨k.out,kd⟩ ⟨a.bits,f.archive⟩ u.cost r ra rd
      (pile+ka.length+ua.length+u.out.length+ud.length+f.plain.length) limit ∧
    leg .marked ⟨u.out,ud⟩ ⟨r.out,rd⟩ r.cost s sa sd
      (pile+ka.length+ua.length+ra.length+f.plain.length) limit ∧
    leg .plain ⟨z.pile,f.pile⟩ (putBit false ⟨[],f.plain⟩) (s.cost+2) t ta td
      (ka.length+ua.length+ra.length+sa.length+s.out.length+sd.length) limit

def allSpent (a : Archive) (z : Bank) :=
  let k := sealMarks z.rows z.keys z.cost
  let u := sealMarks z.items z.acts k.cost
  let r := turn true k.out a.bits u.cost
  let s := turn true u.out r.out r.cost
  let t := turn false z.pile [false] (s.cost+2)
  k.rest = [] ∧ u.rest = [] ∧ r.rest = [] ∧ s.rest = [] ∧ t.rest = []

theorem five_legs (a : Archive) (z : Bank) (f : FreeSides)
    (heads : settlementHeads a z) (empty : allSpent a z) : fiveLegs a z f := by
  obtain ⟨hk,hu,hr,hs,ht⟩ := heads
  obtain ⟨xk,xu,xr,xs,xt⟩ := empty
  obtain ⟨ik,ka,kd,ek,lk,bk,pk⟩ := hk f.rows f.keys.tail.tail
  obtain ⟨iu,ua,ud,eu,lu,bu,pu⟩ := hu f.items f.acts.tail.tail
  obtain ⟨ir,ra,rd,er,lr,br,pr⟩ := hr kd f.archive
  obtain ⟨isec,sa,sd,es,ls,bs,ps⟩ := hs ud rd
  obtain ⟨iend,ta,td,et,_lt,_bt,pt⟩ := ht f.pile f.plain.tail
  rw [xk] at ek
  rw [xu] at eu
  rw [xr] at er
  rw [xs] at es
  rw [xt] at et
  refine ⟨ka,kd,ua,ud,ra,rd,sa,sd,ta,td,⟨⟨ik,ek⟩,?_⟩,⟨⟨iu,eu⟩,?_⟩,
    ⟨⟨ir,er⟩,?_⟩,⟨⟨isec,es⟩,?_⟩,⟨⟨iend,et⟩,?_⟩⟩
  all_goals intro j
  · have h := pk j
    simp only [FreeSides.size,putPair,putBit,List.length_tail] at h ⊢
    omega
  · have h := pu j
    simp only [FreeSides.size,putPair,putBit,List.length_tail] at h bk ⊢
    omega
  · have h := pr j
    simp only [FreeSides.size,List.length_tail] at bk bu ⊢
    omega
  · have h := ps j
    simp only [FreeSides.size,List.length_tail] at bk bu ⊢
    omega
  · have h := pt j
    simp only [FreeSides.size,putBit,List.length_tail] at h bk bu ⊢
    omega

theorem settlement_chain {α : Type} {p : Codec α} {xs : List (State b)} {ys : List α}
    {step : Bank → Bank} (fits : Acts p xs ys step) (a : Archive) (f : FreeSides) :
    fiveLegs a (step fresh) f := by
  apply five_legs a _ f (settle_heads fits a)
  obtain ⟨c,eq,_⟩ := fits fresh
  simp only [eq,allSpent,painted,fresh,ones_stop,seal_body,turn_marked,turn_plain]
    <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.five_legs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settlement_chain
