import MathProofs.HasseJump.BagLeafTraceSwitch

/-! # Coding the compact directory and testing graph rows and outgoing labels -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Slack Finset

abbrev Priced := Mask × ℕ
abbrev Label := ℕ × Mask
abbrev Item := (Priced × Mask) × (Pin × Pin) × Label
abbrev Data := (Arcs × Mask) × (Mask × Mask) × (Mask × ℕ) × List Switch

variable {n : ℕ} {c : Config n} {s t : Target n} {v x y : Cell n}

def alphabet (c : Config n) := (Edit.heads c).dedup

def priced (c : Config n) (B : Area n) : Priced := (names B,c.price (B ∩ c.outgoing))

def label (c : Config n) (h : Head n) : Label :=
  (tag (alphabet c) (some h),names (mask h))

def item (c : Config n) (s t : Target n) (v : Cell n) : Item :=
  ((priced c v.bag,names v.seen),(pin s v.fst,pin t v.snd),label c v.out)

def data (c : Config n) : Data :=
  ((arcs c.graph,names c.localBag),(names c.first,names c.second),
    (names c.outgoing,c.cap),dictionary c (alphabet c))

structure Listed (c : Config n) (s t : Target n) (v : Cell n) : Prop where
  fst : v.fst ∈ slots s
  snd : v.snd ∈ slots t
  out : v.out ∈ alphabet c
  fit : v.bag.card + load v.fst + load v.snd ≤ c.cap
  face : mask v.out = v.bag ∩ c.outgoing

theorem listed (m : v ∈ Edit.compact c s t) : Listed c s t v := by
  obtain ⟨k,ok⟩ := List.mem_filter.mp m
  obtain ⟨_,fit,face⟩ := of_decide_eq_true ok
  obtain ⟨_,_,u⟩ := List.mem_flatMap.mp k
  obtain ⟨_,_,w⟩ := List.mem_flatMap.mp u
  obtain ⟨_,a,l⟩ := List.mem_flatMap.mp w
  obtain ⟨_,b,r⟩ := List.mem_flatMap.mp l
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp r
  exact ⟨a,b,h,fit,face⟩

def equal (q : Item × Item) :=
  let u := q.1
  let v := q.2
  agree u.1.1.1 v.1.1.1 && (agree u.1.2 v.1.2 &&
    (decide (u.2.1.1.1.1 = v.2.1.1.1.1) && (decide (u.2.1.2.1.1 = v.2.1.2.1.1) &&
      decide (u.2.2.1 = v.2.2.1))))

theorem equal_iff (m : Listed c s t v) (w : Cell n) :
    equal (item c s t v,item c s t w) = true ↔ v = w := by
  simp only [equal,item,priced,label,Bool.and_eq_true,decide_eq_true_eq,
    (lists_names v.bag).agree (lists_names w.bag),(lists_names v.seen).agree (lists_names w.seen),
    code_eq m.fst,code_eq m.snd,tag,List.idxOf_inj (alt_mem m.out),Option.some.injEq]
  cases v
  cases w
  rw [Cell.mk.injEq]

def graph (d : Data) (u x y : Item) :=
  let B := u.1.1.1
  sub B d.1.2 && (agree u.1.2 (B ++ (x.1.2 ++ y.1.2)) &&
    (permits d.1.1 d.1.2 B x.1.1.1 x.1.2 && (permits d.1.1 d.1.2 B y.1.1.1 y.1.2 &&
      sub (both x.1.2 y.1.2) B)))

theorem graph_iff (c : Config n) (s t : Target n) (v x y : Cell n) :
    graph (data c) (item c s t v) (item c s t x) (item c s t y) = true ↔ graphOK c v x y := by
  simp only [graph,data,item,priced,graphOK,Bool.and_eq_true,permits_eq,
    (lists_names v.bag).sub (lists_names c.localBag),(lists_names v.seen).agree
      ((lists_names v.bag).append ((lists_names x.seen).append (lists_names y.seen))),
    ((lists_names x.seen).both (lists_names y.seen)).sub (lists_names v.bag)]

def fits (K : ℕ) (u : Item) :=
  decide (u.1.1.1.length + u.2.1.1.1.2.1 + u.2.1.2.1.2.1 ≤ K)

theorem fits_iff (K : ℕ) (c : Config n) (s t : Target n) (v : Cell n) :
    fits K (item c s t v) = true ↔ v.bag.card + load v.fst + load v.snd ≤ K := by
  simp only [fits,item,priced,names_length,pin_load,decide_eq_true_eq]

def select (B S : Mask) (x : Item) := bif isActive B S x.1.2 then x.2.2.1 else 0

theorem select_eq (c : Config n) (s t : Target n) (B S : Area n) (x : Cell n) :
    select (names B) (names S) (item c s t x) = tag (alphabet c) (keep B S x) := by
  simp only [select,item,label,active_eq,keep]
  cases active B S x <;> simp [tag_none]

theorem keep_mem (B S : Area n) (m : x ∈ Edit.compact c s t ∨ x = blank) :
    keep B S x ∈ alternatives (alphabet c) := by
  rcases m with m | rfl
  · unfold keep
    split
    · exact alt_mem (listed m).out
    exact List.mem_cons_self
  have e : keep B S (blank : Cell n) = none := by simp [keep,active,blank]
  rw [e]
  exact List.mem_cons_self

def outgoing (d : Data) (u x y : Item) :=
  let i := charge u.1.1.2 d.2.2.1.2 u.2.1.1.1.2.1 u.2.1.2.1.2.1 u.1.1.1 u.2.2.2
  hit d.2.2.2 u.2.2.1 i (select u.1.1.1 d.2.2.1.1 x) (select u.1.1.1 d.2.2.1.1 y)

theorem outgoing_iff (m : Listed c s t v) (l : x ∈ Edit.compact c s t ∨ x = blank)
    (r : y ∈ Edit.compact c s t ∨ y = blank) :
    outgoing (data c) (item c s t v) (item c s t x) (item c s t y) = true ↔
      v.out = output c v x y := by
  have a : amountOut c v ∈ amounts c v.out := by
    rw [amounts,m.face]
    exact (rounded_spec (S := c.outgoing) _ m.fit).2.1
  change hit (dictionary c (alphabet c)) (tag (alphabet c) (some v.out))
    (charge (c.price (v.bag ∩ c.outgoing)) c.cap (pin s v.fst).1.2.1 (pin t v.snd).1.2.1
      (names v.bag) (names (mask v.out)))
    (select (names v.bag) (names c.outgoing) (item c s t x))
    (select (names v.bag) (names c.outgoing) (item c s t y)) = true ↔ _
  rw [pin_load,pin_load,charge_eq c v m.face,select_eq,select_eq,hit_iff]
  exact (entry_mem m.out (keep_mem _ _ l) (keep_mem _ _ r) a).trans (by rw [m.face,output])

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
