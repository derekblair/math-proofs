import MathProofs.DyadicRank.Resident

/-! Read the original tail first, as in Route.pack. For each entry
reserve two dictionary searches, one persistent write and one list
cell. A rejected entry causes no allocation. -/
namespace DyadicRank.Arena
open Route Heap
variable {n : ℕ} {h : Heap n} {c : Cell} {r : Row n}

def added (x : Fin n) (r : Row n) : Row n :=
  ⟨x::r.keys, (write r.seen x ()).1, r.cost+(height n+1)+(height n+1)+1+(height n+1)⟩

def grow (h : Heap n) (c : Cell) (x : Fin n) :=
  let u := set h c.2 x (0,0)
  let g := u.push (x.val,c.1)
  (g,(g.top,u.top))

theorem grow_spec (a : Good h) (b : Resident h c r) (x : Fin n) :
    let t := grow h c x
    Effect h t.1 (2*height n+2) ∧ Resident t.1 t.2 (added x r) := by
  let u := set h c.2 x (0,0)
  let g := u.push (x.val,c.1)
  have hz : h.fits (0,0) := ⟨Nat.zero_le _,Nat.zero_le _⟩
  have e : Effect h u (2*height n+1) := set_effect a _ _ hz
  have hf : u.fits (x.val,c.1) :=
    ⟨x.isLt.le.trans (Nat.le_add_right _ _),b.fits.1.trans e.le⟩
  have t := push_effect e.good hf
  have f := e.thenDo t
  refine ⟨f,⟨⟨le_rfl,t.le⟩,?_,fun y => ?_⟩⟩
  · change Chain g g.top (x::r.keys)
    rw [Chain]
    simp only [g, top_push, newest]
    exact ⟨by omega,trivial,b.keys.persist a f.toExtends b.fits.1⟩
  · change test g u.top y = member (added x r) y
    have he : test g u.top y = test u u.top y := by
      unfold test
      rw [addr_same e.good t.toExtends (le_refl u.top)]
    rw [he, show test u u.top y = _ from test_set a c.2 x y hz, b.seen]
    by_cases hy : y = x <;> simp [added,member,hy]

def rowFee (n : ℕ) := 4*height n+2

def takeKey (h : Heap n) (c : Cell) (x : Fin n) (ok : Bool) :=
  let t := if ok && !test h c.2 x then grow h c x else (h,c)
  (t.1.pay (2*height n),t.2)

theorem take_spec (a : Good h) (b : Resident h c r) (x : Fin n) (ok : Bool) :
    let t := takeKey h c x ok
    Effect h t.1 (rowFee n) ∧ Resident t.1 t.2 (insertKey x ok r) := by
  simp only [takeKey, b.seen, insertKey, member, fetch_cost, write_cost]
  split
  · obtain ⟨he,hr⟩ := grow_spec a b x
    have hf := pay_effect he.good (2*height n)
    refine ⟨(he.thenDo hf).weaken (by unfold rowFee; omega), ?_⟩
    exact hr.persist he.good hf.toExtends
  · have t := b.persist a (pay_ext h (2*height n))
    exact ⟨(pay_effect a _).weaken (by unfold rowFee; omega),⟨t.fits,t.keys,t.seen⟩⟩

/-- None accepts all keys, used when constructing the target mask. -/
def accept (h : Heap n) (t : Option ℕ) (x : Fin n) : Bool :=
  match t with
  | none => true
  | some p => test h p x

def writeRow (t : Option ℕ) : List (Fin n) → Heap n → Heap n × Cell
  | [], h => (h,(0,0))
  | x::xs, h =>
    let u := writeRow t xs h
    takeKey u.1 u.2 x (accept u.1 t x)

theorem row_spec (a : Good h) (t : Option ℕ) (ok : Fin n → Bool)
    (ht : ∀ g, Extends h g → ∀ x, accept g t x = ok x) (xs : List (Fin n)) :
    let u := writeRow t xs h
    Effect h u.1 (xs.length * rowFee n) ∧ Resident u.1 u.2 (pack ok xs) := by
  induction xs with
  | nil =>
    simp only [writeRow, List.length_nil, zero_mul, pack]
    exact ⟨Effect.id a,resident_empty h⟩
  | cons x xs ih =>
    obtain ⟨he,hb⟩ := ih
    have hr := take_spec he.good hb x (ok x)
    simp only [writeRow, ht _ he.toExtends, List.length_cons, Nat.succ_mul, pack]
    exact ⟨he.thenDo hr.1,hr.2⟩

end DyadicRank.Arena
