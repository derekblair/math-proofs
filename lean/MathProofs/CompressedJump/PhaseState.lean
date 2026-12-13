import MathProofs.CompressedJump.Engine

/-! # A nonexhausting path followed by one final literal -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B u w v : List α}
    {x y z : α} {r : α → Int} {mode : Mode} {n : Nat}

structure Live (s : Data α) (A : List α) (r : α → Int) (x : α)
    (u : List α) (z : α) : Prop where
  ok : Correct s
  nd : A.Nodup
  size : 2 ≤ A.length
  prev : x ∈ A
  cap : ∀ a, r a ≤ s.L a
  left : Leaves A r u
  walk : Walk s.key.tie true A (some x) (value s r) (u ++ [z])
  lastOne : spend r u z = 1

def Done (s : Data α) (A : List α) (r : α → Int) (x : α) (mode : Mode)
    (u : List α) (z : α) (n : Nat) :=
  ∀ fuel, n ≤ fuel → decode (loop s A fuel r x mode) = u ++ [z]

theorem Done.mono {m} (d : Done s A r x mode u z n) (le : n ≤ m) :
    Done s A r x mode u z m := fun i h => d i (le.trans h)

theorem Live.pos (l : Live s A r x u z) (a) (m : a ∈ A) : 0 < r a := by
  have := l.left _ m
  unfold spend at this;omega

theorem Live.bound (l : Live s A r x u z) (a) (_ : a ∈ A) : r a ≤ s.N := by
  have := l.ok.limits a
  have := l.cap a
  omega

theorem value_spend (s : Data α) (r : α → Int) (w : List α) :
    value s (spend r w) = spend (value s r) w := by
  funext a; simp only [value,heightsAt,spend];omega

theorem Live.empty (l : Live s A r x [] z) (mode : Mode) : Done s A r x mode [] z 1 := by
  have one : r z = 1 := by simpa [spend] using l.lastOne
  have e := next_eq l.ok l.nd (show Pick s.key.tie A (some x) (value s r) z from l.walk.1)
  rintro (_ | fuel) le
  · omega
  simp [loop,e,one,copies]

theorem Live.pick (l : Live s A r x (y :: u) z) :
    Pick s.key.tie A (some x) (value s r) y := l.walk.1

theorem Live.tail (l : Live s A r x (y :: u) z) :
    Live s A (spend r [y]) y u z := by
  refine ⟨l.ok,l.nd,l.size,l.pick.1,fun a => ?_,?_,?_,?_⟩
  · have := l.cap a;unfold spend;omega
  · intro a ma;rw [← spend_append];exact l.left _ ma
  · rw [value_spend];exact l.walk.2
  · rw [← spend_append];exact l.lastOne

theorem Live.unroll (l : Live s A r x (y :: u) z) (mode : Mode) (fuel : Nat) :
    let m := step s A r x y mode
    decode (loop s A (fuel+1) r x mode) = copies m.base m.times ++
      decode (loop s A fuel (m.pay r) (m.exit x) m.mode) := by
  have e := next_eq l.ok l.nd l.pick
  have pos := l.tail.pos _ l.pick.1
  have ne : r y ≠ 1 := by rw [use_one,ite_eq_left rfl] at pos;omega
  simp only [loop,e,Option.getD_some,ite_eq_right ne,decode_cons]

theorem Live.literal (l : Live s A r x (y :: u) z) {b : Mode}
    (e : step s A r x y mode = .single y b)
    (tail : Done s A (spend r [y]) y b u z n) :
    Done s A r x mode (y :: u) z (n+1) := by
  rintro (_ | fuel) le
  · omega
  have eq : (Move.single y b).pay r = spend r [y] := by
    rw [Move.pay,debitBase_eq];funext a;simp [Move.single,shift,spend]
  rw [l.unroll,e,eq]
  change [y] ++ decode (loop s A fuel (spend r [y]) y b) = _
  rw [tail _ (by omega)];rfl

theorem Live.slowTail (l : Live s A r x u z) : Done s A r x .tail u z (u.length+1) := by
  induction u generalizing r x with
  | nil => exact l.empty _
  | cons a u ih =>
    exact l.literal (b := .tail) (by simp [step]) (ih l.tail)

theorem Live.peel (l : Live s A r x u z) (ne : w ≠ [])
    (walk : Walk s.key.tie true A (some x) (value s r) w) (safe : Leaves A r w) :
    ∃ v y, u = w ++ v ∧ last (some x) w = some y ∧ Live s A (spend r w) y v z := by
  induction w generalizing r x u with
  | nil => contradiction
  | cons b w ih =>
    rw [Walk] at walk
    have choose := next_eq l.ok l.nd walk.1
    cases u with
    | nil =>
      have same := next_eq l.ok l.nd (show Pick s.key.tie A (some x) (value s r) z from l.walk.1)
      have eq := Option.some.inj (choose.symm.trans same)
      subst b
      have one : r z = 1 := by simpa [spend] using l.lastOne
      have := safe z walk.1.1
      rw [spend,List.count_cons,one] at this
      simp at this;omega
    | cons a u =>
      have eq := Option.some.inj (choose.symm.trans (next_eq l.ok l.nd l.pick))
      subst b
      by_cases emp : w = []
      · subst w;exact ⟨u,a,rfl,rfl,l.tail⟩
      have sw : Leaves A (spend r [a]) w :=
        fun c mc => by rw [← spend_append];exact safe c mc
      obtain ⟨v,y,h,e,t⟩ := ih l.tail emp (by rw [value_spend];exact walk.2) sw
      refine ⟨v,y,by rw [h];rfl,e,?_⟩
      rw [show a :: w = [a] ++ w by rfl,spend_append];exact t

theorem walk_perm (p : Option α) {f : α → Int} {R : α → α → Prop}
    (h : Walk R true A p f u) (e : A.Perm B) : Walk R true B p f u := by
  induction u generalizing p f with
  | nil => trivial
  | cons a u ih =>
    rw [Walk] at h ⊢
    exact ⟨⟨e.subset h.1.1,h.1.2.1,fun _ m => h.1.2.2 _ (e.symm.subset m)⟩,ih _ h.2⟩

theorem Live.reindex (l : Live s A r x u z) (e : A.Perm B) : Live s B r x u z := by
  refine ⟨l.ok,e.nodup_iff.mp l.nd,e.length_eq ▸ l.size,e.subset l.prev,l.cap,
    fun a m => l.left _ (e.symm.subset m),?_,l.lastOne⟩
  exact walk_perm _ l.walk e

end CompressedJump.Scheduler.Fast
