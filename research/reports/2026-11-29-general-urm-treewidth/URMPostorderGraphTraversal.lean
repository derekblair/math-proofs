import URMPostorderGraphAgenda

/-!
Resource induction for the depth-first stack. An input may have
unrelated waiting frames, a nonempty output and an earlier failure.
The only observation dropped from a successful tree is the number of
trials attached to each bag for accounting.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Traversal
open URMSeparator
open Agenda
open Frame (Stack Item item)
open Reply (ids)
variable {p S T n i j : Nat} {c : Context} {m : Memory} {x : Item}

/-- The output is a reversed stack of preorder frames. A fork writes
a nonleaf header, then its left subtree, then its right subtree. -/
inductive Written (p : Nat) : Bags → Stack → Stack → Prop where
  | leaf (U : List (BitVec p)) (o : Stack) :
      Written p (.bag (ids U) 0 .empty .empty) o (Frame.save false (item U) o)
  | fork (U : List (BitVec p)) (z : Nat) {l r : Bags} {o a b : Stack} :
      Written p l (Frame.save true (item U) o) a → Written p r a b →
      Written p (.bag (ids U) z l r) o b

def Complete (p : Nat) (m y : Memory) (t : Option Bags) :=
  y.wait = m.wait ∧ y.bad = (m.bad || t.isNone) ∧
    ∀ d, t = some d → Written p d m.out y.out

def Trip (p S T : Nat) (c : Context) (m : Memory) (x : Item) (n : Nat) (t : Option Bags) :=
  ∃ a y, a ≤ n*T ∧ y.size ≤ m.size+n*S ∧ Complete p m y t ∧
    Segment step (Fits (c.size+m.size+n*S+2)) (start c m x) a (.back c y)

def Enter (S T : Nat) (c : Context) (m : Memory) (x : Item) (o : Expand.Reply) :=
  ∃ a, a+S ≤ T ∧ Segment step (Fits (c.size+m.size+S+2)) (start c m x) a (exit c m x o)

theorem leaf {U : List (BitVec p)} (h : Enter S T c m (item U) .leaf)
    (room : (item U).size+1 ≤ S) (pos : 1 ≤ n) :
    Trip p S T c m (item U) n (Build.leaf (ids U)).2 := by
  obtain ⟨a,l,r⟩ := h
  have st := Nat.le_mul_of_pos_left T pos
  have ss := Nat.le_mul_of_pos_left S pos
  refine ⟨a,visit m false (item U),by omega,?_,?_,widen r (by omega)⟩
  · simp only [visit,Memory.size,Frame.length]; omega
  · refine ⟨rfl,by simp [visit,Build.leaf],?_⟩
    intro d e
    cases e; exact .leaf _ _

theorem failure (h : Enter S T c m x .failed) (pos : 1 ≤ n) :
    Trip p S T c m x n none := by
  obtain ⟨a,l,r⟩ := h
  have st := Nat.le_mul_of_pos_left T pos
  have ss := Nat.le_mul_of_pos_left S pos
  exact ⟨a,reject m,by omega,by simp [reject,Memory.size],
    ⟨rfl,by simp [reject],by intro _ e; contradiction⟩,widen r (by omega)⟩

private theorem combine (U : List (BitVec p)) (z : Nat) (w : Item) (l r : Build.Attempt)
    {a b : Memory}
    (left : Complete p (park (visit m true (item U)) w) (park a w) l.2)
    (right : Complete p a b r.2) (back : a.wait = m.wait) :
    Complete p m b (Build.merge (ids U) z l r).2 := by
  obtain ⟨_,badL,wl⟩ := left
  obtain ⟨wait,badR,wr⟩ := right
  simp only [park,visit] at badL wl
  refine ⟨wait.trans back,?_,?_⟩
  · rw [badR,badL]
    cases h : l.2 <;> cases g : r.2 <;> simp [Build.merge,h,g]
  · intro d e
    cases h : l.2 <;> cases g : r.2 <;> simp [Build.merge,h,g] at e
    subst d
    exact .fork U z (wl _ h) (wr _ g)

theorem fork (u : Children.Jobs p) (z : Nat) (l r : Build.Attempt)
    (enter : Enter S T c m x (.fork u.bank))
    (room : (item u.bag).size+(item (u.rb++u.ri)).size+2 ≤ S)
    (nodes : i+j+1 ≤ n)
    (left : ∀ a, Trip p S T c a (item (u.lb++u.li)) i l.2)
    (right : ∀ a, Trip p S T c a (item (u.rb++u.ri)) j r.2) :
    Trip p S T c m x n (Build.merge (ids u.bag) z l r).2 := by
  let w := item (u.rb++u.ri)
  let y := visit m true (item u.bag)
  let cap := c.size+m.size+n*S+2
  have sb : i*S+j*S+S ≤ n*S := by
    simpa only [Nat.succ_mul,Nat.add_mul] using Nat.mul_le_mul_right S nodes
  have tb : i*T+j*T+T ≤ n*T := by
    simpa only [Nat.succ_mul,Nat.add_mul] using Nat.mul_le_mul_right T nodes
  obtain ⟨a,la,entr⟩ := enter
  have eq : exit c m x (.fork u.bank) = start c (park y w) (item (u.lb++u.li)) := by
    simp only [exit,pending,Children.Jobs.bank,Children.file,Frame.take,List.append_nil]
    rfl
  rw [eq] at entr
  have ym : (park y w).size ≤ m.size+S := by
    simp only [park,y,visit,Memory.size,Frame.length,w]; omega
  obtain ⟨val,b,lb,sz,good,lr⟩ := left (park y w)
  let mid : Memory := ⟨m.wait,b.out,b.bad⟩
  have me : b = park mid w := by
    have := good.1
    exact congrArg (fun v => Memory.mk v b.out b.bad) this
  have msize : mid.size ≤ b.size := by
    have ew := congrArg Memory.wait me
    simp only [Memory.size,mid,ew,park,Frame.length]; omega
  obtain ⟨d,endMem,ld,sd,finish,rr⟩ := right mid
  rw [me] at lr good
  have pop := resume c mid w cap (by rw [← me]; unfold cap; omega)
  have go := widen (b := cap) entr (by unfold cap; omega)
  have lft := widen (b := cap) lr (by unfold cap; omega)
  have rgt := widen (b := cap) rr (by unfold cap; omega)
  have run := ((go.append lft).append pop).append rgt
  refine ⟨_,endMem,?_,by omega,combine u.bag z w l r good finish rfl,run⟩
  change (item u.bag).size+w.size+2 ≤ S at room
  omega

end URMBitRun.Graph.Traversal

#print axioms URMBitRun.Graph.Traversal.Written
#print axioms URMBitRun.Graph.Traversal.leaf
#print axioms URMBitRun.Graph.Traversal.failure
#print axioms URMBitRun.Graph.Traversal.fork
