import URMPostorderGraphNice
import URMPostorderBagShape

/-!
Compile an edge grouping to numbered nice operations. At a fork the
two recursive calls start with one common assignment on the junction.
At a leaf the payload stays attached to its own two slot numbers.
-/
namespace URMSeparator.Slots
open Shape

variable {E : Type} {t : Nat} (f : E → Nat × Nat)

def build : List Nat → Map t → Shape E → Tree t E
  | _, _, .nil => .leaf
  | out, r, .edge e =>
    let j := distinct [(f e).1,(f e).2]
    let s := assign j out r
    lower s j out (.edge e (s (f e).1) (s (f e).2) (adds s j .leaf))
  | out, r, .fork a b =>
    let j := junction out (a.verts f) (b.verts f)
    let s := assign j out r
    let l := build (out ++ b.verts f) s a
    let u := build (out ++ a.verts f) s b
    lower s j out (.join (raise s j (a.verts f) l) (raise s j (b.verts f) u))

def cut (inside out : List Nat) : Region := fun x => x ∈ inside ∧ x ∈ out

private theorem junction_cut (a b out : List Nat) :
    cut (junction out a b) out = cut (a ++ b) out := by
  funext x; apply propext
  simp only [cut,junction_mem,List.mem_append]
  grind

private theorem left_cut (a b out : List Nat) :
    cut a (out ++ b) = (fun x => x ∈ junction out a b ∧ x ∈ a) := by
  funext x; apply propext
  simp only [cut,junction_mem,List.mem_append]
  grind

private theorem right_cut (a b out : List Nat) :
    cut b (out ++ a) = (fun x => x ∈ junction out a b ∧ x ∈ b) := by
  funext x; apply propext
  simp only [cut,junction_mem,List.mem_append]
  grind

private theorem leaf_ok (e : E) (out : List Nat) (r : Map t)
    (room : capacity f out (.edge e) ≤ t+1)
    (ok : Injects r (cut ((Shape.edge e).verts f) out)) :
    Legal f (build f out r (.edge e)) r (cut ((Shape.edge e).verts f) out)
      (mem ((Shape.edge e).verts f)) [e] := by
  let j := distinct [(f e).1,(f e).2]
  have nd : j.Nodup := distinct_nodup _
  have same : mem ((Shape.edge e).verts f) = mem j := by
    funext x; apply propext; exact distinct_mem.symm
  have bag : cut ((Shape.edge e).verts f) out = cut j out := by
    funext x; apply propext; exact and_congr_left' distinct_mem.symm
  rw [bag] at ok
  obtain ⟨inj,keep⟩ := assign_ok nd room ok
  let s := assign j out r
  have init : Legal f (adds s j .leaf) s (mem j) (mem j) [] := by
    have eq : (fun y => y ∈ j ∨ mem [] y) = mem j := by funext y; simp [mem]
    have a := adds_ok (Legal.leaf (f := f) s) nd (by simp [mem]) (by rw [eq]; exact inj)
    rw [eq] at a
    exact a
  have both := Legal.edge e (show mem j (f e).1 from distinct_mem.mpr (by simp))
    (show mem j (f e).2 from distinct_mem.mpr (by simp)) init
  rw [bag,same,build]
  exact .change (fun x hx => keep x hx.1 hx.2) (lower_ok nd both)

/-- The incoming assignment matters only on names incident on both
sides of the boundary. The returned root uses precisely those names. -/
theorem build_ok (q : Shape E) (out : List Nat) (r : Map t)
    (room : capacity f out q ≤ t+1) (ok : Injects r (cut (q.verts f) out)) :
    Legal f (build f out r q) r (cut (q.verts f) out) (mem (q.verts f)) q.rows := by
  induction q generalizing out r with
  | nil =>
    have eq : cut [] out = mem [] := by funext x; simp [cut,mem]
    change Legal f .leaf r (cut [] out) (mem []) []
    rw [eq]; exact .leaf r
  | edge e => exact leaf_ok f e out r room ok
  | fork a b ia ib =>
    let j := junction out (a.verts f) (b.verts f)
    let s := assign j out r
    have nd : j.Nodup := distinct_nodup _
    rw [fork_verts,← junction_cut] at ok
    rw [capacity] at room
    obtain ⟨size,sub⟩ := Nat.max_le.mp room
    obtain ⟨ra,rb⟩ := Nat.max_le.mp sub
    obtain ⟨inj,keep⟩ := assign_ok nd size ok
    have l := ia (out ++ b.verts f) s ra (by
      rw [left_cut]; exact fun x hx y hy => inj x hx.1 y hy.1)
    have u := ib (out ++ a.verts f) s rb (by
      rw [right_cut]; exact fun x hx y hy => inj x hx.1 y hy.1)
    rw [left_cut] at l
    rw [right_cut] at u
    have join := Legal.join (fun x hx hy => hx.elim id (fun ha => hy.elim id
      (fun hb => junction_mem.mpr ⟨.inl ha,.inr ⟨ha,hb⟩⟩)))
      (raise_ok nd inj l) (raise_ok nd inj u)
    have support : (fun x => (x ∈ j ∨ x ∈ a.verts f) ∨ (x ∈ j ∨ x ∈ b.verts f)) =
        mem (a.verts f ++ b.verts f) := by
      funext x; apply propext
      simp only [j,junction_mem,mem,List.mem_append]
      grind
    rw [support] at join
    rw [fork_verts,← junction_cut,build,rows]
    exact .change (fun x hx => keep x hx.1 hx.2) (lower_ok nd join)

def number (q : Shape E) := build f [] (fun _ => (0 : Fin (q.width f + 1))) q

theorem number_ok (q : Shape E) :
    Legal f (number f q) (fun _ => 0) (mem []) (mem (q.verts f)) q.rows := by
  have eq : cut (q.verts f) [] = mem [] := by funext x; simp [cut,mem]
  have room : capacity f [] q ≤ q.width f + 1 := by unfold width; omega
  have ok := build_ok f q [] (fun _ => 0) room
    (by rw [eq]; intro x h; simp [mem] at h)
  rw [eq] at ok
  exact ok

end URMSeparator.Slots

#print axioms URMSeparator.Slots.build
#print axioms URMSeparator.Slots.build_ok
#print axioms URMSeparator.Slots.number_ok
