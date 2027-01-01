import URMPostorderGraphSlots

/-!
A numbered nice tree carrying the original records. Legal is a
derivation in the direction of evaluation, although the slots are
allocated top down. Its indices are the active name-to-slot map, bag,
subtree support and edge occurrences in left-to-right order.
-/
namespace URMSeparator.Slots

inductive Tree (t : Nat) (E : Type) where
  | leaf
  | add (x : Nat) (i : Fin (t+1)) (d : Tree t E)
  | drop (x : Nat) (i : Fin (t+1)) (d : Tree t E)
  | edge (e : E) (i j : Fin (t+1)) (d : Tree t E)
  | join (l r : Tree t E)

variable {E : Type} {t : Nat}

def Tree.nodes : Tree t E → Nat
  | .leaf => 1
  | .add _ _ d | .drop _ _ d | .edge _ _ _ d => d.nodes+1
  | .join l r => l.nodes+r.nodes+1

/-- A join shares one slot assignment. Name freshness refers to the
entire child support. The change rule only changes unused map entries.
This is occurrence semantics, including when records repeat. -/
inductive Legal (f : E → Nat × Nat) :
    Tree t E → Map t → Region → Region → List E → Prop where
  | leaf (r : Map t) : Legal f .leaf r (mem []) (mem []) []
  | add {d r b v es} (x : Nat) (fresh : ¬v x)
      (safe : Injects r (fun y => y = x ∨ b y)) (ok : Legal f d r b v es) :
      Legal f (.add x (r x) d) r (fun y => y = x ∨ b y) (fun y => y = x ∨ v y) es
  | drop {d r b v es} (x : Nat) (hit : b x) (ok : Legal f d r b v es) :
      Legal f (.drop x (r x) d) r (fun y => b y ∧ y ≠ x) v es
  | edge {d r b v es} (e : E) (a : b (f e).1) (c : b (f e).2) (ok : Legal f d r b v es) :
      Legal f (.edge e (r (f e).1) (r (f e).2) d) r b v (es ++ [e])
  | join {l q r b v u xs ys} (cross : ∀ x, v x → u x → b x)
      (left : Legal f l r b v xs) (right : Legal f q r b u ys) :
      Legal f (.join l q) r b (fun x => v x ∨ u x) (xs ++ ys)
  | change {d r s b v es} (eq : ∀ x, b x → r x = s x) (ok : Legal f d r b v es) :
      Legal f d s b v es

variable {f : E → Nat × Nat} {d : Tree t E} {r : Map t} {b v : Region} {es : List E}

/-- The active names of every derivable subtree have distinct slots. -/
theorem Legal.injects (h : Legal f d r b v es) : Injects r b := by
  induction h with
  | leaf => intro x hx; simp [mem] at hx
  | add _ _ safe _ _ => exact safe
  | drop _ _ _ ih => exact fun x a y c => ih x a.1 y c.1
  | edge _ _ _ _ ih => exact ih
  | join _ _ _ ih _ => exact ih
  | change eq _ ih =>
    intro x hx y hy e
    exact ih x hx y hy ((eq x hx).trans (e.trans (eq y hy).symm))

def adds (r : Map t) (xs : List Nat) (d : Tree t E) :=
  xs.foldr (fun x u => Tree.add x (r x) u) d

def drops (r : Map t) (xs : List Nat) (d : Tree t E) :=
  xs.foldr (fun x u => Tree.drop x (r x) u) d

theorem adds_nodes (r : Map t) (xs : List Nat) (d : Tree t E) :
    (adds r xs d).nodes = d.nodes + xs.length := by
  unfold adds
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,Tree.nodes,ih,List.length_cons]; omega

theorem drops_nodes (r : Map t) (xs : List Nat) (d : Tree t E) :
    (drops r xs d).nodes = d.nodes + xs.length := by
  unfold drops
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,Tree.nodes,ih,List.length_cons]; omega

theorem adds_ok (ok : Legal f d r b v es) {xs : List Nat} (nd : xs.Nodup)
    (fresh : ∀ x ∈ xs, ¬ v x) (safe : Injects r (fun y => y ∈ xs ∨ b y)) :
    Legal f (adds r xs d) r (fun y => y ∈ xs ∨ b y) (fun y => y ∈ xs ∨ v y) es := by
  induction xs with
  | nil => simpa [adds] using ok
  | cons x xs ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    have sub (y) (a : y ∈ xs ∨ b y) : y ∈ x::xs ∨ b y := a.imp_left (List.mem_cons_of_mem _)
    have child := ih nd' (fun y hy => fresh y (List.mem_cons_of_mem _ hy))
      (fun u hu w hw => safe u (sub u hu) w (sub w hw))
    simp only [List.mem_cons,or_assoc] at safe ⊢
    exact .add x (fun h => h.elim miss (fresh x List.mem_cons_self)) safe child

theorem drops_ok (ok : Legal f d r b v es) {xs : List Nat} (nd : xs.Nodup)
    (live : ∀ x ∈ xs, b x) :
    Legal f (drops r xs d) r (fun y => b y ∧ y ∉ xs) v es := by
  induction xs with
  | nil => simpa [drops] using ok
  | cons x xs ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    have child := ih nd' (fun y hy => live y (List.mem_cons_of_mem _ hy))
    have eq : (fun y => b y ∧ y ∉ x::xs) = (fun y => (b y ∧ y ∉ xs) ∧ y ≠ x) := by
      funext y; simp only [List.mem_cons,not_or]; apply propext; grind
    rw [eq]
    exact .drop x ⟨live x List.mem_cons_self,miss⟩ child

def raise (r : Map t) (j used : List Nat) (d : Tree t E) :=
  adds r (j.filter fun x => decide (x ∉ used)) d

def lower (r : Map t) (j out : List Nat) (d : Tree t E) :=
  drops r (j.filter fun x => decide (x ∉ out)) d

theorem raise_ok {j used : List Nat} (nd : j.Nodup) (inj : Injects r (mem j))
    (ok : Legal f d r (fun x => x ∈ j ∧ x ∈ used) (mem used) es) :
    Legal f (raise r j used d) r (mem j) (fun y => y ∈ j ∨ y ∈ used) es := by
  let xs := j.filter fun x => decide (x ∉ used)
  have hit (x : Nat) : x ∈ xs ↔ x ∈ j ∧ x ∉ used := by simp [xs]
  have bag : (fun x => x ∈ xs ∨ (x ∈ j ∧ x ∈ used)) = mem j := by
    funext x; apply propext; rw [hit,mem]; grind
  have all : (fun x => x ∈ xs ∨ mem used x) = (fun x => x ∈ j ∨ x ∈ used) := by
    funext x; apply propext; rw [hit,mem]; grind
  have h := adds_ok ok (xs := xs) (nd.filter _) (fun x hx => ((hit x).mp hx).2)
    (by rw [bag]; exact inj)
  rw [bag,all] at h
  exact h

theorem lower_ok {j out : List Nat} (nd : j.Nodup) (ok : Legal f d r (mem j) v es) :
    Legal f (lower r j out d) r (fun x => x ∈ j ∧ x ∈ out) v es := by
  let xs := j.filter fun x => decide (x ∉ out)
  have eq : (fun y => mem j y ∧ y ∉ xs) = (fun y => y ∈ j ∧ y ∈ out) := by
    funext x; apply propext
    simp only [mem,xs,List.mem_filter,decide_eq_true_eq]; grind
  rw [← eq]
  exact drops_ok ok (nd.filter _) (fun _ h => (List.mem_filter.mp h).1)

end URMSeparator.Slots

#print axioms URMSeparator.Slots.Legal.injects
#print axioms URMSeparator.Slots.adds_nodes
#print axioms URMSeparator.Slots.drops_nodes
#print axioms URMSeparator.Slots.raise_ok
#print axioms URMSeparator.Slots.lower_ok
