import URMPostorderGraphNice

/-!
The top-down vacancy rule. A forget restores its name in the least
slot not occupied on the parent bag. Prove this for the actual order
of the drop chain, even when the inherited names are interleaved
with fresh names in the junction list.
-/
namespace URMSeparator.Slots

variable {t : Nat} {E : Type} {r : Map t} {j out : List Nat}

def Minimum (b : Region) (r : Map t) (i : Fin (t+1)) :=
  (∀ x, b x → r x ≠ i) ∧ ∀ k : Fin (t+1), k.val < i.val → ∃ x, b x ∧ r x = k

theorem least {seen : List Nat} (room : seen.length < t+1) :
    Minimum (mem seen) r (fresh (seen.map r)) := by
  have miss := fresh_ok (used := seen.map r) (by simpa using room)
  refine ⟨fun x hx eq => miss (List.mem_map.mpr ⟨x,hx,eq⟩),?_⟩
  intro k lt
  unfold fresh at lt
  cases e : (List.finRange (t+1)).find? (fun i => decide (i ∉ seen.map r)) with
  | none =>
    rw [e] at lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | some i =>
    rw [e] at lt
    obtain ⟨_,n,h,eq,all⟩ := List.find?_eq_some_iff_getElem.mp e
    have same : n = i.val := by rw [← eq,List.getElem_finRange]; rfl
    have smaller := all k.val (show k.val < n by rw [same]; exact lt)
    rw [List.getElem_finRange] at smaller
    have hit : k ∈ seen.map r := by
      change (!decide (k ∉ seen.map r)) = true at smaller
      simpa using smaller
    exact List.mem_map.mp hit

def restore (r : Map t) (x : Nat) (i : Fin (t+1)) : Map t :=
  fun y => if y = x then i else r y

def Wired (f : E → Nat × Nat) : Tree t E → Region → Map t → Prop
  | .leaf, _, _ => True
  | .add x i d, b, r => i = r x ∧ Wired f d (fun y => b y ∧ y ≠ x) r
  | .drop x i d, b, r => Minimum b r i ∧ Wired f d (fun y => y = x ∨ b y) (restore r x i)
  | .edge e i k d, b, r => i = r (f e).1 ∧ k = r (f e).2 ∧ Wired f d b r
  | .join l q, b, r => Wired f l b r ∧ Wired f q b r

variable {f : E → Nat × Nat} {d : Tree t E}

private theorem keep (todo seen : List Nat) (r : Map t) (x : Nat) (h : x ∈ seen) :
    fill todo seen r x = r x := by
  induction todo generalizing seen r with
  | nil => rfl
  | cons y ys ih =>
    rw [fill]
    split
    · exact ih _ _ h
    · rename_i miss
      rw [ih _ _ (List.mem_cons_of_mem _ h)]
      simp [install,show x ≠ y from fun e => miss (e ▸ h)]

private theorem chain {todo seen : List Nat}
    (nd : todo.Nodup) (ns : seen.Nodup) (sub : todo ⊆ j) (incl : seen ⊆ j)
    (room : j.length ≤ t+1) (same : ∀ x ∈ todo, x ∈ seen ↔ x ∈ out)
    (inner : Wired f d (mem (todo ++ seen)) (fill todo seen r)) :
    Wired f (drops (fill todo seen r) (todo.filter fun x => decide (x ∉ out)) d)
      (mem seen) r := by
  induction todo generalizing seen r with
  | nil => exact inner
  | cons x xs ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    have tail : xs ⊆ j := fun _ h => sub (List.mem_cons_of_mem _ h)
    have a := same x List.mem_cons_self
    have b (y) (hy : y ∈ xs) := same y (List.mem_cons_of_mem _ hy)
    by_cases hx : x ∈ seen
    · have eq : mem (x::xs ++ seen) = mem (xs ++ seen) := by
        funext y; apply propext
        simp only [mem,List.mem_append,List.mem_cons]; grind
      rw [eq,fill,ite_eq_left hx] at inner
      rw [fill,ite_eq_left hx,List.filter_cons,ite_eq_right (by simp [a.mp hx])]
      exact ih nd' ns tail incl b inner
    · have eq : mem (x::xs ++ seen) = mem (xs ++ x::seen) := by
        funext y; apply propext
        simp only [mem,List.mem_append,List.mem_cons]; grind
      rw [eq,fill,ite_eq_right hx] at inner
      have nds := List.nodup_cons.mpr ⟨hx,ns⟩
      have sub' : x::seen ⊆ j := List.cons_subset.mpr ⟨sub List.mem_cons_self,incl⟩
      have short := Nat.le_trans (nds.length_le_of_subset sub') room
      have next := ih nd' nds tail sub' (by
        intro y hy
        rw [List.mem_cons,or_iff_right (show y ≠ x from fun e => absent (e ▸ hy)),b y hy]) inner
      have e : fill xs (x::seen) (install r seen x) x = fresh (seen.map r) := by
        rw [keep _ _ _ _ List.mem_cons_self]; simp [install]
      rw [fill,ite_eq_right hx,List.filter_cons,ite_eq_left (by simp [← a,hx]),drops,List.foldr_cons,
        Wired,e]
      refine ⟨least short,?_⟩
      rw [show (fun y => y = x ∨ mem seen y) = mem (x::seen) by funext y; simp [mem]]
      exact next

theorem lower_wired (nd : j.Nodup) (room : j.length ≤ t+1)
    (inner : Wired f d (mem j) (assign j out r)) :
    Wired f (lower (assign j out r) j out d) (fun x => x ∈ j ∧ x ∈ out) r := by
  let kept := j.filter fun x => decide (x ∈ out)
  have a : (fun x => x ∈ j ∧ x ∈ out) = mem kept := by funext x; simp [kept,mem]
  have b : mem (j ++ kept) = mem j := by funext x; simp [mem,kept]; grind
  rw [a]
  exact chain nd (nd.filter _) (fun _ h => h) (fun _ h => (List.mem_filter.mp h).1)
    room (by intro x hx; simp [hx]) (by rw [b]; exact inner)

end URMSeparator.Slots

#print axioms URMSeparator.Slots.least
#print axioms URMSeparator.Slots.lower_wired
