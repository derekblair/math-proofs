import URMPostorderBagRegion

/-!
Assign each record to its first covering bag in preorder. Only the
endpoint projection is inspected. Original names, orientations, tags and
other payloads stay on the records, including repeated occurrences.
-/
namespace URMSeparator

inductive Shape (E : Type) where
  | nil
  | edge (e : E)
  | fork (l r : Shape E)

namespace Shape

variable {E : Type}

def rows : Shape E → List E
  | .nil => []
  | .edge e => [e]
  | .fork l r => l.rows ++ r.rows

def Trim : Shape E → Prop
  | .nil | .edge _ => True
  | .fork l r => l ≠ .nil ∧ r ≠ .nil ∧ l.Trim ∧ r.Trim

def branch : Shape E → Shape E → Shape E
  | .nil, r => r
  | l, .nil => l
  | l, r => .fork l r

theorem branch_rows (l r : Shape E) : (branch l r).rows = l.rows ++ r.rows := by
  cases l <;> cases r <;> simp [branch, rows]

theorem branch_trim {l r : Shape E} (hl : l.Trim) (hr : r.Trim) : (branch l r).Trim := by
  cases l <;> cases r <;> simp_all [branch, Trim]

def chain : List E → Shape E
  | [] => .nil
  | x :: xs => branch (.edge x) (chain xs)

theorem chain_rows (xs : List E) : (chain xs).rows = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [chain,branch_rows,ih]; rfl

theorem chain_trim (xs : List E) : (chain xs).Trim := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact branch_trim (l := .edge x) trivial ih

def here (f : E → Nat × Nat) (s : List Nat) (e : E) :=
  decide ((f e).1 ∈ s ∧ (f e).2 ∈ s)

def covered (f : E → Nat × Nat) : Bags → E → Bool
  | .empty, _ => false
  | .bag s _ l r, e => here f s e || covered f l e || covered f r e

theorem covered_iff (f : E → Nat × Nat) (d : Bags) (e : E) :
    covered f d e = true ↔ d.covers (f e).1 (f e).2 := by
  induction d with
  | empty => simp [covered,Tree.covers]
  | bag s z l r il ir => simp [covered,Tree.covers,here,il,ir,or_assoc]

/-- A well-covered file leaves no records at an empty tree. The fallback
still preserves the file even if the input decomposition is invalid. -/
def assign (f : E → Nat × Nat) : Bags → List E → Shape E
  | .empty, es => chain es
  | .bag s _ l r, es =>
    let rest := es.filter fun e => !here f s e
    branch (chain (es.filter (here f s)))
      (branch (assign f l (rest.filter (covered f l)))
        (assign f r (rest.filter fun e => !covered f l e)))

theorem assign_trim (f : E → Nat × Nat) (d : Bags) (es : List E) :
    (assign f d es).Trim := by
  induction d generalizing es with
  | empty => exact chain_trim _
  | bag s z l r il ir =>
    exact branch_trim (chain_trim _) (branch_trim (il _) (ir _))

theorem assign_rows (f : E → Nat × Nat) (d : Bags) (es : List E) :
    (assign f d es).rows.Perm es := by
  induction d generalizing es with
  | empty => rw [assign,chain_rows]
  | bag s z l r il ir =>
    rw [assign]
    rw [branch_rows,branch_rows,chain_rows]
    exact ((List.Perm.refl _).append
      (((il _).append (ir _)).trans (List.filter_append_perm (covered f l) _))).trans
        (List.filter_append_perm (here f s) _)

def verts (f : E → Nat × Nat) (q : Shape E) :=
  q.rows.flatMap fun e => [(f e).1,(f e).2]

theorem branch_verts (f : E → Nat × Nat) (l r : Shape E) :
    (branch l r).verts f = l.verts f ++ r.verts f := by
  rw [verts,branch_rows,List.flatMap_append]
  rfl

private theorem verts_sub {f : E → Nat × Nat} {q : Shape E} {s : List Nat}
    (h : ∀ e ∈ q.rows, (f e).1 ∈ s ∧ (f e).2 ∈ s) : q.verts f ⊆ s := by
  intro x hx
  obtain ⟨e,m,a⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp a with rfl|a
  · exact (h e m).1
  · exact List.mem_singleton.mp a ▸ (h e m).2

def distinct : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let ys := distinct xs
    if x ∈ ys then ys else x :: ys

theorem distinct_nodup (xs : List Nat) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›,ih⟩

theorem distinct_mem {x : Nat} {xs : List Nat} : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i m
      rw [List.mem_cons,← ih]
      exact ⟨.inr, fun a => a.elim (fun e => e ▸ m) id⟩
    · rw [List.mem_cons,ih,List.mem_cons]

/-- Distinct names incident in two or more of the three regions. -/
def junction (out a b : List Nat) :=
  distinct ((a ++ b).filter fun x => decide (x ∈ out ∨ x ∈ a ∧ x ∈ b))

theorem junction_mem {out a b : List Nat} {x : Nat} :
    x ∈ junction out a b ↔ (x ∈ a ∨ x ∈ b) ∧ (x ∈ out ∨ x ∈ a ∧ x ∈ b) := by
  simp only [junction,distinct_mem,List.mem_filter,List.mem_append,decide_eq_true_eq]

def capacity (f : E → Nat × Nat) : List Nat → Shape E → Nat
  | _, .nil => 0
  | _, .edge e => (distinct [(f e).1,(f e).2]).length
  | out, .fork l r => max (junction out (l.verts f) (r.verts f)).length
      (max (capacity f (out ++ r.verts f) l) (capacity f (out ++ l.verts f) r))

def width (f : E → Nat × Nat) (q : Shape E) := capacity f [] q - 1

variable {f : E → Nat × Nat} {l r q : Shape E} {out s : List Nat} {k : Nat}

theorem fork_verts (f : E → Nat × Nat) (l r : Shape E) :
    (fork l r).verts f = l.verts f ++ r.verts f := by
  rw [verts,rows,List.flatMap_append]
  rfl

/-- When every endpoint is in one bag, every junction and leaf fits. -/
theorem capacity_small (sub : q.verts f ⊆ s) (out : List Nat) :
    capacity f out q ≤ s.length := by
  induction q generalizing out with
  | nil => exact Nat.zero_le _
  | edge e =>
    exact (distinct_nodup _).length_le_of_subset (fun _ m => sub (distinct_mem.mp m))
  | fork a b ia ib =>
    rw [fork_verts] at sub
    rw [capacity]
    refine Nat.max_le.mpr ⟨(distinct_nodup _).length_le_of_subset ?_, Nat.max_le.mpr
      ⟨ia (fun _ m => sub (List.mem_append_left _ m)) _,
       ib (fun _ m => sub (List.mem_append_right _ m)) _⟩⟩
    intro x hx
    exact sub (List.mem_append.mpr (junction_mem.mp hx).1)

private theorem branch_bound
    (j : (junction out (l.verts f) (r.verts f)).length ≤ k)
    (a : capacity f (out ++ r.verts f) l ≤ k)
    (b : capacity f (out ++ l.verts f) r ≤ k) :
    capacity f out (branch l r) ≤ k := by
  have h : capacity f out (fork l r) ≤ k := Nat.max_le.mpr ⟨j,Nat.max_le.mpr ⟨a,b⟩⟩
  have nil : (Shape.nil : Shape E).verts f = [] := rfl
  cases l <;> cases r <;> first | exact h | simpa only [branch,nil,List.append_nil] using a
                                         | simpa only [branch,nil,List.append_nil] using b

/-- Any exterior incidence that meets this piece must do so via s. -/
private def Fits (f : E → Nat × Nat) (s : List Nat) (k : Nat) (q : Shape E) : Prop :=
  ∀ out : List Nat, (∀ x ∈ out, x ∈ q.verts f → x ∈ s) → capacity f out q ≤ k

private theorem Fits.branch (size : s.length ≤ k) (a : Fits f s k l) (b : Fits f s k r)
    (cross : ∀ x ∈ l.verts f, x ∈ r.verts f → x ∈ s) :
    Fits f s k (branch l r) := by
  intro out via
  rw [branch_verts] at via
  apply branch_bound
  · refine Nat.le_trans ((distinct_nodup _).length_le_of_subset ?_) size
    intro x hx
    obtain ⟨either,ho|⟨hl,hr⟩⟩ := junction_mem.mp hx
    · exact via x ho (List.mem_append.mpr either)
    · exact cross x hl hr
  · apply a
    intro x hx hl
    rcases List.mem_append.mp hx with ho|hr
    · exact via x ho (List.mem_append_left _ hl)
    · exact cross x hl hr
  · apply b
    intro x hx hr
    rcases List.mem_append.mp hx with ho|hl
    · exact via x ho (List.mem_append_right _ hr)
    · exact cross x hl hr

private theorem Fits.parent {d other : Bags} (a : Fits f d.root k q)
    (link : Tree.link s d other) (sub : q.verts f ⊆ d.verts) : Fits f s k q := by
  intro out via
  apply a
  intro x hx v
  exact (link x (sub v) (.inl (via x hx v))).2

private theorem assigned_sub {d : Bags} {es : List E}
    (cov : ∀ e ∈ es, d.covers (f e).1 (f e).2) :
    (assign f d es).verts f ⊆ d.verts :=
  verts_sub (fun e m => (cov e ((assign_rows f d es).mem_iff.mp m)).ends)

private theorem assign_fits {d : Bags} {es : List E} (g : d.Good k)
    (cov : ∀ e ∈ es, d.covers (f e).1 (f e).2) :
    Fits f d.root k (assign f d es) := by
  induction d generalizing es with
  | empty =>
    have miss : es = [] := by
      cases es with
      | nil => rfl
      | cons e es => exact False.elim (cov e List.mem_cons_self)
    subst es
    exact fun _ _ => Nat.zero_le _
  | bag s z a b ia ib =>
    obtain ⟨size,ga,gb,la,lb⟩ := g
    let hereRows := es.filter (here f s)
    let rest := es.filter fun e => !here f s e
    let xs := rest.filter (covered f a)
    let ys := rest.filter fun e => !covered f a e
    have localSub : (chain hereRows).verts f ⊆ s := by
      apply verts_sub
      rw [chain_rows]
      exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have ca : ∀ e ∈ xs, a.covers (f e).1 (f e).2 :=
      fun e m => (covered_iff f a e).mp (List.mem_filter.mp m).2
    have cb : ∀ e ∈ ys, b.covers (f e).1 (f e).2 := by
      intro e m
      obtain ⟨n,missA⟩ := List.mem_filter.mp m
      obtain ⟨h,missS⟩ := List.mem_filter.mp n
      rcases cov e h with hs|ha|hb
      · simp [here,hs] at missS
      · simp [(covered_iff f a e).mpr ha] at missA
      · exact hb
    have sa := assigned_sub ca
    have sb := assigned_sub cb
    have join := Fits.branch size ((ia ga ca).parent la sa) ((ib gb cb).parent lb sb)
      (fun x hl hr => (la x (sa hl) (.inr (sb hr))).1)
    have home : Fits f s k (chain hereRows) :=
      fun out _ => Nat.le_trans (capacity_small localSub out) size
    exact Fits.branch size home join (fun _ h _ => localSub h)

theorem assign_capacity {d : Bags} (g : d.Good k) (es : List E)
    (cov : ∀ e ∈ es, d.covers (f e).1 (f e).2)
    (cut : ∀ x ∈ out, x ∈ d.verts → x ∈ d.root) :
    capacity f out (assign f d es) ≤ k :=
  assign_fits g cov out (fun x h m => cut x h (assigned_sub cov m))

/-- A bag witness with at most k names per bag yields a grouping of
width at most k-1, including empty files in the natural width convention. -/
theorem of_witness {adj : Adj} {U : List Nat} {d : Bags}
    (h : Tree.Witness adj U k d) (f : E → Nat × Nat) (es : List E)
    (edges : ∀ e ∈ es, (f e).1 ∈ U ∧ (f e).2 ∈ U ∧ adj (f e).1 (f e).2 = true) :
    (assign f d es).Trim ∧ (assign f d es).rows.Perm es ∧ (assign f d es).width f ≤ k - 1 := by
  refine ⟨assign_trim _ _ _,assign_rows _ _ _,Nat.sub_le_sub_right ?_ _⟩
  apply assign_capacity h.good es
  · intro e he
    obtain ⟨x,y,a⟩ := edges e he
    exact h.edges _ x _ y a
  · simp

end Shape
end URMSeparator

#print axioms URMSeparator.Shape.assign
#print axioms URMSeparator.Shape.covered_iff
#print axioms URMSeparator.Shape.assign_trim
#print axioms URMSeparator.Shape.assign_rows
#print axioms URMSeparator.Shape.distinct_nodup
#print axioms URMSeparator.Shape.junction_mem
#print axioms URMSeparator.Shape.capacity_small
#print axioms URMSeparator.Shape.assign_capacity
#print axioms URMSeparator.Shape.of_witness
