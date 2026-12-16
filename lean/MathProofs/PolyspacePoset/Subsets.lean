import MathProofs.PolyspacePoset.IdealCode

/-! A depth-first subset cursor. Each level shares one continuation.
The first traversal excludes the current label. Only a core member
causes a second traversal, bracketed by a set and a reset. -/
namespace PolyspacePoset.Store
open Machine Finset

variable {n q l cap : ℕ} {p : Machine.Matrix n} {Q L : Finset (Point p)}
  {m : Memory} {β : Type} {v : β}

def Active (m : Memory) (l : ℕ) (L : Finset (Point p)) :=
  ∀ x : Point p, m (l+x.index.val) = true ↔ x ∈ L

theorem active_iff : Active m l L ↔ Holds m l (flags L) := by
  constructor
  · intro h i hi
    rw [flags_length] at hi
    simpa [flags,plane] using Bool.eq_iff_iff.mpr
      (show m (l+i) = true ↔ decide ((Point.mk ⟨i,hi⟩ : Point p) ∈ L) = true by
        rw [decide_eq_true_eq]; exact h ⟨⟨i,hi⟩⟩)
  · exact fun h x => flag_at h x.index

def mark (m : Memory) (l : ℕ) (x : Point p) := store m (l+x.index.val)

theorem Active.up (h : Active m l L) (x : Point p) :
    Active (mark m l x true) l (insert x L) := by
  intro y
  by_cases e : y = x
  · subst y; simp [mark,store]
  · have ne : y.index.val ≠ x.index.val := fun he => e (congrArg Point.mk (Fin.ext he))
    simp [mark,store,ne,h y,e]

theorem Active.down {x : Point p} (h : Active m l (insert x L)) (fresh : x ∉ L) :
    Active (mark m l x false) l L := by
  intro y
  by_cases e : y = x
  · subst y; simp [mark,store,fresh]
  · have ne : y.index.val ≠ x.index.val := fun he => e (congrArg Point.mk (Fin.ext he))
    simpa [mark,store,ne,e] using h y

def cursorStep (q l i : ℕ) (body : Code) :=
  Code.seq body (.branch (q+i)
    (.seq (.set (l+i) (.lit true)) (.seq body (.set (l+i) (.lit false)))) .done)

def cursorCode (q l : ℕ) (leaf : Code) : List (Point p) → Code
  | [] => leaf
  | x::xs => cursorStep q l x.index.val (cursorCode q l leaf xs)

structure Cursor (Q : Finset (Point p)) (q l cap : ℕ) (P : β → Memory → Prop) : Prop where
  core : ∀ {v m}, P v m → Active m q Q
  keep : ∀ {v m}, P v m → ∀ (x : Point p) z, P v (mark m l x z)
  read : q+n ≤ cap
  write : l+n ≤ cap

def layer (Q : Finset (Point p)) (ys : List (Point p)) :=
  ys.filter fun x => decide (x ∈ Q)

def billed (cost : Finset (Point p) → ℕ) (ys : List (Point p)) (L : Finset (Point p)) :=
  scan (fun X z => z+cost X) ys L 0

theorem billed_add (cost : Finset (Point p) → ℕ) (ys : List (Point p))
    (L : Finset (Point p)) (z : ℕ) :
    scan (fun X b => b+cost X) ys L z = z + billed cost ys L := by
  unfold billed
  induction ys generalizing L z with
  | nil => simp [scan]
  | cons x ys ih =>
    rw [scan,scan,ih (insert x L),ih L z,ih (insert x L) (scan (fun X b => b+cost X) ys L 0)]
    exact Nat.add_assoc ..

def cursorFee (Q : Finset (Point p)) (ys : List (Point p)) :=
  3*ys.length * 2^(layer Q ys).length

variable {P : β → Memory → Prop} {leaf : Code}

theorem cursor_ok (c : Cursor Q q l cap P)
    (step : Finset (Point p) → β → β) (cost : Finset (Point p) → ℕ)
    (body : ∀ {L v m}, L ⊆ Q → Active m l L → P v m →
      let r := run leaf m
      Active r.mem l L ∧ P (step L v) r.mem ∧ r.ticks ≤ cost L ∧ r.top ≤ cap)
    (ys : List (Point p)) (nd : ys.Nodup) (dis : Disjoint ys.toFinset L)
    (sub : L ⊆ Q) (a : Active m l L) (z : P v m) :
    let r := run (cursorCode q l leaf ys) m
    Active r.mem l L ∧ P (scan step (layer Q ys) L v) r.mem ∧
    r.ticks ≤ billed cost (layer Q ys) L + cursorFee Q ys ∧ r.top ≤ cap := by
  induction ys generalizing m L v with
  | nil =>
    obtain ⟨u,w,h,g⟩ := body sub a z
    exact ⟨u,w,by simpa [layer,billed,scan,cursorFee,cursorCode] using h,g⟩
  | cons x ys ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,disjoint_insert_left] at dis
    obtain ⟨u,w,h,g⟩ := ih nd dis.2 sub a z
    let t := cursorCode q l leaf ys
    let r := run t m
    have rs : q+x.index.val+1 ≤ cap := by have := c.read; omega
    have ws : l+x.index.val+1 ≤ cap := by have := c.write; omega
    have e := c.core w x
    have pos : 0 < 2^(layer Q ys).length := by positivity
    by_cases hx : x ∈ Q
    · have d : Disjoint ys.toFinset (insert x L) :=
        disjoint_insert_right.mpr ⟨by simpa using fresh,dis.2⟩
      obtain ⟨i,j,k,f⟩ := ih nd d (insert_subset hx sub) (u.up x) (c.keep w x true)
      have eq : layer Q (x::ys) = x::layer Q ys := by simp [layer,hx]
      have price : billed cost (x::layer Q ys) L =
          billed cost (layer Q ys) L + billed cost (layer Q ys) (insert x L) :=
        billed_add cost (layer Q ys) (insert x L) _
      have count : cursorFee Q (x::ys) = 2*cursorFee Q ys + 6*2^(layer Q ys).length := by
        rw [cursorFee,cursorFee,eq,List.length_cons,List.length_cons,pow_succ]
        ring
      rw [cursorCode,cursorStep,eq,count,price,scan]
      simp only [run,e.mpr hx,ite_true,Gate.read,Gate.high]
      refine ⟨i.down dis.1,c.keep j x false,?_,?_⟩
      · unfold mark at k
        omega
      · unfold mark at f
        omega
    · have eq : layer Q (x::ys) = layer Q ys := by simp [layer,hx]
      have count : cursorFee Q (x::ys) = cursorFee Q ys + 3*2^(layer Q ys).length := by
        rw [cursorFee,cursorFee,eq,List.length_cons]
        ring
      rw [cursorCode,cursorStep,eq,count]
      simp only [run,mt e.mp hx,Bool.false_eq_true,ite_false]
      exact ⟨u,w,by omega,by omega⟩

theorem cursor_cost (p : Machine.Matrix n) (Q : Finset (Point p))
    (cost : Finset (Point p) → ℕ) :
    billed cost (layer Q (numbered p)) ∅ + cursorFee Q (numbered p) =
      (∑ L ∈ Q.powerset, cost L) + 3*n*2^Q.card := by
  have e : (layer Q (numbered p)).toFinset = Q := by
    ext x
    have h := List.mem_toFinset.mp (numbered_all p x)
    simp [layer,h]
  have nd : (layer Q (numbered p)).Nodup := (numbered_nodup p).filter (fun x => decide (x ∈ Q))
  have l : (layer Q (numbered p)).length = Q.card := by
    rw [← List.toFinset_card_of_nodup nd,e]
  have a := scan_sum (Q := Q) (fun X b => b+cost X) id cost (fun _ _ _ => rfl)
    (layer Q (numbered p)) nd (by rw [e]) ∅ (empty_subset _) 0
  simp only [id_eq,e,empty_union,zero_add] at a
  rw [billed,a,cursorFee,l,← List.toFinset_card_of_nodup (numbered_nodup p),numbered_card]

end PolyspacePoset.Store
