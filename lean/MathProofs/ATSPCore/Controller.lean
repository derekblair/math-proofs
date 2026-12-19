import MathProofs.ATSPCore.Schedule
import MathProofs.ATSPCore.Ports

/-! Use the same circuit at every node. The vertices are visited
in a fixed order `o`, independent of the prices. No list of subproblems
is constructed. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] {b : ℕ} {X : Type}

def drop (s : Mask V) (v : V) : Mask V := fun u => if u = v then false else s u

omit [Fintype V] in
lemma drop_vector (S : Finset V) (v : V) : drop (vector S) v = vector (S.erase v) := by
  funext u
  by_cases h : u = v <;> simp [drop,vector,h]

/-- The labels of a mask in the scan order `o`. -/
def population (o : Emit.Order V) (B : Mask V) := (o.items.filter B).length

lemma population_vector (o : Emit.Order V) (B : Finset V) :
    population o (vector B) = B.card := by
  have eq : (o.items.filter (vector B)).toFinset = B := by
    ext v
    simp [vector,o.full v]
  exact (List.toFinset_card_of_nodup (o.nodup.filter (vector B))).symm.trans
    (congrArg Finset.card eq)

def checkMask (s : Mask V) := marked s univ.toList

lemma check_vector (B : Finset V) :
    (checkMask (vector B)).value = true ↔ B ≠ ∅ := by
  rw [checkMask,(marked_exact ..).1,← nonempty_iff_ne_empty]
  simp [vector,Finset.Nonempty]

def failure (V : Type) : Run (Option (Mask V)) := ⟨none,1,1⟩

/-- Copy the current mask. Run the oracle and retain just its output
mask. Reduce it to one bit and test that bit. On failure of the clean
test keep a unary scan cursor and the return tag. On success copy out
the retained labels and the success tag. -/
def node (c : Net (X ⊕ V) V) (x : X → Bool) (s : Mask V)
    (next : Mask V → Run (Option (Mask V))) :=
  let n := Fintype.card V
  Run.pre n n ((fire c (Sum.elim x s)).seq n fun B =>
    (checkMask B).seq 1 fun bad =>
      if bad then Run.pre 1 (n+1) (next B)
      else ⟨some s,n+2,n+1⟩)

/-- Depth-first search below the retained set `s`, scanning the labels in the order `o`. -/
def traverse (o : Emit.Order V) (c : Net (X ⊕ V) V) (x : X → Bool) :
    ℕ → Mask V → Run (Option (Mask V))
  | 0, s => node c x s (fun _ => failure V)
  | m+1, s => node c x s (fun B =>
      scan B (fun v => traverse o c x m (drop s v)) o.items)

variable {c : Net (X ⊕ V) V} {x : X → Bool} {bad : Finset V → Finset V}

/-- The engine returns the obstruction `bad` of every retained set. Any search
below is charged by the obstruction count alone. -/
def Serves (c : Net (X ⊕ V) V) (x : X → Bool) (bad : Finset V → Finset V) : Prop :=
  ∀ S, c.run (Sum.elim x (vector S)) = vector (bad S)

variable (x) in
/-- One node follows the obstruction: it reports the retained set when the
obstruction is empty and otherwise continues below the obstruction. -/
lemma node_value (h : Serves c x bad) (S : Finset V)
    (next : Mask V → Run (Option (Mask V))) :
    (node c x (vector S) next).value =
      if bad S = ∅ then some (vector S) else (next (vector (bad S))).value := by
  have eq := h S
  rw [node,fire_exact]
  by_cases e : bad S = ∅ <;> simp [Run.seq,Run.pre,eq,check_vector,e]

def localTicks (n g : ℕ) := g+8*n+12
def live (n g m : ℕ) := g+(m+1)*(4*n+10)
def time (n g L m : ℕ) := (m+1)*(L+2)^m*localTicks n g

lemma node_bill (x : X → Bool) (s : Mask V)
    (next : Mask V → Run (Option (Mask V))) {g t u : ℕ}
    {c : Net (X ⊕ V) V}
    (hg : c.ops.length ≤ g)
    (h : let z := next (c.run (Sum.elim x s))
         z.ticks ≤ 2*Fintype.card V+1+t ∧ z.peak ≤ u) :
    let n := Fintype.card V
    let z := node c x s next
    z.ticks ≤ localTicks n g + t ∧ z.peak ≤ max (g+1) u + (4*n+9) := by
  have a := (marked_exact (c.run (Sum.elim x s)) (univ : Finset V).toList).2
  rw [length_toList,card_univ] at a
  dsimp only at h
  simp only [node,fire_exact,Run.seq,Run.pre,checkMask,localTicks]
  split <;> simp only <;> constructor <;> omega

/-- The search below any retained set: time by the obstruction count `L+2`
and peak bits by the depth. -/
theorem traversal_bill_of (o : Emit.Order V) (h : Serves c x bad) {g L : ℕ}
    (hg : c.ops.length ≤ g) (hk : ∀ S, (bad S).card ≤ L+2) (m : ℕ) (S : Finset V) :
    (traverse o c x m (vector S)).ticks ≤ time (Fintype.card V) g L m ∧
    (traverse o c x m (vector S)).peak ≤ live (Fintype.card V) g m := by
  let n := Fintype.card V
  induction m generalizing S with
  | zero =>
    rw [traverse]
    have z := node_bill x (vector S) (fun _ => failure V) (t := 0) (u := 1)
      hg (by simp [failure])
    simp only [time,pow_zero,zero_add,one_mul,add_zero,live] at *
    refine ⟨z.1,?_⟩
    have := z.2
    omega
  | succ m ih =>
    let f := fun v => traverse o c x m (drop (vector S) v)
    let next := fun B => scan B f o.items
    let B := bad S
    have all (v : V) : (f v).ticks ≤ time n g L m ∧ (f v).peak ≤ live n g m := by
      unfold f
      rw [drop_vector]
      exact ih _
    have count : population o (vector B) ≤ L+2 := by
      rw [population_vector]
      exact hk S
    have bill := scan_bill (vector B) f o.items
      (show 1 ≤ live n g m by unfold live; nlinarith) (fun v _ => all v)
    rw [o.count] at bill
    have aux := node_bill x (vector S) next (t := (L+2)*time n g L m)
      (u := live n g m) hg (by
        change (next (c.run (Sum.elim x (vector S)))).ticks ≤ _ ∧
          (next (c.run (Sum.elim x (vector S)))).peak ≤ _
        rw [h S]
        exact ⟨bill.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _),bill.2⟩)
    rw [traverse]
    refine ⟨aux.1.trans ?_,aux.2.trans ?_⟩
    · have p : 1 ≤ (L+2)^(m+1) := Nat.one_le_pow _ _ (by omega)
      have le := Nat.mul_le_mul_right (localTicks n g) p
      unfold time
      rw [pow_succ] at le ⊢
      nlinarith
    unfold live n
    rw [Nat.succ_mul (m+1)]
    have : 1 ≤ (m+1)*(4*Fintype.card V+10) := by nlinarith
    omega

variable {c : Engine V I b} {a : Instance V I b} {L : ℕ} {l : List V}

/-- The engine returns the greedy witness for the deletion order `l`. -/
def ImplementsIn (l : List V) (c : Engine V I b) (a : Instance V I b) (L : ℕ) :=
  ∀ S, c.run (load (a,S)) = vector (emittedIn l a L S)

/-- The engine returns the greedy witness for some order listing every label. -/
def Implements (c : Engine V I b) (a : Instance V I b) (L : ℕ) :=
  ∃ l : List V, (∀ v, v ∈ l) ∧ ImplementsIn l c a L

lemma implements_of (h : ∀ S, c.run (load (a,S)) = vector (emitted a L S)) : Implements c a L :=
  ⟨univ.toList,fun v => mem_toList.mpr (mem_univ v),h⟩

omit [Fintype V] in
/-- Every implementation serves its greedy witness. -/
lemma ImplementsIn.serves (h : ImplementsIn l c a L) : Serves c (fields a) (emittedIn l a L) := h

theorem traversal_bill (o : Emit.Order V) (h : Implements c a L) {g : ℕ}
    (hg : c.ops.length ≤ g) (m : ℕ) (S : Finset V) :
    let n := Fintype.card V
    let z := traverse o c (fields a) m (vector S)
    z.ticks ≤ time n g L m ∧ z.peak ≤ live n g m := by
  obtain ⟨l,full,h⟩ := h
  exact traversal_bill_of o h.serves hg (fun S => (witnessIn_spec _ _ _ full).2 S) m S

end ATSPCore.Circuit
