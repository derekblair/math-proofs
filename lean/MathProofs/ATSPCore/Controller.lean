import MathProofs.ATSPCore.Schedule
import MathProofs.ATSPCore.Ports

/-! Use the same circuit at every node. The vertices are visited
in a fixed order `o`, independent of the prices. No list of subproblems
is constructed. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] {b : ℕ}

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
def node (c : Engine V I b) (x : Address V I b → Bool) (s : Mask V)
    (next : Mask V → Run (Option (Mask V))) :=
  let n := Fintype.card V
  Run.pre n n ((fire c (Sum.elim x s)).seq n fun B =>
    (checkMask B).seq 1 fun bad =>
      if bad then Run.pre 1 (n+1) (next B)
      else ⟨some s,n+2,n+1⟩)

/-- Depth-first search below the retained set `s`, scanning the labels in the order `o`. -/
def traverse (o : Emit.Order V) (c : Engine V I b) (x : Address V I b → Bool) :
    ℕ → Mask V → Run (Option (Mask V))
  | 0, s => node c x s (fun _ => failure V)
  | m+1, s => node c x s (fun B =>
      scan B (fun v => traverse o c x m (drop s v)) o.items)

variable {c : Engine V I b} {a : Instance V I b} {L : ℕ} {l : List V}

/-- The engine returns the greedy witness for the deletion order `l`. -/
def ImplementsIn (l : List V) (c : Engine V I b) (a : Instance V I b) (L : ℕ) :=
  ∀ S, c.run (load (a,S)) = vector (emittedIn l a L S)

/-- The engine returns the greedy witness for some order listing every label. -/
def Implements (c : Engine V I b) (a : Instance V I b) (L : ℕ) :=
  ∃ l : List V, (∀ v, v ∈ l) ∧ ImplementsIn l c a L

lemma implements_of (h : ∀ S, c.run (load (a,S)) = vector (emitted a L S)) : Implements c a L :=
  ⟨univ.toList,fun v => mem_toList.mpr (mem_univ v),h⟩

lemma node_value (h : ImplementsIn l c a L) (S : Finset V)
    (next : Mask V → Run (Option (Mask V))) :
    (node c (fields a) (vector S) next).value =
      if emittedIn l a L S = ∅ then some (vector S)
      else (next (vector (emittedIn l a L S))).value := by
  have eq : c.run (Sum.elim (fields a) (vector S)) = vector (emittedIn l a L S) := h S
  rw [node,fire_exact]
  by_cases e : emittedIn l a L S = ∅ <;>
    simp [Run.seq,Run.pre,eq,check_vector,e]

def localTicks (n g : ℕ) := g+8*n+12
def live (n g m : ℕ) := g+(m+1)*(4*n+10)
def time (n g L m : ℕ) := (m+1)*(L+2)^m*localTicks n g

lemma node_bill (x : Address V I b → Bool) (s : Mask V)
    (next : Mask V → Run (Option (Mask V))) {g t u : ℕ}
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

theorem traversal_bill (o : Emit.Order V) (h : Implements c a L) {g : ℕ}
    (hg : c.ops.length ≤ g) (m : ℕ) (S : Finset V) :
    let n := Fintype.card V
    let z := traverse o c (fields a) m (vector S)
    z.ticks ≤ time n g L m ∧ z.peak ≤ live n g m := by
  let n := Fintype.card V
  obtain ⟨l,full,h⟩ := h
  induction m generalizing S with
  | zero =>
    dsimp only
    rw [traverse]
    have z := node_bill (fields a) (vector S) (fun _ => failure V) (t := 0) (u := 1)
      hg (by simp [failure])
    simp only [time,pow_zero,zero_add,one_mul,add_zero,live] at *
    constructor
    · exact z.1
    have := z.2
    omega
  | succ m ih =>
    let f := fun v => traverse o c (fields a) m (drop (vector S) v)
    let next := fun B => scan B f o.items
    let B := emittedIn l a L S
    have all (v : V) : (f v).ticks ≤ time n g L m ∧ (f v).peak ≤ live n g m := by
      unfold f
      rw [drop_vector]
      exact ih _
    have count : population o (vector B) ≤ L+2 := by
      rw [population_vector]
      exact (witnessIn_spec _ _ _ full).2 _
    have bill := scan_bill (vector B) f o.items
      (show 1 ≤ live n g m by unfold live; nlinarith) (fun v _ => all v)
    rw [o.count] at bill
    have aux := node_bill (fields a) (vector S) next (t := (L+2)*time n g L m)
      (u := live n g m) hg (by
        change (next (c.run (load (a,S)))).ticks ≤ _ ∧ (next (c.run (load (a,S)))).peak ≤ _
        rw [h S]
        exact ⟨bill.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _),bill.2⟩)
    dsimp only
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

end ATSPCore.Circuit
