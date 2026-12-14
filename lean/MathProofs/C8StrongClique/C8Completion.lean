import MathProofs.C8StrongClique.C8Skeleton

/-! Complete the seed by branching on each missing edge of the induced support. -/

namespace C8Skeleton

abbrev EdgeIndex := Nat × Nat

def addEdge (g : Graph) (e : EdgeIndex) : Graph := add g e.1 e.2

/-- A sequence of choices forming a C8-free support completion. At each
present choice the new prefix is C8-free; later this follows from being an
actual subgraph of the final ambient support. -/
inductive Completion : Graph → List EdgeIndex → Graph → Prop
  | endHere (g : Graph) : Completion g [] g
  | skip {g es h} (e : EdgeIndex) (rest : Completion g es h) :
      Completion g (e :: es) h
  | take {g es h} (e : EdgeIndex) (free : admissible (addEdge g e))
      (rest : Completion (addEdge g e) es h) : Completion g (e :: es) h

inductive CompletionCert
  | leaf (index perm : Nat)
  | cycleCut (cycle : Nat) (absent : CompletionCert)
  | split (absent present : CompletionCert)

def CompletionCert.check (bank : List Graph) (g : Graph) (es : List EdgeIndex)
    (cert : CompletionCert) : Bool :=
  match cert, es with
  | .leaf idx perm, [] =>
      decide (idx < bank.length) && isomorphic g bank[idx]! perm
  | .cycleCut w absent, e :: tail =>
      cycleWitness (addEdge g e) w && absent.check bank g tail
  | .split absent present, e :: tail =>
      absent.check bank g tail && present.check bank (addEdge g e) tail
  | _, _ => false

theorem CompletionCert.sound {bank g es h} (cert : CompletionCert)
    (checked : cert.check bank g es = true) (comp : Completion g es h) :
    ∃ idx perm, idx < bank.length ∧ isomorphic h bank[idx]! perm = true := by
  induction comp generalizing cert with
  | endHere g =>
    cases cert <;> simp only [CompletionCert.check, Bool.and_eq_true] at checked
    case leaf idx perm => exact ⟨idx, perm, of_decide_eq_true checked.1, checked.2⟩
    all_goals contradiction
  | @skip g es h e tail ih =>
    cases cert <;> simp only [CompletionCert.check, Bool.and_eq_true] at checked
    case leaf => contradiction
    case cycleCut w c => exact ih c checked.2
    case split c d => exact ih c checked.1
  | @take g es h e free tail ih =>
    cases cert <;> simp only [CompletionCert.check, Bool.and_eq_true] at checked
    case leaf => contradiction
    case cycleCut w c =>
      have C := checked.1
      rw [free w] at C
      contradiction
    case split c d => exact ih d checked.2

end C8Skeleton

namespace C8Skeleton

@[simp] theorem addEdge_len (g : Graph) (e : EdgeIndex) :
    (addEdge g e).length = g.length := by
  simp [addEdge, add]

theorem remains_after_add {g : Graph} {e : EdgeIndex} {i j : Nat}
    (hi : i < g.length) (old : adj g i j = true) :
    adj (addEdge g e) i j = true := by
  unfold addEdge
  unfold adj at *
  rw [row_add _ _ _ _ hi]
  split
  · rw [Nat.testBit_or, old]; rfl
  · split
    · rw [Nat.testBit_or, old]; rfl
    · exact old

theorem add_hits {g : Graph} {i j : Nat} (hi : i < g.length) :
    adj (addEdge g (i,j)) i j = true := by
  unfold addEdge adj
  rw [row_add _ _ _ _ hi]
  simp [Nat.testBit_or]

theorem add_hit_reverse {g : Graph} {i j : Nat} (hj : j < g.length) :
    adj (addEdge g (i,j)) j i = true := by
  by_cases same : i = j
  · subst j
    exact add_hits hj
  unfold addEdge adj
  rw [row_add _ _ _ _ hj]
  have hs : (j == i) = false := by simp [Ne.symm same]
  simp [hs, Nat.testBit_or]

def AmbientBits {V : Type*} (G : SimpleGraph V) (v : Nat → V) (n : Nat)
    (g : Graph) : Prop :=
  g.length = n ∧
  ∀ i j, i < n → j < n → adj g i j = true → G.Adj (v i) (v j)

theorem AmbientBits.extend {V : Type*} {G : SimpleGraph V} {v : Nat → V} {n g}
    (hg : AmbientBits G v n g) (e : EdgeIndex) (he : G.Adj (v e.1) (v e.2)) :
    AmbientBits G v n (addEdge g e) := by
  refine ⟨(addEdge_len _ _).trans hg.1, ?_⟩
  intro i j hi hj h
  have hi' : i < g.length := by simpa [hg.1] using hi
  rcases adj_add_true hi' h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hg.2 i j hi hj h
  · exact he
  · exact he.symm

theorem AmbientBits.cycle_free {V : Type*} {G : SimpleGraph V} {v : Nat → V} {n g}
    (hg : AmbientBits G v n g) (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    admissible g := by
  intro w
  by_cases h : cycleWitness g w = true
  · exfalso
    let lab : Fin g.length ↪ V := ⟨fun i => v i.val,
      by intro i j h; exact Fin.ext (inj i.val j.val (by simpa [hg.1] using i.isLt) (by simpa [hg.1] using j.isLt) h)⟩
    apply free (witness_ambient G lab ?_ h)
    intro i j e
    exact hg.2 i.val j.val (by simpa [hg.1] using i.isLt) (by simpa [hg.1] using j.isLt) e
  · cases c : cycleWitness g w <;> simp_all

end C8Skeleton

namespace C8Skeleton

theorem Completion.from_ambient {V : Type*} {G : SimpleGraph V} {v : Nat → V}
    {n} (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (g : Graph) (es : List EdgeIndex) (hg : AmbientBits G v n g) :
    ∃ r, Completion g es r ∧ AmbientBits G v n r ∧
      (∀ i j, i < n → j < n → adj g i j = true → adj r i j = true) ∧
      (∀ i j, i < n → j < n → ((i,j) ∈ es ∨ (j,i) ∈ es) →
        G.Adj (v i) (v j) → adj r i j = true) := by
  classical
  induction es generalizing g with
  | nil =>
    refine ⟨g, .endHere g, hg, fun _ _ _ _ h => h, ?_⟩
    intro i j hi hj h
    simp at h
  | cons e es ih =>
    by_cases he : G.Adj (v e.1) (v e.2)
    · have hnew := hg.extend e he
      obtain ⟨r, cr, hr, keeps, picks⟩ := ih (addEdge g e) hnew
      refine ⟨r, .take e (hnew.cycle_free inj free) cr, hr, ?_, ?_⟩
      · intro i j hi hj h
        exact keeps i j hi hj (remains_after_add (by simpa [hg.1] using hi) h)
      · intro i j hi hj hm ha
        simp only [List.mem_cons] at hm
        rcases hm with (h | h) | (h | h)
        · apply keeps i j hi hj
          rw [← h]
          exact add_hits (by simpa [hg.1] using hi)
        · exact picks i j hi hj (Or.inl h) ha
        · apply keeps i j hi hj
          rw [← h]
          exact add_hit_reverse (by simpa [hg.1] using hi)
        · exact picks i j hi hj (Or.inr h) ha
    · obtain ⟨r, cr, hr, keeps, picks⟩ := ih g hg
      refine ⟨r, .skip e cr, hr, keeps, ?_⟩
      intro i j hi hj hm ha
      simp only [List.mem_cons] at hm
      rcases hm with (h | h) | (h | h)
      · exfalso
        apply he
        rw [← h]
        exact ha
      · exact picks i j hi hj (Or.inl h) ha
      · exfalso
        apply he
        rw [← h]
        exact ha.symm
      · exact picks i j hi hj (Or.inr h) ha

theorem CompletionCert.covers_ambient {V : Type*} {G : SimpleGraph V}
    {v : Nat → V} {n : Nat} {g : Graph} {es : List EdgeIndex} {bank : List Graph}
    (hg : AmbientBits G v n g) (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (listing : ∀ i j, i < n → j < n → i ≠ j →
      (adj g i j = true ∨ (i,j) ∈ es ∨ (j,i) ∈ es))
    (cert : CompletionCert) (checked : cert.check bank g es = true) :
    ∃ r, r.length = n ∧
      (∀ i j, i < n → j < n → (adj r i j = true ↔ G.Adj (v i) (v j))) ∧
      ∃ idx perm, idx < bank.length ∧ isomorphic r bank[idx]! perm = true := by
  obtain ⟨r, cr, hr, keeps, picks⟩ := Completion.from_ambient inj free g es hg
  refine ⟨r, hr.1, ?_, cert.sound checked cr⟩
  intro i j hi hj
  refine ⟨hr.2 i j hi hj, ?_⟩
  intro h
  have ne : i ≠ j := fun e => h.ne (congrArg v e)
  rcases listing i j hi hj ne with hp | hp
  · exact keeps i j hi hj hp
  · exact picks i j hi hj hp h

end C8Skeleton

namespace C8Skeleton

def missingEdges (g : Graph) : List EdgeIndex :=
  (List.range g.length).flatMap fun i =>
    (List.range g.length).filterMap fun j =>
      if i < j ∧ adj g i j = false then some (i,j) else none

theorem missingEdges_listed {g : Graph}
    (symmetric : ∀ i j, i < g.length → j < g.length → adj g i j = adj g j i)
    (i j : Nat) (hi : i < g.length) (hj : j < g.length) (hne : i ≠ j) :
    adj g i j = true ∨ (i,j) ∈ missingEdges g ∨ (j,i) ∈ missingEdges g := by
  have put (a b : Nat) (ha : a < g.length) (hb : b < g.length) (ord : a < b)
      (no : adj g a b = false) : (a,b) ∈ missingEdges g := by
    unfold missingEdges
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr ha,?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨b,List.mem_range.mpr hb,by simp [ord,no]⟩
  cases h : adj g i j with
  | true => exact Or.inl rfl
  | false =>
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inr (Or.inl (put i j hi hj hij h))
    · exact Or.inr (Or.inr (put j i hj hi hji ((symmetric i j hi hj).symm.trans h)))

end C8Skeleton

namespace C8Skeleton

/-- A zero marks a fork; a positive nonterminal word encodes a cycle plus
one. At depth zero a word stores a 12-bit chart index and a relabeling. -/
def unpackCompletion : Nat → List Nat → Option (CompletionCert × List Nat)
  | 0, word :: tail => some (.leaf (word % 4096) (word / 4096), tail)
  | d+1, word :: tail => do
    let (absent, rest) ← unpackCompletion d tail
    if word = 0 then
      let (present, rest') ← unpackCompletion d rest
      return (.split absent present, rest')
    else
      return (.cycleCut (word-1) absent, rest)
  | _, [] => none

def acceptPacked (bank : List Graph) (seed : Graph) (words : List Nat) : Bool :=
  let es := missingEdges seed
  match unpackCompletion es.length words with
  | some (cert, []) => cert.check bank seed es
  | _ => false

theorem acceptPacked_ok {bank : List Graph} {seed : Graph} {words : List Nat}
    (hc : acceptPacked bank seed words = true) :
    ∃ cert : CompletionCert, cert.check bank seed (missingEdges seed) = true := by
  unfold acceptPacked at hc
  cases h : unpackCompletion (missingEdges seed).length words with
  | none => simp [h] at hc
  | some ans =>
    rcases ans with ⟨cert,rest⟩
    cases rest with
    | nil => exact ⟨cert, by simpa [h] using hc⟩
    | cons => simp [h] at hc

end C8Skeleton
