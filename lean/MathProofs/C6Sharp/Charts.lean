import MathProofs.C6Sharp.Scaffolds

/-! Complete induced support charts on three and four paired edges. -/

open Finset

namespace C6Skeleton

abbrev EdgeIndex := Nat × Nat

def addEdge (g : Graph) (e : EdgeIndex) : Graph := add g e.1 e.2

/-- A sequence of choices forming a C6-free support completion. At each
present choice the new prefix is C6-free; later this follows from being an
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

end C6Skeleton

namespace C6Skeleton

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
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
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

end C6Skeleton
namespace C6Skeleton

theorem Completion.from_ambient {V : Type*} {G : SimpleGraph V} {v : Nat → V}
    {n} (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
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
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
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

end C6Skeleton
namespace C6Skeleton

def middleBank (m : Nat) : List Graph :=
  if m = 3 then bank3 else bank4

theorem middle_realized_bank {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (m : Nat) (lo : 3 ≤ m) (hi : m ≤ 4)
    (inj : InjectiveOnPrefix spoke (2*m))
    (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ i : Fin (middleBank m).length, Nonempty (Realized G spoke m (middleBank m)[i.val]!) := by
  have injTo (k : Nat) (hk : k ≤ m) : InjectiveOnPrefix spoke (2*k) :=
    fun i j hi hj h => inj i j (by omega) (by omega) h
  have hTo (k : Nat) (hk : k ≤ m) :
      ∀ j, j < k → H.Adj (spoke (2*j)) (spoke (2*j+1)) :=
    fun j hj => spokeH j (by omega)
  let r1 := startOne spoke (injTo 1 (by omega)) (sub (spokeH 0 (by omega)))
  obtain ⟨i2,⟨r2⟩⟩ := nextStage r1 (injTo 2 (by omega)) (hTo 2 (by omega)) sub strong free
    (stage_2 ⟨0,by decide⟩)
  obtain ⟨i3,⟨r3⟩⟩ := nextStage r2 (injTo 3 (by omega)) (hTo 3 (by omega)) sub strong free (stage_3 i2)
  by_cases h3 : m = 3
  · subst m
    simpa [middleBank] using
      (show ∃ i : Fin bank3.length, Nonempty (Realized G spoke 3 bank3[i.val]!) from ⟨i3,⟨r3⟩⟩)
  have h4 : m = 4 := by omega
  subst m
  obtain ⟨i4,⟨r4⟩⟩ := nextStage r3 (injTo 4 (by omega)) (hTo 4 (by omega)) sub strong free (stage_4 i3)
  simpa [middleBank] using
    (show ∃ i : Fin bank4.length, Nonempty (Realized G spoke 4 bank4[i.val]!) from ⟨i4,⟨r4⟩⟩)

end C6Skeleton

namespace C6Skeleton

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

end C6Skeleton
namespace C6Skeleton

def Certifies (bank : List Graph) (g : Graph) (es : List EdgeIndex) : Prop :=
  ∃ c : CompletionCert, c.check bank g es = true

theorem certifiedCycle {bank g e es} (w : Nat)
    (h : cycleWitness (addEdge g e) w = true)
    (a : Certifies bank g es) : Certifies bank g (e::es) := by
  obtain ⟨c,hc⟩ := a
  exact ⟨.cycleCut w c, by simpa [CompletionCert.check, h] using hc⟩

theorem certifiedSplit {bank g e es}
    (a : Certifies bank g es) (b : Certifies bank (addEdge g e) es) :
    Certifies bank g (e::es) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨.split c d, by simp [CompletionCert.check,hc,hd]⟩

end C6Skeleton
namespace C6Skeleton
def supportBank3 : List Graph := [[2, 41, 24, 6, 36, 18], [18, 41, 24, 6, 37, 18], [10, 45, 10, 23, 40, 18], [34, 41, 40, 54, 40, 31], [34, 61, 42, 38, 34, 31], [34, 41, 40, 22, 40, 23], [18, 45, 26, 22, 45, 18], [2, 45, 10, 22, 40, 18], [2, 61, 10, 38, 34, 26], [2, 61, 10, 54, 42, 26], [2, 61, 42, 54, 42, 30], [2, 61, 58, 54, 46, 30], [2, 61, 26, 38, 38, 26], [2, 57, 40, 38, 34, 30], [2, 57, 56, 38, 38, 30], [2, 57, 56, 54, 46, 30], [2, 57, 40, 54, 42, 30], [2, 45, 26, 22, 44, 18], [2, 57, 24, 38, 38, 26], [2, 41, 24, 22, 44, 18], [2, 41, 56, 22, 44, 22], [2, 41, 56, 54, 44, 30], [2, 41, 24, 54, 44, 26], [2, 41, 24, 38, 36, 26], [2, 41, 8, 22, 40, 18], [2, 41, 40, 22, 40, 22], [2, 41, 40, 54, 40, 30], [2, 41, 8, 54, 40, 26], [2, 57, 8, 54, 42, 26], [2, 41, 8, 38, 32, 26]]
def supportCert3_0 : CompletionCert := (.split (.split (.split (.cycleCut 5517840 (.split (.split (.split (.split (.split (.leaf 24 2311440) (.leaf 19 2311440)) (.split (.leaf 25 4530960) (.leaf 20 4530960))) (.split (.split (.leaf 27 2311440) (.leaf 22 2311440)) (.split (.leaf 26 4530960) (.leaf 21 4530960)))) (.split (.split (.split (.leaf 7 2311440) (.leaf 17 3294480)) (.split (.leaf 18 5514000) (.leaf 14 5514000))) (.split (.split (.leaf 13 4530960) (.leaf 14 4530960)) (.split (.leaf 16 4530960) (.leaf 15 5514000))))) (.split (.split (.split (.split (.leaf 27 87090) (.leaf 13 2315280)) (.split (.leaf 18 2315280) (.leaf 14 2315280))) (.split (.split (.leaf 28 2315280) (.leaf 16 2315280)) (.split (.leaf 16 2311440) (.leaf 15 2315280)))) (.split (.split (.split (.leaf 8 4534800) (.leaf 9 5517840)) (.split (.leaf 12 4534800) (.leaf 10 5517840))) (.split (.split (.leaf 9 2315280) (.leaf 10 4534800)) (.split (.leaf 10 4530960) (.leaf 11 5517840))))))) (.cycleCut 5517840 (.split (.split (.split (.split (.cycleCut 4534800 (.leaf 7 87090)) (.cycleCut 4534800 (.leaf 5 4530960))) (.split (.cycleCut 4534800 (.leaf 8 83250)) (.cycleCut 4534800 (.leaf 3 4530960)))) (.split (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 2 2311440))) (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 3 4522290))))) (.split (.split (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 13 78420))) (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 9 87090)))) (.split (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 3 2297940))) (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 4 4534800)))))))) (.split (.cycleCut 5517840 (.split (.split (.split (.cycleCut 3428880 (.split (.leaf 25 87090) (.leaf 5 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 18 83250)))) (.cycleCut 3294480 (.cycleCut 3428880 (.split (.leaf 5 78420) (.leaf 6 3294480))))) (.split (.split (.cycleCut 3428880 (.split (.leaf 26 87090) (.leaf 3 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 16 87090)))) (.cycleCut 3294480 (.cycleCut 3428880 (.split (.leaf 3 78420) (.leaf 4 3298320))))))) (.cycleCut 5517840 (.split (.cycleCut 4526640 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 18 78405))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 12 83250))))) (.cycleCut 4526640 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 16 78420))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 10 87090))))))))) (.split (.split (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.split (.cycleCut 2315280 (.leaf 19 87090)) (.cycleCut 2438160 (.leaf 5 2311440))) (.split (.cycleCut 2315280 (.leaf 13 83250)) (.cycleCut 2438160 (.leaf 3 2311440))))) (.cycleCut 2311440 (.split (.cycleCut 2442000 (.cycleCut 2315280 (.leaf 22 87090))) (.cycleCut 2442000 (.cycleCut 2380560 (.leaf 16 83250))))))) (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.split (.cycleCut 4534800 (.leaf 17 87090)) (.cycleCut 4534800 (.leaf 6 5505330))) (.split (.cycleCut 4534800 (.leaf 9 74580)) (.cycleCut 4534800 (.leaf 4 4522290))))) (.cycleCut 2311440 (.split (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 14 78420))) (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 10 83250)))))))) (.split (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 2315280 (.leaf 20 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 14 83250))))) (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 2315280 (.leaf 21 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 15 87090))))))) (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 14 78405))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 10 83235))))) (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 15 78420))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 11 87090))))))))))
theorem supportChecked3_0 : Certifies supportBank3 bank3[0]! (missingEdges bank3[0]!) := ⟨supportCert3_0, by decide +kernel⟩
def supportCert3_1 : CompletionCert := (.cycleCut 2315280 (.split (.cycleCut 4534800 (.split (.split (.split (.split (.split (.split (.leaf 0 4530960) (.leaf 19 2311440)) (.split (.leaf 19 4530960) (.leaf 20 4530960))) (.split (.split (.leaf 23 4530960) (.leaf 22 2311440)) (.split (.leaf 22 4530960) (.leaf 21 4530960)))) (.split (.split (.split (.leaf 7 3294480) (.leaf 17 3294480)) (.split (.leaf 13 5514000) (.leaf 14 5514000))) (.split (.split (.leaf 18 4530960) (.leaf 14 4530960)) (.split (.leaf 16 5514000) (.leaf 15 5514000))))) (.split (.split (.split (.split (.leaf 7 4534800) (.leaf 13 2315280)) (.split (.leaf 17 4534800) (.leaf 14 2315280))) (.split (.split (.leaf 18 2311440) (.leaf 16 2315280)) (.split (.leaf 14 2311440) (.leaf 15 2315280)))) (.split (.split (.split (.leaf 8 5517840) (.leaf 9 5517840)) (.split (.leaf 9 3298320) (.leaf 10 5517840))) (.split (.split (.leaf 12 5517840) (.leaf 10 4534800)) (.split (.leaf 10 5514000) (.leaf 11 5517840)))))) (.split (.split (.cycleCut 5448720 (.split (.cycleCut 5517840 (.leaf 1 4530960)) (.cycleCut 5517840 (.leaf 5 5505330)))) (.cycleCut 5448720 (.split (.cycleCut 5517840 (.leaf 2 3294480)) (.cycleCut 5517840 (.leaf 3 5505330))))) (.split (.cycleCut 5514000 (.split (.cycleCut 5517840 (.leaf 5 3280980)) (.cycleCut 5517840 (.leaf 6 4534800)))) (.cycleCut 5514000 (.split (.cycleCut 5517840 (.leaf 3 3280980)) (.cycleCut 5517840 (.leaf 4 5517840)))))))) (.cycleCut 4534800 (.cycleCut 5509680 (.split (.split (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 1 2311440) (.leaf 5 87090)))) (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 5 1061460) (.leaf 6 3294480))))) (.split (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 2 4534800) (.leaf 3 87090)))) (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 3 1061460) (.leaf 4 3298320))))))))))
theorem supportChecked3_1 : Certifies supportBank3 bank3[1]! (missingEdges bank3[1]!) := ⟨supportCert3_1, by decide +kernel⟩
def supportCert3_2 : CompletionCert := (.split (.split (.split (.split (.split (.split (.split (.split (.split (.leaf 29 4530960) (.leaf 23 4530960)) (.split (.leaf 27 2311440) (.leaf 22 2311440))) (.split (.split (.leaf 27 4530960) (.leaf 22 4530960)) (.split (.leaf 26 4530960) (.leaf 21 4530960)))) (.split (.split (.split (.leaf 27 4522290) (.leaf 18 4530960)) (.split (.leaf 13 4530960) (.leaf 14 4530960))) (.split (.split (.leaf 28 5514000) (.leaf 16 5514000)) (.split (.leaf 16 4530960) (.leaf 15 5514000))))) (.split (.split (.split (.split (.leaf 27 83250) (.leaf 18 2311440)) (.split (.leaf 28 2315280) (.leaf 16 2315280))) (.split (.split (.leaf 13 2311440) (.leaf 14 2311440)) (.split (.leaf 16 2311440) (.leaf 15 2315280)))) (.split (.split (.split (.leaf 8 4530960) (.leaf 12 5517840)) (.split (.leaf 9 2315280) (.leaf 10 4534800))) (.split (.split (.leaf 9 5514000) (.leaf 10 5514000)) (.split (.leaf 10 4530960) (.leaf 11 5517840)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 23 4522290))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 18 4522290)))) (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 22 4522290))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 16 5505330))))))) (.split (.split (.split (.split (.split (.cycleCut 4534800 (.leaf 27 2294100)) (.cycleCut 4534800 (.leaf 8 83250))) (.split (.cycleCut 4534800 (.leaf 13 4522290)) (.cycleCut 4534800 (.leaf 3 4530960)))) (.split (.split (.cycleCut 4534800 (.leaf 26 4522290)) (.cycleCut 4534800 (.leaf 3 4522290))) (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 16 4522290))))) (.split (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 13 74580)) (.cycleCut 4534800 (.leaf 9 87090)))) (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 3 2294100)) (.cycleCut 4534800 (.leaf 4 4534800)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 22 2294100))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 14 4522290)))) (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 21 4522290))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 15 5505330)))))))) (.split (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 23 83250)) (.cycleCut 3490320 (.leaf 18 83250))))) (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 22 83250)) (.cycleCut 3490320 (.leaf 16 87090))))))) (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 4534800 (.leaf 18 74580)) (.cycleCut 4534800 (.leaf 12 83250))))) (.cycleCut 3294480 (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 14 74580)) (.cycleCut 4534800 (.leaf 10 87090))))))))) (.split (.split (.split (.split (.split (.split (.split (.cycleCut 2315280 (.leaf 27 74580)) (.cycleCut 2315280 (.leaf 13 83250))) (.split (.cycleCut 2315280 (.leaf 8 4522290)) (.cycleCut 2438160 (.leaf 3 2311440)))) (.split (.cycleCut 2311440 (.cycleCut 2315280 (.leaf 13 2294100))) (.cycleCut 2311440 (.cycleCut 2315280 (.leaf 9 5505330))))) (.split (.split (.split (.cycleCut 2380560 (.leaf 26 83250)) (.cycleCut 2380560 (.leaf 16 83250))) (.cycleCut 2442000 (.cycleCut 2380560 (.leaf 3 83250)))) (.split (.cycleCut 2311440 (.cycleCut 2380560 (.leaf 3 74580))) (.cycleCut 2442000 (.cycleCut 2380560 (.leaf 4 3294480)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 18 2294100))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 12 4522290)))) (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 14 2294100))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 10 5505330))))))) (.split (.split (.split (.split (.split (.cycleCut 4534800 (.leaf 28 2294100)) (.cycleCut 4534800 (.leaf 9 74580))) (.split (.cycleCut 4534800 (.leaf 9 2294100)) (.cycleCut 4534800 (.leaf 4 4522290)))) (.split (.cycleCut 2311440 (.cycleCut 4534800 (.leaf 16 2294100))) (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 10 4522290))))) (.cycleCut 4526880 (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 16 74580)) (.cycleCut 4534800 (.leaf 10 83250)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 16 2294085))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 10 4522275)))) (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 15 2294100))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 11 5505330)))))))) (.split (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 22 74580)) (.cycleCut 3490320 (.leaf 14 83250))))) (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 21 83250)) (.cycleCut 3490320 (.leaf 15 87090))))))) (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 4534800 (.leaf 16 74565)) (.cycleCut 4534800 (.leaf 10 83235))))) (.cycleCut 3294480 (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 15 74580)) (.cycleCut 4534800 (.leaf 11 87090))))))))))
theorem supportChecked3_2 : Certifies supportBank3 bank3[2]! (missingEdges bank3[2]!) := ⟨supportCert3_2, by decide +kernel⟩
theorem supports3 (i : Fin bank3.length) : Certifies supportBank3 bank3[i.val]! (missingEdges bank3[i.val]!) := by
  fin_cases i
  · exact supportChecked3_0
  · exact supportChecked3_1
  · exact supportChecked3_2
def supportBank4 : List Graph := [[2, 169, 72, 22, 168, 18, 132, 82], [18, 169, 72, 22, 169, 18, 132, 82], [130, 41, 56, 86, 44, 86, 168, 65], [6, 169, 9, 166, 160, 90, 160, 90], [130, 41, 24, 86, 44, 82, 168, 65], [6, 169, 9, 166, 32, 90, 160, 74], [130, 41, 24, 70, 36, 82, 168, 65], [2, 169, 8, 166, 32, 90, 160, 74], [2, 169, 8, 230, 32, 90, 168, 74], [2, 169, 8, 230, 32, 218, 168, 106], [2, 233, 8, 230, 32, 218, 170, 106], [2, 169, 8, 166, 160, 90, 160, 90], [2, 169, 8, 166, 160, 218, 160, 122], [2, 169, 8, 166, 32, 218, 160, 106], [2, 169, 8, 166, 32, 154, 128, 106]]
def supportCert4_0 : CompletionCert := (.split (.split (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 5727009 (.cycleCut 7684897 (.cycleCut 6771745 (.cycleCut 6505761 (.cycleCut 4552225 (.cycleCut 4417313 (.cycleCut 6771489 (.cycleCut 4551457 (.split (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 0 1730364688))) (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 5 587298388))))))))))))))))) (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 3568912 (.cycleCut 3430160 (.cycleCut 6771745 (.cycleCut 3428880 (.cycleCut 4552225 (.cycleCut 3568144 (.cycleCut 3503632 (.cycleCut 3626000 (.split (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 1 1730364688))) (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 3 587298388)))))))))))))))))) (.split (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 2320144 (.cycleCut 2373136 (.cycleCut 2455056 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 2323984 (.cycleCut 2319376 (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 4 1979798578))))))))))))))))) (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 3430160 (.cycleCut 2373136 (.cycleCut 3428880 (.cycleCut 2503696 (.cycleCut 3568144 (.cycleCut 2315280 (.cycleCut 3626000 (.cycleCut 2319376 (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 2 1979798578)))))))))))))))))))
theorem supportChecked4_0 : Certifies supportBank4 bank4[0]! (missingEdges bank4[0]!) := ⟨supportCert4_0, by decide +kernel⟩
def supportCert4_1 : CompletionCert := (.cycleCut 2319376 (.split (.cycleCut 4600336 (.cycleCut 5517840 (.cycleCut 6566416 (.cycleCut 7746064 (.split (.cycleCut 5530401 (.cycleCut 7750433 (.split (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.split (.leaf 7 587298388) (.leaf 5 587298388))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 4552225 (.leaf 8 591750928))))))))) (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 8 1159948048))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 1159948048)))))))))))) (.cycleCut 5530401 (.cycleCut 7750433 (.split (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771761 (.leaf 13 587298388))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 4552225 (.leaf 9 1157723698))))))))) (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 21329458))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 10 1159951888))))))))))))))))) (.cycleCut 4600336 (.cycleCut 5517840 (.cycleCut 6566416 (.cycleCut 7746064 (.split (.cycleCut 3556624 (.cycleCut 3434256 (.cycleCut 3555856 (.cycleCut 3428880 (.cycleCut 3432976 (.cycleCut 3568144 (.cycleCut 3491344 (.cycleCut 3630096 (.cycleCut 3568656 (.cycleCut 3560464 (.split (.leaf 11 587298388) (.leaf 3 587298388)))))))))))) (.cycleCut 3556624 (.cycleCut 3434256 (.cycleCut 3555856 (.cycleCut 3428880 (.cycleCut 3432976 (.cycleCut 3568144 (.cycleCut 3491344 (.cycleCut 3630096 (.cycleCut 3568656 (.cycleCut 3560464 (.cycleCut 6771761 (.leaf 12 587298388)))))))))))))))))))
theorem supportChecked4_1 : Certifies supportBank4 bank4[1]! (missingEdges bank4[1]!) := ⟨supportCert4_1, by decide +kernel⟩
def supportCert4_2 : CompletionCert := (.split (.cycleCut 3302416 (.split (.cycleCut 5530128 (.split (.cycleCut 7750160 (.split (.split (.split (.split (.split (.split (.cycleCut 6574881 (.split (.cycleCut 4616993 (.split (.split (.cycleCut 6771745 (.leaf 14 1732584208)) (.cycleCut 6771745 (.leaf 13 1164387088))) (.split (.cycleCut 6771745 (.leaf 13 1732584208)) (.cycleCut 6771745 (.leaf 12 1732584208))))) (.cycleCut 4616993 (.cycleCut 4678433 (.cycleCut 4547361 (.cycleCut 6771745 (.leaf 13 1159948048))))))) (.cycleCut 6574881 (.split (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 13 591750928))))) (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 1159948048)))))))) (.cycleCut 6759233 (.cycleCut 6574881 (.split (.cycleCut 4616993 (.split (.cycleCut 4548385 (.cycleCut 6771745 (.leaf 13 1730364688))) (.cycleCut 6637345 (.cycleCut 6771745 (.leaf 9 1732584208))))) (.cycleCut 4616993 (.cycleCut 4678433 (.cycleCut 4547361 (.cycleCut 6771745 (.leaf 12 1730364688))))))))) (.cycleCut 6759745 (.split (.cycleCut 6574881 (.cycleCut 6497601 (.cycleCut 4616993 (.cycleCut 6767905 (.split (.cycleCut 6771745 (.leaf 13 593970448)) (.cycleCut 6771745 (.leaf 9 1164387088))))))) (.cycleCut 6574881 (.cycleCut 6505761 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 12 593970448)))))))))) (.cycleCut 7750945 (.split (.cycleCut 7750433 (.cycleCut 6574881 (.cycleCut 7746113 (.cycleCut 4616993 (.split (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 13 1730347348))) (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 9 1732575538)))))))) (.cycleCut 7750433 (.cycleCut 6574881 (.cycleCut 7746113 (.cycleCut 4616993 (.split (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 9 1728136498))) (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 10 1984242448))))))))))) (.cycleCut 7742545 (.split (.cycleCut 5531425 (.cycleCut 6435921 (.cycleCut 6574881 (.cycleCut 5530401 (.cycleCut 4616993 (.cycleCut 5535265 (.split (.cycleCut 6771745 (.leaf 13 593953108)) (.cycleCut 6771745 (.leaf 9 1164378418))))))))) (.cycleCut 5531425 (.cycleCut 6566481 (.cycleCut 6574881 (.cycleCut 5530401 (.cycleCut 4616993 (.cycleCut 6767905 (.split (.cycleCut 6771745 (.leaf 9 23545138)) (.cycleCut 6771745 (.leaf 10 1165370128)))))))))))) (.cycleCut 5530161 (.cycleCut 7750193 (.cycleCut 6574641 (.cycleCut 4616753 (.split (.cycleCut 6574881 (.split (.cycleCut 4616993 (.cycleCut 6767153 (.cycleCut 6636081 (.cycleCut 6771745 (.leaf 13 587294548))))) (.cycleCut 4616993 (.cycleCut 4678433 (.cycleCut 4547361 (.cycleCut 6771745 (.leaf 9 1157719858))))))) (.cycleCut 6574881 (.split (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 21325618))))) (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 10 1159951888)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.split (.cycleCut 6574608 (.cycleCut 6759440 (.cycleCut 6566416 (.cycleCut 6574881 (.cycleCut 6497296 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 13 1159922038)))))))))) (.cycleCut 6574608 (.cycleCut 6759440 (.cycleCut 6566416 (.cycleCut 6574881 (.cycleCut 6497296 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 12 1730347348)))))))))))))))) (.cycleCut 5530128 (.split (.cycleCut 7750160 (.cycleCut 4596496 (.split (.cycleCut 4351760 (.cycleCut 4531728 (.cycleCut 4616720 (.cycleCut 4400656 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 4616993 (.cycleCut 4678160 (.cycleCut 4547088 (.cycleCut 4552208 (.leaf 13 591724918))))))))))) (.cycleCut 4351760 (.cycleCut 4597008 (.cycleCut 4616720 (.cycleCut 4400656 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 4616993 (.cycleCut 4678160 (.cycleCut 4547088 (.cycleCut 4617488 (.leaf 12 593953108)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.cycleCut 4351760 (.cycleCut 6574608 (.cycleCut 4616720 (.cycleCut 6566416 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 9 1159922038)))))))))))))))))) (.cycleCut 3302416 (.split (.cycleCut 5530128 (.split (.cycleCut 7750160 (.split (.cycleCut 2508048 (.cycleCut 2385680 (.cycleCut 2442768 (.cycleCut 2581520 (.cycleCut 2311696 (.cycleCut 2315280 (.cycleCut 2319376 (.cycleCut 2323984 (.cycleCut 2520080 (.cycleCut 2511888 (.cycleCut 6771745 (.leaf 13 587285878)))))))))))) (.cycleCut 2508048 (.cycleCut 2385680 (.cycleCut 2442768 (.cycleCut 2581520 (.cycleCut 2507536 (.cycleCut 2380560 (.cycleCut 2384656 (.cycleCut 2519824 (.cycleCut 2520080 (.cycleCut 2511888 (.cycleCut 6771745 (.leaf 12 587294548)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.cycleCut 2385680 (.cycleCut 6574608 (.cycleCut 6759440 (.cycleCut 6566416 (.cycleCut 2315280 (.cycleCut 6497296 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 9 1157702518)))))))))))))))) (.cycleCut 5530128 (.split (.cycleCut 7750160 (.cycleCut 4596496 (.cycleCut 2508048 (.cycleCut 4351760 (.cycleCut 4531728 (.cycleCut 4616720 (.cycleCut 4400656 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 2323984 (.cycleCut 4678160 (.cycleCut 4547088 (.cycleCut 4552208 (.leaf 9 21308278)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.cycleCut 4351760 (.cycleCut 6574608 (.cycleCut 4616720 (.cycleCut 6566416 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 10 1159922038)))))))))))))))))))
theorem supportChecked4_2 : Certifies supportBank4 bank4[2]! (missingEdges bank4[2]!) := ⟨supportCert4_2, by decide +kernel⟩
def supportCert4_3 : CompletionCert := (.split (.cycleCut 4552208 (.cycleCut 5518864 (.cycleCut 6771728 (.cycleCut 7746576 (.split (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 2320144 (.cycleCut 2373136 (.cycleCut 2455056 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 2323984 (.cycleCut 2319376 (.split (.split (.leaf 6 1159948048) (.leaf 4 591750928)) (.split (.leaf 4 1159948048) (.leaf 2 1159948048))))))))))))) (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 2320144 (.cycleCut 2373136 (.cycleCut 2455056 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 2323984 (.cycleCut 2319376 (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 4 1979798578)))))))))))))))))) (.cycleCut 4552208 (.cycleCut 5518864 (.cycleCut 6771728 (.cycleCut 7746576 (.split (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 3430160 (.cycleCut 2373136 (.cycleCut 3298320 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 3626000 (.cycleCut 2319376 (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 4 1979789908))))))))))))) (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 3430160 (.cycleCut 2373136 (.cycleCut 3428880 (.cycleCut 2503696 (.cycleCut 3568144 (.cycleCut 2315280 (.cycleCut 3626000 (.cycleCut 2319376 (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 2 1979798578)))))))))))))))))))
theorem supportChecked4_3 : Certifies supportBank4 bank4[3]! (missingEdges bank4[3]!) := ⟨supportCert4_3, by decide +kernel⟩
theorem supports4 (i : Fin bank4.length) : Certifies supportBank4 bank4[i.val]! (missingEdges bank4[i.val]!) := by
  fin_cases i
  · exact supportChecked4_0
  · exact supportChecked4_1
  · exact supportChecked4_2
  · exact supportChecked4_3
end C6Skeleton

namespace C6Skeleton

theorem bank3_symm (i : Fin bank3.length) :
    ∀ a b, a < bank3[i.val]!.length → b < bank3[i.val]!.length →
      adj bank3[i.val]! a b = adj bank3[i.val]! b a := by
  have check : ∀ q : Fin 3, ∀ a b : Fin 6,
      adj bank3[q.val]! a.val b.val = adj bank3[q.val]! b.val a.val := by
    intro q
    fin_cases q <;> decide +kernel
  have lengths : ∀ q : Fin 3, bank3[q.val]!.length = 6 := by
    intro q
    fin_cases q <;> rfl
  intro a b ha hb
  have l := lengths i
  rw [l] at ha hb
  exact check i ⟨a,ha⟩ ⟨b,hb⟩

theorem support3_atlas_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank3.length, Certifies chartBank bank3[i.val]! (missingEdges bank3[i.val]!))
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ (i : Fin bank3.length) (R : Realized G spoke 3 bank3[i.val]!),
      ∃ r, r.length = 6 ∧
        (∀ a b, a < 6 → b < 6 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
  have ex : ∃ i : Fin bank3.length, Nonempty (Realized G spoke 3 bank3[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 3 (by decide) (by decide) inj spokeH sub strong free)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := certBank i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank3_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn

end C6Skeleton

namespace C6Skeleton

theorem normalized_support3_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank3.length, Certifies chartBank bank3[i.val]! (missingEdges bank3[i.val]!))
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 6 ↪ V,
      (∀ a b : Fin 6, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 3, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 6 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support3_atlas_of_certificates G H spoke chartBank certBank inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 6 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 6) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank3[i.val]!).length = 6 := R.size
  let c : Fin 6 ↪ V := ⟨fun a => R.lab (q a).val, by
    intro a b hab
    apply q.injective
    apply Fin.ext
    exact R.injective _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega) hab⟩
  refine ⟨j,hj,c,?_,?_,?_⟩
  · intro a b
    have e := iso.keeps_edges (q a) (q b)
    change adj r (q a).val (q b).val = adj chartBank[j]! (iso.perm (q a)).val
      (iso.perm (q b)).val at e
    rw [qp, qp] at e
    rw [← e]
    exact he _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega)
  · intro k
    let a : Fin 6 := ⟨2*k.val, by omega⟩
    let b : Fin 6 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 3 := by have := (q a).isLt; dsimp [t]; omega
    let l : Fin r.length := ⟨2*t, by omega⟩
    let u : Fin r.length := ⟨2*t+1, by omega⟩
    have pair : (iso.perm l).val / 2 = (iso.perm u).val / 2 :=
      iso.keeps_pairs t (by omega)
    have hl : (iso.perm l).val ≠ (iso.perm u).val := by
      intro hh
      have eq := iso.perm.injective (Fin.ext hh)
      have := congrArg Fin.val eq
      change 2*t = 2*t+1 at this
      omega
    obtain ⟨z,hz,hzpair⟩ := R.sameSpoke t ht
    have had : H.Adj (R.lab (2*t)) (R.lab (2*t+1)) := by
      rcases hzpair with ⟨e,f⟩ | ⟨e,f⟩
      · rw [e,f]; exact spokeH z hz
      · rw [e,f]; exact (spokeH z hz).symm
    change H.Adj (R.lab (q a).val) (R.lab (q b).val)
    have qab : q a = l ∨ q a = u := by
      have e : (q a).val = 2*t ∨ (q a).val = 2*t+1 := by dsimp [t]; omega
      exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    have ea : (iso.perm (q a)).val = 2*k.val := qp a
    have eb : (iso.perm (q b)).val = 2*k.val+1 := qp b
    rcases qab with eq | eq
    · have e : q b = u := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had
    · have e : q b = l := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had.symm
  · have inside (a : Fin 6) : ∃ j : Fin 6, c a = spoke j.val := by
      obtain ⟨j,hj,e⟩ := R.in_range (k := (q a).val) (by have := (q a).isLt; omega)
      exact ⟨⟨j,by omega⟩,e⟩
    choose f hf using inside
    have finj : Function.Injective f := by
      intro a b e
      apply c.injective
      rw [hf, hf, e]
    have fsurj := Finite.surjective_of_injective finj
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(f a).val,(f a).isLt,hf a⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨a,e⟩ := fsurj ⟨j,hj⟩
      exact ⟨a,by rw [hf,e]⟩

end C6Skeleton

namespace C6Skeleton
theorem normalized_support3 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < 30 ∧ ∃ c : Fin 6 ↪ V,
      (∀ a b : Fin 6, adj supportBank3[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 3, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 6 ∧ x = spoke j) :=
  normalized_support3_of_certificates G H spoke supportBank3 supports3 inj spokeH sub strong free
end C6Skeleton

namespace C6Skeleton

theorem bank4_symm (i : Fin bank4.length) :
    ∀ a b, a < bank4[i.val]!.length → b < bank4[i.val]!.length →
      adj bank4[i.val]! a b = adj bank4[i.val]! b a := by
  have check : ∀ q : Fin 4, ∀ a b : Fin 8,
      adj bank4[q.val]! a.val b.val = adj bank4[q.val]! b.val a.val := by
    intro q
    fin_cases q <;> decide +kernel
  have lengths : ∀ q : Fin 4, bank4[q.val]!.length = 8 := by
    intro q
    fin_cases q <;> rfl
  intro a b ha hb
  have l := lengths i
  rw [l] at ha hb
  exact check i ⟨a,ha⟩ ⟨b,hb⟩

theorem support4_atlas_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank4.length, Certifies chartBank bank4[i.val]! (missingEdges bank4[i.val]!))
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ (i : Fin bank4.length) (R : Realized G spoke 4 bank4[i.val]!),
      ∃ r, r.length = 8 ∧
        (∀ a b, a < 8 → b < 8 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
  have ex : ∃ i : Fin bank4.length, Nonempty (Realized G spoke 4 bank4[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 4 (by decide) (by decide) inj spokeH sub strong free)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := certBank i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank4_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn

end C6Skeleton

namespace C6Skeleton

theorem normalized_support4_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank4.length, Certifies chartBank bank4[i.val]! (missingEdges bank4[i.val]!))
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 8 ↪ V,
      (∀ a b : Fin 8, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 4, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 8 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support4_atlas_of_certificates G H spoke chartBank certBank inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 8 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 8) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank4[i.val]!).length = 8 := R.size
  let c : Fin 8 ↪ V := ⟨fun a => R.lab (q a).val, by
    intro a b hab
    apply q.injective
    apply Fin.ext
    exact R.injective _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega) hab⟩
  refine ⟨j,hj,c,?_,?_,?_⟩
  · intro a b
    have e := iso.keeps_edges (q a) (q b)
    change adj r (q a).val (q b).val = adj chartBank[j]! (iso.perm (q a)).val
      (iso.perm (q b)).val at e
    rw [qp, qp] at e
    rw [← e]
    exact he _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega)
  · intro k
    let a : Fin 8 := ⟨2*k.val, by omega⟩
    let b : Fin 8 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 4 := by have := (q a).isLt; dsimp [t]; omega
    let l : Fin r.length := ⟨2*t, by omega⟩
    let u : Fin r.length := ⟨2*t+1, by omega⟩
    have pair : (iso.perm l).val / 2 = (iso.perm u).val / 2 :=
      iso.keeps_pairs t (by omega)
    have hl : (iso.perm l).val ≠ (iso.perm u).val := by
      intro hh
      have eq := iso.perm.injective (Fin.ext hh)
      have := congrArg Fin.val eq
      change 2*t = 2*t+1 at this
      omega
    obtain ⟨z,hz,hzpair⟩ := R.sameSpoke t ht
    have had : H.Adj (R.lab (2*t)) (R.lab (2*t+1)) := by
      rcases hzpair with ⟨e,f⟩ | ⟨e,f⟩
      · rw [e,f]; exact spokeH z hz
      · rw [e,f]; exact (spokeH z hz).symm
    change H.Adj (R.lab (q a).val) (R.lab (q b).val)
    have qab : q a = l ∨ q a = u := by
      have e : (q a).val = 2*t ∨ (q a).val = 2*t+1 := by dsimp [t]; omega
      exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    have ea : (iso.perm (q a)).val = 2*k.val := qp a
    have eb : (iso.perm (q b)).val = 2*k.val+1 := qp b
    rcases qab with eq | eq
    · have e : q b = u := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had
    · have e : q b = l := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had.symm
  · have inside (a : Fin 8) : ∃ j : Fin 8, c a = spoke j.val := by
      obtain ⟨j,hj,e⟩ := R.in_range (k := (q a).val) (by have := (q a).isLt; omega)
      exact ⟨⟨j,by omega⟩,e⟩
    choose f hf using inside
    have finj : Function.Injective f := by
      intro a b e
      apply c.injective
      rw [hf, hf, e]
    have fsurj := Finite.surjective_of_injective finj
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(f a).val,(f a).isLt,hf a⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨a,e⟩ := fsurj ⟨j,hj⟩
      exact ⟨a,by rw [hf,e]⟩

end C6Skeleton

namespace C6Skeleton
theorem normalized_support4 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < 15 ∧ ∃ c : Fin 8 ↪ V,
      (∀ a b : Fin 8, adj supportBank4[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 4, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 8 ∧ x = spoke j) :=
  normalized_support4_of_certificates G H spoke supportBank4 supports4 inj spokeH sub strong free
end C6Skeleton
