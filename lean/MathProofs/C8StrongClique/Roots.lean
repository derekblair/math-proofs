import MathProofs.C8StrongClique.Counting
import MathProofs.C8StrongClique.C8PairedMaskBank

/-! A small certificate for the number of spokes at a single root.
If more than u exterior vertices give spokes, examine the first pattern
on the list. A second vertex must avoid all two-vertex obstructions.
The surviving patterns force a contact at the same support vertex, where
there is too little unused degree. Delete the first pattern and repeat. -/

namespace C8Profile
open C8Skeleton C8Skeleton.Ports C8Skeleton.ContactMask C8ActualIncidence Finset

structure Step (k : ℕ) where
  pattern : List (Fin (2*k))
  anchor : Option (Fin (2*k))
  cycles : List ℕ

variable {k : ℕ} {V : Type} [Fintype V]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
  {c : Fin (2*k) ↪ V} {g : Graph} {d : ℕ}

def Block (g : Graph) (d : ℕ) (p t : Step k) : Prop :=
  (∃ j ∈ p.pattern, j ∈ t.pattern ∧ d - rowCount g j ≤ 1) ∨
  ∃ w ∈ p.cycles, cycleWitness (twoOutsideGraph g p.pattern t.pattern false) w = true

instance (g : Graph) (d : ℕ) (p t : Step k) : Decidable (Block g d p t) := by
  unfold Block
  infer_instance

def Step.good (g : Graph) (d u : ℕ) (p : Step k) (ps : List (Step k)) : Prop :=
  0 < u ∧ match p.anchor with
    | none => ∀ t ∈ p :: ps, Block g d p t
    | some j => (d - rowCount g j < u ∨ (d - rowCount g j ≤ u ∧ j ∈ p.pattern)) ∧
        ∀ t ∈ p :: ps, j ∈ t.pattern ∨ Block g d p t

instance (g : Graph) (d u : ℕ) (p : Step k) (ps : List (Step k)) :
    Decidable (p.good g d u ps) := by
  unfold Step.good
  cases p.anchor <;> infer_instance

def scan (g : Graph) (d u : ℕ) : List (Step k) → Bool
  | [] => true
  | p :: ps => decide (p.good g d u ps) && scan g d u ps

structure Sound (k : ℕ) (g : Graph) (paths : List (ContactPath k)) : Prop where
  len : g.length = 2*k
  zero : OutsideZero (k := k) g
  high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false
  checked : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true

def validPaths (g : Graph) (paths : List (ContactPath k)) : Prop :=
  g.length = 2*k ∧ OutsideZero (k := k) g ∧
    (∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false) ∧
    ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true

instance (g : Graph) (paths : List (ContactPath k)) : Decidable (validPaths g paths) := by
  unfold validPaths
  infer_instance

theorem validPaths.sound {paths : List (ContactPath k)} (v : validPaths g paths) :
    Sound k g paths := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

variable {paths : List (ContactPath k)}

omit [Fintype V] in
theorem outside (x : Exterior c) (i : Fin (2*k)) : x.val ≠ c i :=
  fun h => x.property ⟨i,h.symm⟩

theorem Setting.actual (S : Setting G H c g d) (ok : Sound k g paths)
    (i : Fin (2*k)) (x : Exterior c) (h : H.Adj (c i) x.val) :
    contacts G c x.val ∈ pairedMaskBank g d paths ∧ i ∈ potential g (contacts G c x.val) := by
  have a := (mem_contacts c x.val i).2 h
  exact ⟨actual_mask_in_bank g c x.val (outside x) ok.len S.amb ok.zero S.pair S.sub
    S.strong S.free d S.cap paths ok.checked _ (pairedMaskBank_complete g d paths) ⟨i,a⟩,
    actual_subset_potential g c x.val (outside x) S.amb S.pair S.sub S.strong a⟩

def Hits (G : SimpleGraph V) (c : Fin (2*k) ↪ V) (x : Exterior c) (p : Step k) : Prop :=
  ∀ j ∈ p.pattern, G.Adj x.val (c j)

variable [Fintype (Exterior c)]

def fan (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    [Fintype (Exterior c)] (i : Fin (2*k)) : Finset (Exterior c) :=
  univ.filter fun x => G.Adj (c i) x.val

omit [Fintype V] in
theorem fan_mem {x : Exterior c} {i : Fin (2*k)} :
    x ∈ fan G c i ↔ G.Adj (c i) x.val := by simp [fan]

omit [DecidableRel H.Adj] in
theorem Setting.budget (S : Setting G H c g d) (j : Fin (2*k)) :
    (fan G c j).card ≤ d - rowCount g j := by
  simpa only [fan,rowCount_chart c S.amb] using row_bound G c j d (S.cap _)

omit [DecidableRel H.Adj] in
set_option maxHeartbeats 800000 in
theorem Setting.block (S : Setting G H c g d) (ok : Sound k g paths)
    {x y : Exterior c} {p t : Step k} (xp : Hits G c x p) (yt : Hits G c y t)
    (b : Block g d p t) : x = y := by
  rcases b with ⟨j,a,e,r⟩ | ⟨w,_,cyc⟩
  · exact card_le_one.mp ((S.budget j).trans r)
      x (fan_mem.mpr (xp j a).symm) y (fan_mem.mpr (yt j e).symm)
  · by_contra h
    have no := two_outside_no_cycle ok.len ok.high c x.val y.val
      (fun e => h (Subtype.ext e)) (outside x) (outside y) S.amb p.pattern t.pattern
      xp yt false (by simp) S.free w
    exact Bool.false_ne_true (no.symm.trans cyc)

omit [DecidableRel H.Adj] in
set_option maxHeartbeats 1000000 in
theorem Setting.scan (S : Setting G H c g d) (ok : Sound k g paths)
    (A : Finset (Exterior c)) (u : ℕ) (ps : List (Step k))
    (checked : C8Profile.scan g d u ps = true)
    (cover : ∀ x ∈ A, ∃ p ∈ ps, Hits G c x p) : A.card ≤ u := by
  classical
  induction ps with
  | nil =>
    have e : A = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
      obtain ⟨p,hp,_⟩ := cover x hx
      simp at hp)
    simp [e]
  | cons p ps ih =>
    simp only [C8Profile.scan,Bool.and_eq_true,decide_eq_true_eq] at checked
    by_cases ex : ∃ x ∈ A, Hits G c x p
    · obtain ⟨x,hx,xp⟩ := ex
      have other (y) (hy : y ∈ A) (hne : y ≠ x) :
          ∃ t ∈ p :: ps, ¬ Block g d p t := by
        obtain ⟨t,mem,hit⟩ := cover y hy
        exact ⟨t,mem,fun b => hne (S.block ok xp hit b).symm⟩
      have hp := checked.1
      unfold Step.good at hp
      obtain ⟨pos,hp⟩ := hp
      cases ha : p.anchor with
      | none =>
        rw [ha] at hp
        have one : A.card ≤ 1 := by
          apply card_le_one.mpr
          have unique (y) (hy : y ∈ A) : y = x := by
            by_contra hne
            obtain ⟨t,mem,n⟩ := other y hy hne
            exact n (hp t mem)
          exact fun y hy z hz => (unique y hy).trans (unique z hz).symm
        omega
      | some j =>
        rw [ha] at hp
        obtain ⟨bound,ht⟩ := hp
        have all (y) (hy : y ∈ A) (hne : y ≠ x) : y ∈ fan G c j := by
          obtain ⟨t,mem,hit⟩ := cover y hy
          rcases ht t mem with yes | b
          · exact fan_mem.mpr (hit j yes).symm
          · exact (hne (S.block ok xp hit b).symm).elim
        have room := S.budget j
        rcases bound with lt | ⟨le,mem⟩
        · have sub : A.erase x ⊆ fan G c j := fun y hy =>
            all y (mem_erase.mp hy).2 (mem_erase.mp hy).1
          have h := card_le_card sub
          rw [card_erase_of_mem hx] at h
          omega
        · have sub : A ⊆ fan G c j := by
            intro y hy
            by_cases eq : y = x
            · subst y; exact fan_mem.mpr (xp j mem).symm
            · exact all y hy eq
          exact (card_le_card sub).trans (room.trans le)
    · apply ih checked.2
      intro x hx
      obtain ⟨t,mem,hit⟩ := cover x hx
      rcases List.mem_cons.mp mem with e | m
      · subst t; exact (ex ⟨x,hx,hit⟩).elim
      · exact ⟨t,m,hit⟩

end C8Profile

namespace C8Profile
open C8Skeleton C8Skeleton.Ports C8Skeleton.ContactMask C8ActualIncidence Finset

structure Plan (k : ℕ) where
  paths : List (ContactPath k)
  bounds : List ℕ
  cross : List ℕ
  steps : List (List (Step k))

variable {k : ℕ} {V : Type} [Fintype V]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
  {c : Fin (2*k) ↪ V} {g : Graph} {d : ℕ}

def Plan.r (p : Plan k) (i : Fin (2*k)) := p.bounds[i.val]!
def Plan.b (p : Plan k) (q : Fin k) := p.cross[q.val]!

def LocalCheck (g : Graph) (d : ℕ) (bank : List (Finset (Fin (2*k))))
    (i : Fin (2*k)) (u : ℕ) (ps : List (Step k)) : Prop :=
  d - rowCount g i ≤ u ∨
  (scan g d u ps = true ∧ ∀ s ∈ bank, i ∈ potential g s →
    ∃ t ∈ ps, ∀ j ∈ t.pattern, j ∈ s)

instance (g : Graph) (d : ℕ) (bank : List (Finset (Fin (2*k))))
    (i : Fin (2*k)) (u : ℕ) (ps : List (Step k)) :
    Decidable (LocalCheck g d bank i u ps) := by
  unfold LocalCheck
  infer_instance

def Verified (g : Graph) (d : ℕ) (p : Plan k) : Prop :=
  validPaths g p.paths ∧
  (∀ i, LocalCheck g d (pairedMaskBank g d p.paths) i (p.r i) p.steps[i.val]!) ∧
  ∀ q, 2 ≤ p.b q ∨ ∀ s ∈ pairedMaskBank g d p.paths,
    pairEnd q false ∈ potential g s → pairEnd q true ∉ potential g s

instance (g : Graph) (d : ℕ) (p : Plan k) : Decidable (Verified g d p) := by
  unfold Verified
  infer_instance

def Joint (H : SimpleGraph V) (c : Fin (2*k) ↪ V) (q : Fin k) : Prop :=
  ∃ x : Exterior c, H.Adj (c (pairEnd q false)) x.val ∧ H.Adj (c (pairEnd q true)) x.val

variable [Fintype (Exterior c)] {p : Plan k}

theorem Setting.rooms (S : Setting G H c g d) (ok : Verified g d p) (i : Fin (2*k)) :
    (fan H c i).card ≤ p.r i := by
  rcases ok.2.1 i with a | ⟨b,cover⟩
  · exact (spokeCount_le_budget g c S.amb S.sub d S.cap i).trans a
  · apply S.scan ok.1.sound _ _ _ b
    intro x hx
    obtain ⟨t,hi⟩ := S.actual ok.1.sound i x (fan_mem.mp hx)
    obtain ⟨w,hw,hit⟩ := cover _ t hi
    exact ⟨w,hw,fun j hj => ((mem_contacts c x.val j).mp (hit j hj)).symm⟩

omit [Fintype (Exterior c)] in
theorem Setting.cross (S : Setting G H c g d) (ok : Verified g d p) (q : Fin k)
    (h : Joint H c q) : 2 ≤ p.b q := by
  rcases ok.2.2 q with le | no
  · exact le
  obtain ⟨x,a,b⟩ := h
  obtain ⟨t,l⟩ := S.actual ok.1.sound _ x a
  exact (no _ t l (S.actual ok.1.sound _ x b).2).elim

theorem Setting.withBounds (S : Setting G H c g d) (ok : Verified g d p)
    (r : Fin (2*k) → ℕ) (hr : ∀ i, (fan H c i).card ≤ r i)
    (arith : paired g r p.b ≤ target d) : H.edgeFinset.card ≤ target d :=
  (S.count r p.b hr (fun q x a b => S.cross ok q ⟨x,a,b⟩)).trans arith

theorem closePlan (p : Plan k) (ok : Verified g d p) (arith : paired g p.r p.b ≤ target d) :
    Closed k g d := by
  intro V _ _ G H _ _ c S
  classical
  let : Fintype (Exterior c) := Fintype.ofFinite _
  exact S.withBounds ok p.r (S.rooms ok) arith

end C8Profile
