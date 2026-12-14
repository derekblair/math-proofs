import MathProofs.C8StrongClique.Roots

/-! The last eight chart/cap pairs require constraints between different
roots. A cycle may also use an exterior edge forced by strong adjacency. -/
namespace C8Profile
open C8Skeleton C8Skeleton.Ports C8Skeleton.ContactMask C8ActualIncidence Finset

variable {k : ℕ} {V : Type} [Fintype V]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
  {c : Fin (2*k) ↪ V} {g : Graph} {d : ℕ} {p : Plan k}

structure Cut (k : ℕ) where
  left : List (Fin (2*k))
  right : List (Fin (2*k))
  bridge : Bool
  cycle : ℕ

def Cut.check (g : Graph) (d : ℕ) (p : Plan k) (a b : Fin (2*k))
    (z : Cut k) : Prop :=
  cycleWitness (twoOutsideGraph g z.left z.right z.bridge) z.cycle = true ∧
  (z.bridge = true → a ≠ b ∧ adj g a.val b.val = false) ∧
  (∀ s ∈ pairedMaskBank g d p.paths, a ∈ potential g s →
    (∀ i ∈ z.left, i ∈ s) ∧ (z.bridge = true → b ∉ s)) ∧
  (∀ s ∈ pairedMaskBank g d p.paths, b ∈ potential g s →
    (∀ i ∈ z.right, i ∈ s) ∧ (z.bridge = true → a ∉ s))

set_option synthInstance.maxSize 512 in
instance (g : Graph) (d : ℕ) (p : Plan k) (a b : Fin (2*k)) (z : Cut k) :
    Decidable (z.check g d p a b) := by unfold Cut.check; infer_instance

def Exclusive (g : Graph) (d : ℕ) (p : Plan k) (a b : Fin (2*k)) (z : Cut k) : Prop :=
  z.check g d p a b ∧
    ∀ s ∈ pairedMaskBank g d p.paths, a ∈ potential g s → b ∉ potential g s

instance (g : Graph) (d : ℕ) (p : Plan k) (a b : Fin (2*k)) (z : Cut k) :
    Decidable (Exclusive g d p a b z) := by unfold Exclusive; infer_instance

set_option maxHeartbeats 800000 in
theorem Setting.coincide (S : Setting G H c g d) (ok : Verified g d p)
    {a b : Fin (2*k)} {z : Cut k} (cut : z.check g d p a b)
    {x y : Exterior c} (hx : H.Adj (c a) x.val) (hy : H.Adj (c b) y.val) : x = y := by
  by_contra h
  have ne : x.val ≠ y.val := fun e => h (Subtype.ext e)
  obtain ⟨cyc,ab,l,r⟩ := cut
  obtain ⟨sx,ax⟩ := S.actual ok.1.sound a x hx
  obtain ⟨sy,by'⟩ := S.actual ok.1.sound b y hy
  obtain ⟨xl,nx⟩ := l _ sx ax
  obtain ⟨yr,ny⟩ := r _ sy by'
  have bridge (t : z.bridge = true) : G.Adj x.val y.val := by
    obtain ⟨diff,non⟩ := ab t
    exact forced_cross ne c (outside x) (outside y) diff hx hy
      (fun e => Bool.false_ne_true (non.symm.trans ((S.amb _ _).mpr e)))
      (fun e => nx t ((mem_contacts c _ _).mpr e.symm))
      (fun e => ny t ((mem_contacts c _ _).mpr e)) S.strong
  have snd := ok.1.sound
  have no := two_outside_no_cycle snd.len snd.high c x.val y.val ne (outside x) (outside y) S.amb
    z.left z.right (fun i hi => ((mem_contacts c _ _).mp (xl i hi)).symm)
    (fun i hi => ((mem_contacts c _ _).mp (yr i hi)).symm) z.bridge bridge S.free z.cycle
  exact Bool.false_ne_true (no.symm.trans cyc)

def suppress (r : Fin (2*k) → ℕ) (a b : Fin (2*k)) (i : Fin (2*k)) :=
  if i = a ∨ i = b then 0 else r i

theorem oneOfThree (p : Plan k) (a b f : Fin (2*k)) (ab af bf : Cut k)
    (ok : Verified g d p)
    (hab : Exclusive g d p a b ab) (haf : Exclusive g d p a f af) (hbf : Exclusive g d p b f bf)
    (xa : paired g (suppress p.r b f) p.b ≤ target d)
    (xb : paired g (suppress p.r a f) p.b ≤ target d)
    (xf : paired g (suppress p.r a b) p.b ≤ target d) : Closed k g d := by
  intro V _ _ G H _ _ c S
  classical
  let : Fintype (Exterior c) := Fintype.ofFinite _
  have excludes {i j : Fin (2*k)} {z : Cut k} (cert : Exclusive g d p i j z)
      (live : (fan H c i).Nonempty) : ¬ (fan H c j).Nonempty := by
    obtain ⟨x,hx⟩ := live
    rintro ⟨y,hy⟩
    have e := S.coincide ok cert.1 (fan_mem.mp hx) (fan_mem.mp hy)
    subst y
    obtain ⟨t,u⟩ := S.actual ok.1.sound i x (fan_mem.mp hx)
    exact cert.2 _ t u (S.actual ok.1.sound j x (fan_mem.mp hy)).2
  have close {i j : Fin (2*k)}
      (arith : paired g (suppress p.r i j) p.b ≤ target d)
      (ni : ¬ (fan H c i).Nonempty) (nj : ¬ (fan H c j).Nonempty) :
      H.edgeFinset.card ≤ target d := by
    apply S.withBounds ok _ _ arith
    intro l
    unfold suppress
    split
    · rename_i h
      rcases h with rfl | rfl
      · simp [not_nonempty_iff_eq_empty.mp ni]
      · simp [not_nonempty_iff_eq_empty.mp nj]
    · exact S.rooms ok l
  by_cases A : (fan H c a).Nonempty
  · exact close xa (excludes hab A) (excludes haf A)
  by_cases B : (fan H c b).Nonempty
  · exact close xb A (excludes hbf B)
  exact close xf A B

theorem sharedContact (p : Plan k) (a b : Fin (2*k)) (z : Cut k)
    (ok : Verified g d p) (cut : z.check g d p a b)
    (x0 : paired g (fun i => if i = a then 0 else p.r i) p.b ≤ target d)
    (x1 : paired g (fun i => if i = b then 1 else p.r i) p.b ≤ target d) : Closed k g d := by
  intro V _ _ G H _ _ c S
  classical
  let : Fintype (Exterior c) := Fintype.ofFinite _
  by_cases A : (fan H c a).Nonempty
  · obtain ⟨x,hx⟩ := A
    refine S.withBounds ok _ ?_ x1
    intro i
    split
    · subst i
      apply card_le_one.mpr
      intro y hy t ht
      exact (S.coincide ok cut (fan_mem.mp hx) (fan_mem.mp hy)).symm.trans
        (S.coincide ok cut (fan_mem.mp hx) (fan_mem.mp ht))
    · exact S.rooms ok i
  · refine S.withBounds ok _ ?_ x0
    intro i
    split
    · subst i; simp [not_nonempty_iff_eq_empty.mp A]
    · exact S.rooms ok i

def ends (q : Fin 3) := [pairEnd q false,pairEnd q true]

theorem threePairs (p : Plan 3) (w v : ℕ) (ok : Verified g 4 p)
    (first : cycleWitness (twoOutsideGraph g (ends 0) (ends 1) false) w = true)
    (last : cycleWitness (twoOutsideGraph g (ends 0) (ends 2) false) v = true)
    (arith : ∀ i : Fin 3, paired g p.r (fun j => if j = i then 0 else p.b j) ≤ target 4) :
    Closed 3 g 4 := by
  intro V _ _ G H _ _ c S
  classical
  let : Fintype (Exterior c) := Fintype.ofFinite _
  by_contra high
  have all (i : Fin 3) : Joint H c i := by
    by_contra missing
    apply high
    refine (S.count p.r _ (S.rooms ok) ?_).trans (arith i)
    intro q x a b
    have yes : Joint H c q := ⟨x,a,b⟩
    split
    · subst q; exact (missing yes).elim
    · exact S.cross ok q yes
  choose x hx using all
  have hit (q : Fin 3) (i : Fin 6) (hi : i ∈ ends q) : G.Adj (x q).val (c i) := by
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact (S.sub (hx q).1).symm
    · exact (S.sub (hx q).2).symm
  have eq (q : Fin 3) (u : ℕ)
      (test : cycleWitness (twoOutsideGraph g (ends 0) (ends q) false) u = true) : x q = x 0 := by
    by_contra h
    have snd := ok.1.sound
    have n := two_outside_no_cycle snd.len snd.high c (x 0).val (x q).val
      (fun e => h (Subtype.ext e.symm)) (outside _) (outside _) S.amb
      _ _ (hit 0) (hit q) false (by simp) S.free u
    exact Bool.false_ne_true (n.symm.trans test)
  have same (q : Fin 3) : x q = x 0 := by
    fin_cases q
    · rfl
    · exact eq 1 w first
    · exact eq 2 v last
  have full : (univ : Finset (Fin 6)) ⊆ contacts G c (x 0).val := by
    intro i _
    obtain ⟨⟨q,b⟩,rfl⟩ := (pairIndexEquiv 3).surjective i
    apply (mem_contacts c _ _).mpr
    rw [← same q]
    exact (hit q (pairEnd q b) (by cases b <;> simp [ends])).symm
  have n := (card_le_card full).trans (contact_cap c _ (S.cap _))
  simp at n

end C8Profile
