import MathProofs.CompressedJump.Power

/-!
# Pairing a balanced multiset with few different pairs

Sort by first appearance and match the two halves positionwise. Each
ordered pair has distinct coordinates. The sum of their positions in
the alphabet increases strictly at a change of pair.
-/
namespace CompressedJump
namespace Pairs
variable {α : Type*}

def letters (ps : List (α × α)) := ps.map Prod.fst ++ ps.map Prod.snd

@[simp] theorem letters_length (ps : List (α × α)) :
    (letters ps).length = 2*ps.length := by simp [letters]; omega

theorem letters_cons (p : α × α) (ps : List (α × α)) :
    (letters (p :: ps)).Perm (p.1 :: p.2 :: letters ps) :=
  List.Perm.cons _ List.perm_middle

theorem letters_perm {ps qs : List (α × α)} (e : ps.Perm qs) :
    (letters ps).Perm (letters qs) := (e.map _).append (e.map _)

theorem mem_letters {p : α × α} {ps : List (α × α)} (hp : p ∈ ps) :
    p.1 ∈ letters ps ∧ p.2 ∈ letters ps :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem hp), List.mem_append_right _ (List.mem_map_of_mem hp)⟩

variable [DecidableEq α]

theorem match_distinct (ps : List (α × α)) (r : α → Nat)
    (sorted : (letters ps).Pairwise (fun a b => r a ≤ r b))
    (inj : ∀ x ∈ letters ps, ∀ y, r x = r y → x = y)
    (balanced : ∀ x, (letters ps).count x ≤ ps.length) :
    ∀ p ∈ ps, p.1 ≠ p.2 := by
  intro p hp eq
  obtain ⟨x,y⟩ := p
  change x = y at eq
  subst y
  obtain ⟨l,u,he⟩ := List.append_of_mem hp
  let middle := u.map Prod.fst ++ l.map Prod.snd
  have shape : letters ps = l.map Prod.fst ++ x :: (middle ++ x :: u.map Prod.snd) := by
    simp [he, letters, middle]
  have mx : x ∈ letters ps := (mem_letters hp).1
  rw [shape,List.pairwise_append] at sorted
  obtain ⟨before,rest⟩ := List.pairwise_cons.mp sorted.2.1
  have after := (List.pairwise_append.mp rest).2.2
  have same (z : α) (hz : z ∈ middle) : z = x :=
    (inj x mx z (Nat.le_antisymm (before z (List.mem_append_left _ hz))
      (after z hz x (by simp)))).symm
  have cnt : middle.count x = middle.length := by
    suffices ∀ v : List α, (∀ z ∈ v, z = x) → v.count x = v.length from this middle same
    intro v
    induction v with
    | nil => simp
    | cons a v ih =>
      intro ha
      rw [ha a (by simp), List.count_cons_self, ih (fun z hz => ha z (by simp [hz]))]
      rfl
  have hi := balanced x
  rw [shape, List.count_append, List.count_cons_self, List.count_append, cnt,
    List.count_cons_self, he] at hi
  simp only [middle, List.length_append, List.length_map, List.length_cons] at hi
  omega

theorem sparse (ps : List (α × α)) (r : α → Nat) (q : Nat)
    (sorted : (letters ps).Pairwise (fun a b => r a ≤ r b))
    (inj : ∀ x ∈ letters ps, ∀ y, r x = r y → x = y)
    (bound : ∀ x ∈ letters ps, r x < q) : ps.dedup.length ≤ 2*q := by
  obtain ⟨h1,h2,_⟩ := List.pairwise_append.mp sorted
  let f := fun p : α × α => r p.1 + r p.2
  have both := List.pairwise_and_iff.mpr
    (And.intro (List.pairwise_map.mp h1) (List.pairwise_map.mp h2))
  have sorted' := List.Pairwise.sublist (List.dedup_sublist _) both
  have nd : (ps.dedup.map f).Nodup := by
    apply List.pairwise_map.mpr
    suffices ∀ t : List (α × α), t ⊆ ps → t.Nodup →
        t.Pairwise (fun a b => r a.1 ≤ r b.1 ∧ r a.2 ≤ r b.2) →
        t.Pairwise (fun a b => f a ≠ f b) from
      this _ (List.dedup_subset _) (List.nodup_dedup _) sorted'
    intro t
    induction t with
    | nil => intros; exact .nil
    | cons a t ih =>
      intro sub nd h
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨ha,h⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.mpr ⟨?_, ih (fun _ hy => sub (List.mem_cons_of_mem _ hy)) nd h⟩
      intro b hb eq
      have hm := mem_letters (sub (List.mem_cons_self ..))
      obtain ⟨l,m⟩ := ha b hb
      dsimp [f] at eq
      have e : a = b := Prod.ext (inj _ hm.1 _ (by omega)) (inj _ hm.2 _ (by omega))
      exact out (e.symm ▸ hb)
  have sub : ps.dedup.map f ⊆ List.range (2*q) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,b⟩ := mem_letters (List.mem_dedup.mp hp)
    have := bound _ a
    have := bound _ b
    apply List.mem_range.mpr
    dsimp [f]; omega
  simpa only [List.length_map, List.length_range] using nd.length_le_of_subset sub

theorem pair_up (w : List α) (n : Nat) (len : w.length = 2*n)
    (balanced : ∀ x, w.count x ≤ n) :
    ∃ ps : List (α × α), (letters ps).Perm w ∧ (∀ p ∈ ps, p.1 ≠ p.2) ∧
      ps.dedup.length ≤ 2*w.dedup.length := by
  let r := fun x => w.dedup.idxOf x
  let cmp := fun a b => decide (r a ≤ r b)
  let s := w.mergeSort cmp
  have e : s.Perm w := List.mergeSort_perm _ _
  have sz := e.length_eq.trans len
  let ps := (s.take n).zip (s.drop n)
  have eql : (s.take n).length = (s.drop n).length := by
    simp only [List.length_take, List.length_drop]; omega
  have eq : letters ps = s := by
    unfold letters ps
    rw [List.map_fst_zip eql.le, List.map_snd_zip eql.ge, List.take_append_drop]
  have pl : ps.length = n := by
    have hl := letters_length ps
    rw [eq] at hl
    omega
  have perm : (letters ps).Perm w := eq ▸ e
  have sorted : (letters ps).Pairwise (fun a b => r a ≤ r b) := by
    rw [eq]
    have h : s.Pairwise (fun a b => cmp a b = true) :=
      List.pairwise_mergeSort (le := cmp)
        (by simp only [cmp, decide_eq_true_eq]; intros; omega)
        (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; intros; omega) w
    simpa only [cmp, decide_eq_true_eq] using h
  have inj : ∀ x ∈ letters ps, ∀ y, r x = r y → x = y :=
    fun _ hx _ => (List.idxOf_inj (List.mem_dedup.mpr (perm.subset hx))).mp
  refine ⟨ps,perm,match_distinct ps r sorted inj ?_,sparse ps r _ sorted inj ?_⟩
  · intro x; rw [perm.count_eq, pl]; exact balanced x
  · intro x hx; exact List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr (perm.subset hx))

end Pairs
end CompressedJump
