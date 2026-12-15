import MathProofs.PolyspacePoset.Insertion

/-! The cut immediately before core label d+1 is canonical even when optional
labels occur on both sides. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] {Q : Finset α} {p s w p' s' : List α} {d : ℕ}

def seen (Q : Finset α) (w : List α) := w.toFinset ∩ Q

@[simp] theorem mem_seen {x : α} : x ∈ seen Q w ↔ x ∈ w ∧ x ∈ Q := by
  simp [seen]

private theorem seen_cons {x : α} (hx : x ∉ w) :
    (seen Q (x :: w)).card = (seen Q w).card + if x ∈ Q then 1 else 0 := by
  by_cases h : x ∈ Q
  · have e : seen Q (x :: w) = insert x (seen Q w) := by
      ext y
      simp only [mem_seen, List.mem_cons, mem_insert]
      grind
    rw [e, card_insert_of_notMem (by simp [hx]), ite_eq_left h]
  · have e : seen Q (x :: w) = seen Q w := by
      ext y
      simp only [mem_seen, List.mem_cons]
      grind
    rw [e, ite_eq_right h, Nat.add_zero]

theorem cut_exists (hn : w.Nodup) (hd : d < (seen Q w).card) :
    ∃ p s, w = p ++ s ∧ (seen Q p).card = d ∧ Starts Q s := by
  induction w generalizing d with
  | nil => simp [seen] at hd
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp hn
    rw [seen_cons hx] at hd
    by_cases h : x ∈ Q
    · rw [ite_eq_left h] at hd
      cases d with
      | zero => exact ⟨[],x::w,rfl,by simp [seen],x,h,w,rfl⟩
      | succ d =>
        obtain ⟨a,b,rfl,ha,hb⟩ := ih hw (d := d) (by omega)
        have na : x ∉ a := fun e => hx (List.mem_append.mpr (.inl e))
        exact ⟨x::a,b,rfl,by rw [seen_cons na,ha,ite_eq_left h],hb⟩
    · rw [ite_eq_right h, Nat.add_zero] at hd
      obtain ⟨a,b,rfl,ha,hb⟩ := ih hw hd
      have na : x ∉ a := fun e => hx (List.mem_append.mpr (.inl e))
      exact ⟨x::a,b,rfl,by rw [seen_cons na,ha,ite_eq_right h,Nat.add_zero],hb⟩

private theorem cut_short (hn : (p ++ s).Nodup) (hs : Starts Q s)
    {u : List α} (e : s = u ++ s') (hc : (seen Q p).card = (seen Q (p ++ u)).card) :
    u = [] := by
  have sub : seen Q p ⊆ seen Q (p ++ u) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_seen.mp hx
    exact mem_seen.mpr ⟨List.mem_append.mpr (.inl a),b⟩
  have eq := eq_of_subset_of_card_le sub hc.ge
  cases u with
  | nil => rfl
  | cons x u =>
    obtain ⟨z,hz,t,rfl⟩ := hs
    have ez : z = x := (List.cons.inj e).1
    subst x
    have hz' : z ∈ seen Q (p ++ z :: u) := by simp [hz]
    rw [← eq] at hz'
    have hd := (List.pairwise_append.mp hn).2.2
    exact False.elim (hd z (mem_seen.mp hz').1 z List.mem_cons_self rfl)

theorem cut_unique (hn : (p ++ s).Nodup) (hs : Starts Q s) (hs' : Starts Q s')
    (hc : (seen Q p).card = (seen Q p').card) (eq : p ++ s = p' ++ s') :
    p = p' ∧ s = s' := by
  have hn' : (p' ++ s').Nodup := eq ▸ hn
  rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,e⟩ | ⟨u,rfl,e⟩
  · have h := cut_short hn hs e hc
    subst u
    simp_all only [List.append_nil, List.nil_append, and_self]
  · have h := cut_short hn' hs' e hc.symm
    subst u
    simp_all only [List.append_nil, List.nil_append, and_self]

variable [PartialOrder α] {A L R B E T : Finset α} {k i r : ℕ}

/-- A size-d ideal of the core. -/
structure Ideal (Q L : Finset α) (d : ℕ) : Prop where
  sub : L ⊆ Q
  size : L.card = d
  down : ∀ x ∈ L, ∀ y ∈ Q, y < x → y ∈ L

theorem Ideal.rest (h : Ideal Q L d) (hd : d < Q.card) : (Q \ L).Nonempty :=
  sdiff_nonempty_of_card_lt_card (h.size ▸ hd : L.card < Q.card)

theorem Ideal.balance (h : Ideal Q L d) : (Q \ L).card + L.card = Q.card :=
  card_sdiff_add_card_eq_card h.sub

variable [DecidableLT α]

def ideals (Q : Finset α) (d : ℕ) : Finset (Finset α) :=
  (Q.powersetCard d).filter fun L => ∀ x ∈ L, ∀ y ∈ Q, y < x → y ∈ L

@[simp] theorem mem_ideals : L ∈ ideals Q d ↔ Ideal Q L d := by
  rw [ideals, mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩, fun h => ⟨⟨h.sub,h.size⟩,h.down⟩⟩

/-- Labels eligible before the first token of the right core. -/
def early (R A : Finset α) : Finset α :=
  A.filter fun x => ∀ y ∈ R, ¬ y < x

omit [DecidableEq α] in
@[simp] theorem mem_early {x : α} : x ∈ early R A ↔ x ∈ A ∧ ∀ y ∈ R, ¬ y < x :=
  mem_filter

omit [DecidableEq α] in
theorem early_sub (R A : Finset α) : early R A ⊆ A := filter_subset _ _

theorem late_pred (R A : Finset α) :
    ∀ b ∈ A \ early R A, ∃ y ∈ R, y < b := by
  intro b hb
  obtain ⟨a,n⟩ := mem_sdiff.mp hb
  by_contra! h
  exact n (mem_early.mpr ⟨a,h⟩)

theorem extras_free (f : Family Q A) (hr : R ⊆ Q) (ht : T ⊆ early R A) :
    Free R (A \ early R A) T := by
  intro x hx
  obtain ⟨xa,low⟩ := mem_early.mp (ht hx)
  refine ⟨fun u => f.apart x xa (hr u), fun u => (mem_sdiff.mp u).2 (ht hx), ?_⟩
  intro y hy
  have aux (ya : y ∈ A) : ¬ x < y ∧ ¬ y < x :=
    ⟨f.maximal x xa y (.inr ya), f.maximal y ya x (.inr xa)⟩
  rcases hy with u|u|u
  · exact ⟨f.maximal x xa y (.inl (hr u)),low y u⟩
  · exact aux (mem_sdiff.mp u).1
  · exact aux (early_sub R A (ht u))

/- A prefix determines its core ideal, and a suffix its set of extra labels. -/
omit [DecidableLT α] in
theorem seen_left (f : Family Q A) (hl : L ⊆ Q) (he : E ⊆ A)
    (hp : Row L E i p) : seen Q p = L := by
  ext x
  rw [mem_seen]
  constructor
  · rintro ⟨hx,hq⟩
    exact (hp.allowed x hx).resolve_right (fun u => f.apart x (he u) hq)
  · intro h
    exact ⟨hp.core x h,hl h⟩

omit [DecidableLT α] in
theorem seen_extra (f : Family Q A) (hr : R ⊆ Q) (he : E ⊆ A)
    (ht : T ⊆ E) (hs : TailRow R (A \ E) r T s) : seen E s = T := by
  ext x
  rw [mem_seen]
  constructor
  · rintro ⟨hx,hE⟩
    have u := (hs.row.allowed x hx).resolve_left (fun h => f.apart x (he hE) (hr h))
    exact (mem_union.mp u).resolve_left (fun h => (mem_sdiff.mp h).2 hE)
  · exact fun h => ⟨hs.extras x h, ht h⟩

omit [DecidableLT α] in
theorem cut_ideal (h : Row Q A k (p ++ s)) (hd : (seen Q p).card = d) :
    Ideal Q (seen Q p) d := by
  refine ⟨fun _ hx => (mem_seen.mp hx).2,hd,?_⟩
  intro x hx y hy hlt
  obtain ⟨xp,_⟩ := mem_seen.mp hx
  have yp := (List.mem_append.mp (h.core y hy)).resolve_right
    (fun ys => (good_append.mp h.good).2.2 x xp y ys |>.2 <| hlt)
  exact mem_seen.mpr ⟨yp,hy⟩

end PolyspacePoset
