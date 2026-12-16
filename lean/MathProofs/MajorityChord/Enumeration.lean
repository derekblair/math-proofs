import MathProofs.MajorityChord.Basic

/-!
# Enumerating by available labels

At each step choose any label with no predecessor remaining. Completeness
and absence of duplicates are proved separately, before evaluating counts.
-/

namespace MajorityChord

variable {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]

def ready (s : List α) (x : α) : Bool := s.all fun a => decide (¬ r a x)

def generate : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | k+1, s => (s.filter (ready r s)).flatMap fun x =>
    (generate k (s.erase x)).map (List.cons x)

theorem generate_nodup {s : List α} (hs : s.Nodup) (k : ℕ) :
    (generate r k s).Nodup := by
  induction k generalizing s with
  | zero => simp [generate]
  | succ k ih =>
    rw [generate, List.nodup_flatMap]
    constructor
    · intro a _
      exact (ih (hs.erase a)).map (fun _ _ h => (List.cons.inj h).2)
    · apply List.Pairwise.imp _ (hs.filter (ready r s))
      intro a b hab L ha hb
      obtain ⟨A,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨B,_,e⟩ := List.mem_map.mp hb
      exact hab (List.cons.inj e).1.symm

def LegalOn (r : α → α → Prop) (L : List α) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, r a b → L.idxOf a < L.idxOf b

omit [DecidableRel r] in
theorem legal_cons {x : α} {L : List α} (hx : x ∉ L) :
    LegalOn r (x :: L) ↔ (∀ a ∈ x :: L, ¬ r a x) ∧ LegalOn r L := by
  constructor
  · intro h
    constructor
    · intro a ha hr
      have e := h a ha x (by simp) hr
      simp at e
    · intro a ha b hb hr
      have e := h a (by simp [ha]) b (by simp [hb]) hr
      have xa : x ≠ a := fun h => hx (h.symm ▸ ha)
      have xb : x ≠ b := fun h => hx (h.symm ▸ hb)
      simpa only [List.idxOf_cons_ne L xa, List.idxOf_cons_ne L xb, Nat.succ_lt_succ_iff] using e
  · rintro ⟨hmin,hl⟩ a ha b hb hr
    have xb : x ≠ b := by rintro rfl; exact hmin a ha hr
    rw [List.idxOf_cons_ne L xb]
    by_cases xa : x = a
    · subst a
      simp
    rw [List.idxOf_cons_ne L xa]
    exact Nat.succ_lt_succ (hl a (List.mem_cons.mp ha |>.resolve_left (Ne.symm xa))
      b (List.mem_cons.mp hb |>.resolve_left xb.symm) hr)

theorem mem_generate {s L : List α} {k : ℕ} (hs : s.Nodup) (hk : s.length = k) :
    L ∈ generate r k s ↔ L.Perm s ∧ LegalOn r L := by
  induction k generalizing s L with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp hk
    subst s
    simp only [generate, List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨.refl _, by simp [LegalOn]⟩, fun h => h.1.eq_nil⟩
  | succ k ih =>
    rw [generate, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,hL⟩
      obtain ⟨hx,hr⟩ := List.mem_filter.mp hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hL
      have hk' : (s.erase x).length = k := by rw [List.length_erase_of_mem hx, hk]; rfl
      obtain ⟨hp,hl⟩ := (ih (hs.erase x) hk').mp ht
      have perm := (hp.cons x).trans (List.perm_cons_erase hx).symm
      have hn := (List.nodup_cons.mp (perm.nodup_iff.mpr hs)).1
      refine ⟨perm, (legal_cons r hn).mpr ⟨?_,hl⟩⟩
      intro a ha
      exact of_decide_eq_true (List.all_eq_true.mp hr a (perm.mem_iff.mp ha))
    · rintro ⟨hp,hl⟩
      cases L with
      | nil => have := hp.length_eq; simp [hk] at this
      | cons x t =>
        have hx := hp.mem_iff.mp (List.mem_cons_self (a := x) (l := t))
        have hn := (List.nodup_cons.mp (hp.nodup_iff.mpr hs)).1
        obtain ⟨hr,hl'⟩ := (legal_cons r hn).mp hl
        have hk' : (s.erase x).length = k := by rw [List.length_erase_of_mem hx, hk]; rfl
        refine ⟨x,List.mem_filter.mpr ⟨hx,?_⟩, List.mem_map.mpr ⟨t,?_,rfl⟩⟩
        · exact List.all_eq_true.mpr fun a ha => decide_eq_true (hr a (hp.mem_iff.mpr ha))
        · exact (ih (hs.erase x) hk').mpr
            ⟨(hp.trans (List.perm_cons_erase hx)).cons_inv,hl'⟩

variable [Fintype α] {s : List α}
theorem extensions_eq (hs : Listing s) :
    extensions r = (generate r s.length s).toFinset := by
  ext L
  rw [mem_extensions, List.mem_toFinset, mem_generate r hs.nodup rfl]
  constructor
  · rintro ⟨hL,hr⟩
    exact ⟨(List.perm_ext_iff_of_nodup hL.nodup hs.nodup).mpr
      (fun a => iff_of_true (hL.full a) (hs.full a)), fun a _ b _ => hr a b⟩
  · rintro ⟨hp,hr⟩
    have hf : ∀ a, a ∈ L := fun a => hp.mem_iff.mpr (hs.full a)
    exact ⟨⟨hp.nodup_iff.mpr hs.nodup,hf⟩,fun a b => hr a (hf a) b (hf b)⟩

theorem size_eq (hs : Listing s) :
    (extensions r).card = (generate r s.length s).length := by
  rw [extensions_eq r hs, List.toFinset_card_of_nodup (generate_nodup r hs.nodup _)]

theorem filter_count (hs : Listing s) (p : List α → Prop) [DecidablePred p] :
    ((extensions r).filter p).card =
      ((generate r s.length s).filter fun L => decide (p L)).length := by
  rw [extensions_eq r hs, ← List.toFinset_card_of_nodup ((generate_nodup r hs.nodup _).filter
    (fun L => decide (p L))), List.toFinset_filter]
  simp

theorem votes_eq (hs : Listing s) (x y : α) :
    votes r x y = ((generate r s.length s).filter fun L => decide (L.idxOf x < L.idxOf y)).length :=
  filter_count r hs _

theorem finListing (n : ℕ) : Listing (List.finRange n) :=
  ⟨List.nodup_finRange _, fun x => List.mem_finRange x⟩

end MajorityChord
