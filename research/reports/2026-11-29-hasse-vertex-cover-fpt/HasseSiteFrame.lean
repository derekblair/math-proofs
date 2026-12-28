import HasseFlowSite

/-! The frame rule at a single compiled address. This includes
addresses in the middle of a routine, before the flow returns. -/
namespace HasseCounting.Stack

variable {K L M : Type} [DecidableEq K] {a : K}

private theorem relabel_avoids (c : Code K L) (g : L → M) :
    (c.mount (fun k => k) g).avoids a = c.avoids a := by
  induction c with
  | jump | halt => rfl
  | put k b q ih => simp only [Code.mount, Code.avoids, ih]
  | take k f ih => simp only [Code.mount, Code.avoids, ih]

theorem Flow.code_avoids (p : Flow K) (hp : p.Avoids a) (ι : p.Lbl → L)
    (n : L) (x : p.Lbl) : (p.code ι n x).avoids a = true := by
  induction p generalizing n with
  | nop => exact x.elim
  | step c =>
    rw [code, relabel_avoids]
    exact hp
  | seq p q left right =>
    change p.Lbl ⊕ q.Lbl at x
    cases x with
    | inl i => exact left hp.1 (fun y => ι (.inl y)) (q.entry (fun y => ι (.inr y)) n) i
    | inr j => exact right hp.2 (fun y => ι (.inr y)) n j
  | test c p q left right =>
    change Unit ⊕ (p.Lbl ⊕ q.Lbl) at x
    rcases x with u | (i | j)
    · rw [code, relabel_avoids]
      exact hp.1
    · exact left hp.2.1 (fun y => ι (.inr (.inl y))) n i
    · exact right hp.2.2 (fun y => ι (.inr (.inr y))) n j
  | loop c p body =>
    change Unit ⊕ p.Lbl at x
    cases x with
    | inl u =>
      rw [code, relabel_avoids]
      exact hp.1
    | inr i => exact body hp.2 (fun y => ι (.inr y)) (ι (.inl ())) i
  | @call S E _ _ r s k cont =>
    change S ⊕ (Σ e : E, (k e).Lbl) at x
    rcases x with i | ⟨e,j⟩
    · rw [code, relabel_avoids]
      exact hp.1 i
    · exact cont e (hp.2 e) (fun y => ι (.inr ⟨e,y⟩)) n j

theorem Site.preserves {p : Flow K} {P : Program K L} (site : Site P p)
    (hp : p.Avoids a) (x : p.Lbl) (s : Store K) :
    (execute (P (site.addr x)) s).2 a = s a := by
  rw [site.placed]
  exact (execute_avoids (p.code_avoids hp site.addr site.next x) s []).2

end HasseCounting.Stack
