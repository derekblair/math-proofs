import MathProofs.SchreierDipole.Window

/-! Exhaust every pair of pre-edge vertices. A hint selects a translate
of a listed collision row. Both signs are accepted. -/
namespace SchreierDipole.Affine

def contrasts (p : Point) : List Point → List Pack
  | [] => []
  | q::l =>
    if p.right == q.right && p.site == q.site then
      p.row.pack.plus q.row.pack.minus :: contrasts p l
    else contrasts p l

def pairs : List Point → List Pack
  | [] => []
  | p::l => contrasts p l ++ pairs l

def compareRows (a b : Pack) : Bool := a.agrees b || a.agrees b.minus

def matchesAll (rows : List Row) : List Pack → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | a::l, (i,j)::t =>
    compareRows a ((rows[i]?.getD Row.zero).pack.shift (8*j)) && matchesAll rows l t

variable {F : Type*} [AddCommGroup F] {d : Shape}

theorem equal_zero (v : Values F) {x : F} {a : Pack} {r : Row} {j : ℕ}
    (ha : Pack.Valid v.f a x) (h : compareRows a (r.pack.shift (8*j))) :
    x = 0 ↔ r.val v.f = 0 := by
  have hr := (r.valid v.f).shift _ _ (v.shifted j)
  rcases Bool.or_eq_true_iff.mp h with he | he
  · rw [ha.eq hr he, map_eq_zero_iff _ (j • v.T).injective]
  · rw [ha.eq hr.minus he, neg_eq_zero, map_eq_zero_iff _ (j • v.T).injective]

theorem matches_sound (v : Values F) {rows : List Row} (hr : ∀ r ∈ rows, r.val v.f ≠ 0)
    {l : List Pack} {t : List (ℕ × ℕ)} (len : ∀ ij ∈ t, ij.1 < rows.length)
    (h : matchesAll rows l t) : ∀ a ∈ l, ¬Pack.Valid v.f a 0 := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    match t with
    | [] => simp [matchesAll] at h
    | (i,j)::t =>
      simp only [List.forall_mem_cons] at len
      simp only [matchesAll, Bool.and_eq_true, List.forall_mem_cons] at h ⊢
      refine ⟨fun ha => ?_, ih len.2 h.2⟩
      have hi : i < rows.length := len.1
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at h
      exact hr _ (List.getElem_mem hi) ((equal_zero v ha h.1).mp rfl)

universe u

namespace Point
variable {S M : Type u} [AddCommGroup M] {E : Vertex S → Vertex S → Prop}
    {v : Values M} (w : Window E d v)

theorem contrast_mem {p q : Point} {l : List Point} (h : q ∈ l)
    (b : p.right = q.right) (i : p.site = q.site) :
    p.row.pack.plus q.row.pack.minus ∈ contrasts p l := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · simp [contrasts,b,i]
    · rw [contrasts]
      split
      · exact List.mem_cons_of_mem _ (ih hh)
      · exact ih hh

theorem distinct {l : List Point} (ha : ∀ p ∈ l, d.allowed p.right p.site)
    (h : ∀ a ∈ pairs l, ¬Pack.Valid v.f a 0) : (l.map (read w)).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.forall_mem_cons] at ha
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih ha.2 (fun a hh => h a (List.mem_append_right _ hh))⟩
    intro mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    obtain ⟨b,hs⟩ := Prod.mk.inj eq.symm
    obtain ⟨i,hf⟩ := w.sep ha.1 (b.symm ▸ ha.2 q hq) hs
    apply h _ (List.mem_append_left _ (contrast_mem hq b i))
    simpa only [hf, add_neg_cancel] using (p.row.valid v.f).plus (q.row.valid v.f).minus

end Point

def Step (d : Shape) (e : Row) (rows : List Row) : Prop :=
  ∀ b : Bad.{u} d, e.val b.v.f = 0 → ¬(∀ r ∈ rows, r.val b.v.f ≠ 0)

def word (d : Shape) (start : ℕ) (l : List Point) (z e : Row) (j : ℕ)
    (rows : List Row) (t : List (ℕ × ℕ)) (k : ℕ) : Bool :=
  let pts := (⟨false,start,.zero⟩ : Point) :: l
  decide (2 ≤ k) && pts.length == 2^k && Point.path d ⟨false,start,z⟩ pts &&
  compareRows z.pack (e.pack.shift (8*j)) &&
  t.all (fun ij => decide (ij.1 < rows.length)) && matchesAll rows (pairs pts) t

theorem step_of_word {d : Shape} {e : Row} {rows : List Row}
    (start : ℕ) (l : List Point) (z : Row) (j : ℕ) (t : List (ℕ × ℕ)) (k : ℕ)
    (h : word d start l z e j rows t k) : Step.{u} d e rows := by
  intro b he hr
  simp only [word, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hk,hl⟩,hw⟩,hz⟩,ht⟩,hm⟩ := h
  have closed := (equal_zero b.v (z.valid _) hz).mpr he
  have w := Point.walk b.w hw
  have same : Point.read b.w ⟨false,start,z⟩ = Point.read b.w ⟨false,start,.zero⟩ := by
    simp [Point.read,closed]
    simp [Row.val,Row.zero]
  rw [same] at w
  exact b.no ⟨k,hk,_,_,w,Point.distinct b.w (Point.allowed hw)
    (matches_sound b.v hr ht hm), by rw [List.length_map]; exact hl⟩

end SchreierDipole.Affine
