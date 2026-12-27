import MathProofs.HasseJump.CountSeed
import MathProofs.HasseJump.ExtremaCache

/-! # Dense numerical words for weak orders and free slots

Stride one gives a vector of ranks. At stride two the low bit is
independent of the rank. A single filter tests both kinds of words,
including the unique empty word. No ordering of a finite set is needed.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open CountProgram.Targets (classCount classCount_eq)
open Sheets SignedBags URMTreewidth Finset

def lower (l : List ℕ) (x : ℕ) := classCount (l.filter fun y => decide (y < x))

def dense (l : List ℕ) := l.all fun x => decide (lower l x = x)

def ranks (d : ℕ) (l : List ℕ) := l.map fun x => x / d

def catalogue (d p : ℕ) :=
  (vecs (d*p) p).filter fun l => dense (ranks d l)

def rows (n p : ℕ) :=
  (List.range (n+1)).flatMap fun j => (catalogue 2 p).map (List.cons j)

private theorem prepend_nd (m : ℕ) (t : List (List ℕ)) (h : t.Nodup) :
    ((List.range m).flatMap fun j => t.map (List.cons j)).Nodup := by
  refine nodup_flatMap _ _ List.nodup_range
    (fun j _ => h.map (fun _ _ e => (List.cons.inj e).2)) ?_
  intro i _ j _ ne a ha b hb
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  exact fun e => ne (List.cons.inj e).1

private theorem vecs_nd (m p : ℕ) : (vecs m p).Nodup := by
  induction p with
  | zero => simp [vecs]
  | succ p ih => exact prepend_nd _ _ ih

theorem catalogue_nd (d p : ℕ) : (catalogue d p).Nodup := (vecs_nd _ _).filter _

theorem rows_nd (n p : ℕ) : (rows n p).Nodup := prepend_nd _ _ (catalogue_nd _ _)

theorem catalogue_mem {d p : ℕ} {l : List ℕ} :
    l ∈ catalogue d p ↔ (l.length = p ∧ ∀ x ∈ l, x < d*p) ∧ dense (ranks d l) = true := by
  rw [catalogue,List.mem_filter,mem_vecs]

theorem rows_mem {n p : ℕ} {c : List ℕ} :
    c ∈ rows n p ↔ ∃ j < n+1, ∃ l ∈ catalogue 2 p, j :: l = c := by
  simp only [rows,List.mem_flatMap,List.mem_range,List.mem_map]

variable {V : Type} [DecidableEq V] {A : Finset V} {xs : List V}

theorem lower_map (set : xs.toFinset = A) (f : V → ℕ) (x : ℕ) :
    lower (xs.map f) x = ((A.filter fun i => f i < x).image f).card := by
  rw [lower,classCount_eq]
  apply congrArg Finset.card
  ext y
  simp only [List.mem_toFinset,List.mem_filter,List.mem_map,decide_eq_true_eq,
    mem_image,mem_filter,← set]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,lt⟩
    exact ⟨i,⟨hi,lt⟩,rfl⟩
  · rintro ⟨i,⟨hi,lt⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,lt⟩

theorem lower_rank (set : xs.toFinset = A) (f : V → ℕ) {i : V} (hi : i ∈ A) :
    lower (xs.map f) (f i) = rank (compress A f) i := by
  have cmp := compressed A f
  have eq : (A.filter fun j => f j < f i) =
      A.filter fun j => rank (compress A f) j < rank (compress A f) i :=
    filter_congr fun _ hj => cmp.lt hj hi
  have h := (cmp.sub (filter_subset (fun j => f j < f i) A)).card
  rw [lower_map set,h,eq,lower_card _ hi]

theorem dense_rank (set : xs.toFinset = A) (w : WeakOrder A) :
    dense (xs.map (rank w)) = true := by
  rw [dense,List.all_eq_true]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have m : i ∈ A := by rw [← set]; exact List.mem_toFinset.mpr hi
  rw [decide_eq_true_eq,lower_map set,lower_card w m]

theorem rank_lt_size (w : WeakOrder A) {i : V} (hi : i ∈ A) :
    rank w i < A.card := by
  have m := mem_image_of_mem (rank w) hi
  have h : (A.image (rank w)).card ≤ A.card := card_image_le
  rw [image_rank] at m h
  rw [card_range] at h
  exact lt_of_lt_of_le (mem_range.mp m) h

def lookup (xs : List V) (l : List ℕ) (i : V) := l.getD (xs.idxOf i) 0

theorem lookup_map {i : V} (hi : i ∈ xs) (f : V → ℕ) :
    lookup xs (xs.map f) i = f i := by
  have pos := List.idxOf_lt_length_iff.mpr hi
  rw [lookup,getD_of_lt _ (by rw [List.length_map]; exact pos),List.getElem_map,
    List.getElem_idxOf pos]

theorem map_lookup (nd : xs.Nodup) {l : List ℕ} (len : l.length = xs.length) :
    xs.map (lookup xs l) = l := by
  apply List.ext_getElem
  · rw [List.length_map,len]
  intro j hj hl
  have h : j < xs.length := by simpa only [List.length_map] using hj
  rw [List.getElem_map,lookup,nd.idxOf_getElem _ h,getD_of_lt _ hl]

theorem dense_lookup (set : xs.toFinset = A) (nd : xs.Nodup) {l : List ℕ}
    (len : l.length = xs.length) (ok : dense l = true) :
    xs.map (rank (compress A (lookup xs l))) = l := by
  have eq := map_lookup nd len
  rw [dense,List.all_eq_true] at ok
  refine Eq.trans (List.map_congr_left ?_) eq
  intro i hi
  have m : i ∈ A := by rw [← set]; exact List.mem_toFinset.mpr hi
  have mem : lookup xs l i ∈ l := by
    have t := List.mem_map_of_mem (f := lookup xs l) hi
    rw [eq] at t
    exact t
  rw [← lower_rank set _ m,eq]
  exact of_decide_eq_true (ok _ mem)

end HasseJump.Clique.Slots.Syntax.Compiler
