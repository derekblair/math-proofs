import MathProofs.TropicalTSP.Density
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Powerset

/-! The same representation covers paths and cycles. For a cycle the
start is also the end and fixes rotation. Reversal is not identified. -/
noncomputable section
namespace TSP
open Finset
open scoped Classical
variable {V : Type} {s t : V} {S : Finset V} {l r : List V}

def orders (S : Finset V) := S.toList.permutations.toFinset

lemma order_iff : l ∈ orders S ↔ (l : Multiset V) = S.val := by
  simp only [orders,List.mem_toFinset,List.mem_permutations,← Multiset.coe_eq_coe,coe_toList]

lemma order_spec : l ∈ orders S ↔ l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ S := by
  rw [order_iff]
  constructor
  · intro h
    exact ⟨show (l : Multiset V).Nodup from h.symm ▸ S.nodup,fun a => by
      change a ∈ (l : Multiset V) ↔ a ∈ S.val
      rw [h]⟩
  · rintro ⟨h,e⟩
    rw [← coe_toList S,Multiset.coe_eq_coe]
    exact (List.perm_ext_iff_of_nodup h S.nodup_toList).mpr (by simpa using e)

lemma order_length (hl : l ∈ orders S) : l.length = S.card := by
  simpa using congrArg Multiset.card (order_iff.mp hl)

lemma orders_card (S : Finset V) : (orders S).card = S.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations,length_toList]

def walk (s t : V) : List V → List (Arc V)
  | [] => [(s,t)]
  | x::xs => (s,x) :: walk x t xs

lemma walk_append (s t x : V) (l r : List V) :
    walk s t (l ++ x::r) = walk s x l ++ walk x t r := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [walk,ih]

lemma tails (s t : V) (l : List V) : (walk s t l).map Prod.fst = s::l := by
  induction l generalizing s <;> simp [walk, *]

lemma heads (s t : V) (l : List V) : (walk s t l).map Prod.snd = l ++ [t] := by
  induction l generalizing s <;> simp [walk, *]

lemma distinct_rows (hs : s ∉ S) (hl : l ∈ orders S) :
    ((walk s t l).map Prod.fst).Nodup := by
  rw [tails,List.nodup_cons]
  exact ⟨fun h => hs ((order_spec.mp hl).2 _ |>.mp h),(order_spec.mp hl).1⟩

lemma distinct_cols (ht : t ∉ S) (hl : l ∈ orders S) :
    ((walk s t l).map Prod.snd).Nodup := by
  rw [heads,List.nodup_append]
  refine ⟨(order_spec.mp hl).1,by simp,?_⟩
  intro a ha b hb
  obtain rfl := List.mem_singleton.mp hb
  rintro rfl
  exact ht ((order_spec.mp hl).2 _ |>.mp ha)

def routes (s t : V) (S : Finset V) : Family V :=
  (orders S).image (fun l => (walk s t l : Bag V))

lemma mem_routes {m : Bag V} : m ∈ routes s t S ↔
    ∃ l ∈ orders S, (walk s t l : Bag V) = m := mem_image

lemma routes_uniform (hs : s ∉ S) (t : V) :
    Tree.UniformSize (routes s t S) (S.card+1) := by
  intro m hm
  obtain ⟨l,hl,rfl⟩ := mem_routes.mp hm
  exact ⟨by simpa [order_length hl] using congrArg List.length (tails s t l),
    List.Nodup.of_map _ (distinct_rows hs hl)⟩

/-- At any shared row (or column), if either arc is in the fixed
context the two arcs must be identical. -/
def Agree (C : Bag V) (key : Arc V → V) (u v : List (Arc V)) :=
  ∀ a ∈ u, ∀ b ∈ v, key a = key b → a = b ∨ (a ∉ C ∧ b ∉ C)

lemma compatible {C : Bag V} {key : Arc V → V} {u v : List (Arc V)}
    (hu : (u.map key).Nodup) (hv : (v.map key).Nodup)
    (cu : C ⊆ (u : Bag V)) (cv : C ⊆ (v : Bag V)) : Agree C key u v := by
  intro a ha b hb e
  by_cases h : a ∈ C
  · exact .inl (List.inj_on_of_nodup_map hv (cv h) hb e)
  by_cases j : b ∈ C
  · exact .inl (List.inj_on_of_nodup_map hu ha (cu j) e)
  exact .inr ⟨h,j⟩

def readHeads (C : Bag V) (u : List (Arc V)) :=
  (u.filter fun a => decide (a ∉ C)).map Prod.snd

lemma read_cons (C : Bag V) (a : Arc V) (u : List (Arc V)) :
    readHeads C (a::u) = if a ∈ C then readHeads C u else a.2 :: readHeads C u := by
  by_cases h : a ∈ C <;> simp [readHeads,h]

lemma decode {C : Bag V} (len : l.length = r.length)
    (h : Agree C Prod.fst (walk s t l) (walk s t r))
    (e : readHeads C (walk s t l) = readHeads C (walk s t r)) : l = r := by
  induction l generalizing r s with
  | nil => simpa using len.symm
  | cons x l ih =>
    cases r with
    | nil => simp at len
    | cons y r =>
      simp only [walk] at h e
      have a := h _ List.mem_cons_self _ List.mem_cons_self rfl
      rw [read_cons,read_cons] at e
      have ex : x = y := by
        rcases a with a|⟨ax,ay⟩
        · exact congrArg Prod.snd a
        · rw [ite_eq_right ax,ite_eq_right ay] at e
          exact (List.cons.inj e).1
      subst y
      congr 1
      apply ih (s := x) (by simpa using len)
      · exact fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      · split at e
        · exact e
        · exact (List.cons.inj e).2

lemma routes_card (hs : s ∉ S) (t : V) : (routes s t S).card = S.card.factorial := by
  rw [routes,← orders_card,card_image_iff]
  intro l hl r hr he
  change (walk s t l : Bag V) = ↑(walk s t r) at he
  have empty (u : List (Arc V)) (C : Bag V) (e : (u : Bag V) = C) :
      readHeads C u = [] := by
    subst C
    simp [readHeads,List.filter_eq_nil_iff]
  exact decode ((order_length hl).trans (order_length hr).symm)
    (compatible (distinct_rows hs hl) (distinct_rows hs hr) (C := ↑(walk s t l))
      (fun _ h => h) (by rw [he]; exact fun _ h => h))
    ((empty _ _ rfl).trans (empty _ _ he.symm).symm)

end TSP
