import MathProofs.TropicalTSP.Routes

/-! Fix the arcs contributed by the rest of the formula. List the
destinations of the missing arcs in reverse traversal order. The first
symbol is forced by tracing the common suffix backwards. -/
noncomputable section
namespace TSP
open Finset
open scoped Classical

variable {V : Type} {s t : V} {S : Finset V} {l r : List V} {C : Bag V}

def code (C : Bag V) (s t : V) (l : List V) := (readHeads C (walk s t l)).reverse

lemma code_step (C : Bag V) (s t x : V) (l : List V) :
    code C s t (l ++ [x]) =
      if (x,t) ∈ C then code C s x l else t :: code C s x l := by
  unfold code
  rw [walk_append]
  by_cases h : (x,t) ∈ C <;> simp [walk,readHeads,List.filter_append,h]

lemma pinned (len : l.length = r.length)
    (h : Agree C Prod.snd (walk s t l) (walk s t r)) :
    (code C s t l).head? = (code C s t r).head? := by
  induction l using List.reverseRecOn generalizing r t with
  | nil =>
    have hr : r = [] := by simpa using len.symm
    rw [hr]
  | append_singleton l x ih =>
    cases r using List.reverseRecOn with
    | nil => simp at len
    | append_singleton r y =>
      rw [walk_append,walk_append] at h
      have a := h (x,t) (by simp [walk]) (y,t) (by simp [walk]) rfl
      rw [code_step,code_step]
      rcases a with a|⟨ax,ay⟩
      · have e : x = y := congrArg Prod.fst a
        subst y
        split
        · apply ih (by simpa using len)
          exact fun a ha b hb => h a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
        · rfl
      · rw [ite_eq_right ax,ite_eq_right ay]
        rfl

lemma code_bag {m : Bag V} (hl : (walk s t l : Bag V) = m+C)
    (hn : (walk s t l).Nodup) :
    (code C s t l : Multiset V) = m.map Prod.snd := by
  have nd : (m+C).Nodup := hl ▸ (show (walk s t l : Bag V).Nodup from hn)
  have h₁ : m.filter (fun e => e ∉ C) = m :=
    Multiset.filter_eq_self.mpr fun _ he =>
      Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 he
  have h₂ : C.filter (fun e => e ∉ C) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ he nh => nh he
  rw [code,Multiset.coe_reverse,readHeads,← Multiset.map_coe]
  have e : ((walk s t l).filter fun a => decide (a ∉ C) : Bag V) = m := by
    change Multiset.filter (fun a => a ∉ C) (walk s t l : Bag V) = m
    rw [hl,Multiset.filter_add,h₁,h₂,add_zero]
  rw [e]

lemma same_cols {m n : Bag V} (hl : l ∈ orders S) (hr : r ∈ orders S)
    (el : (walk s t l : Bag V) = m+C) (er : (walk s t r : Bag V) = n+C) :
    m.map Prod.snd = n.map Prod.snd := by
  apply add_right_cancel (b := C.map Prod.snd)
  rw [← Multiset.map_add,← Multiset.map_add,← el,← er,
    Multiset.map_coe,Multiset.map_coe,heads,heads,← Multiset.coe_add,← Multiset.coe_add,
    order_iff.mp hl,order_iff.mp hr]

lemma tail_perm {u v : List V} (hp : u.Perm v) (hh : u.head? = v.head?) :
    u.tail.Perm v.tail := by
  cases u <;> cases v <;> simp_all

lemma eq_of_head_tail {u v : List V} (hh : u.head? = v.head?) (ht : u.tail = v.tail) :
    u = v := by
  cases u <;> cases v <;> simp_all

theorem capacity (hs : s ∉ S) (ht : t ∉ S) : Capacity (routes s t S) := by
  intro C F d h
  by_cases hF : F.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hF]
  obtain ⟨m₀,h₀⟩ := hF
  have pick (m : Bag V) (hm : m ∈ F) := mem_routes.mp (h m hm).2
  choose! L hl he using pick
  have cu (m) (hm : m ∈ F) : C ⊆ (walk s t (L m) : Bag V) := by
    rw [he m hm]
    exact fun _ ha => Multiset.mem_add.mpr (.inr ha)
  let f := fun m => code C s t (L m)
  have same (m) (hm : m ∈ F) (n) (hn : n ∈ F) : (f m).head? = (f n).head? :=
    pinned ((order_length (hl m hm)).trans (order_length (hl n hn)).symm)
      (compatible (distinct_cols ht (hl m hm)) (distinct_cols ht (hl n hn)) (cu m hm) (cu n hn))
  have bag (m) (hm : m ∈ F) : (f m : Multiset V) = m.map Prod.snd :=
    code_bag (he m hm) (List.Nodup.of_map _ (distinct_rows hs (hl m hm)))
  have len : (f m₀).length = d := by
    simpa [(h m₀ h₀).1] using congrArg Multiset.card (bag m₀ h₀)
  let B := (f m₀).tail.permutations.toFinset
  have bound : B.card ≤ (d-1).factorial := by
    simpa [List.length_permutations,len] using
      List.toFinset_card_le (f m₀).tail.permutations
  refine le_trans (card_le_card_of_injOn (fun m => (f m).tail) ?_ ?_) bound
  · intro m hm
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    apply tail_perm _ (same m hm m₀ h₀)
    rw [← Multiset.coe_eq_coe,bag m hm,bag m₀ h₀]
    exact same_cols (hl m hm) (hl m₀ h₀) (he m hm) (he m₀ h₀)
  · intro m hm n hn e
    have ex := eq_of_head_tail (same m hm n hn) e
    have eq : L m = L n :=
      decode ((order_length (hl m hm)).trans (order_length (hl n hn)).symm)
        (compatible (distinct_rows hs (hl m hm)) (distinct_rows hs (hl n hn)) (cu m hm) (cu n hn))
        (List.reverse_inj.mp ex)
    have em := he m hm
    rw [eq,he n hn] at em
    exact (add_right_cancel em).symm

end TSP
