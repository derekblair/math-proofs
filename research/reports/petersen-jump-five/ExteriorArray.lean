namespace PetersenFivePump
open PetersenFiveMatching

/-- Each step outside the replaced strip, in traversal order. -/
def exteriorPairs (previous : Nat) : List (Nat×Nat) → List (Nat×Nat)
  | [] => [(previous,13)]
  | (a,b)::rest => (previous,a)::exteriorPairs b rest

def endpoints (q : List (Nat×Nat)) : List Nat :=
  q.flatMap (fun e => [e.1,e.2])

theorem endpoints_exteriorPairs (v : Nat) (pairs : List (Nat×Nat)) :
    endpoints (exteriorPairs v pairs) = zipper v pairs := by
  induction pairs generalizing v with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a,b⟩
    simp [endpoints,exteriorPairs,zipper,← ih b]

theorem ordered_exterior_from_pair_values (E : Array Nat) (previous : Nat)
    (pairs : List (Nat×Nat))
    (correct : ∀ e∈exteriorPairs previous pairs, E[e.1]! = e.2) :
    exteriorSuccessors E previous pairs := by
  induction pairs generalizing previous with
  | nil => exact correct (previous,13) (by simp [exteriorPairs])
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    exact ⟨correct (previous,a) (by simp [exteriorPairs]),
      ih b (fun e he => correct e (by simp [exteriorPairs,he]))⟩

theorem fill_keeps_exterior_absent (pairs : List (Nat×Nat)) (E : Array Nat)
    (all : ∀ a∈endpoints pairs, a<E.size) (i : Nat) (hi : i<E.size)
    (absent : i∉endpoints pairs) :
    (fill E pairs)[i]! = E[i]! := by
  induction pairs generalizing E with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ia,ib,no⟩ : i≠a ∧ i≠b ∧ i∉endpoints rest := by
      simpa [endpoints] using absent
    have sa := all a (by simp [endpoints])
    have sb := all b (by simp [endpoints])
    have r := ih (place a b E) (by
      intro v hv
      rw [place_size]
      exact all v (by change v∈a::b::endpoints rest; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
      (by simpa [place_size]) no
    change (fill (place a b E) rest)[i]! = E[i]!
    rw [r,lookup_place sa sb hi,if_neg (Ne.symm ib),if_neg (Ne.symm ia)]

theorem fill_records_exterior_pairs (pairs : List (Nat×Nat)) (E : Array Nat)
    (unique : (endpoints pairs).Nodup)
    (all : ∀ a∈endpoints pairs, a<E.size) (a b : Nat)
    (present : (a,b)∈pairs) :
    (fill E pairs)[a]! = b ∧ (fill E pairs)[b]! = a := by
  induction pairs generalizing E with
  | nil => simp at present
  | cons e rest ih =>
    obtain ⟨u,v⟩ := e
    have uq : (u::v::endpoints rest).Nodup := by simpa [endpoints] using unique
    have bounds (x : Nat) (hx:x∈endpoints rest) : x<E.size := by
      apply all
      unfold endpoints at hx ⊢
      simp [hx]
    have su := all u (by simp [endpoints])
    have sv := all v (by simp [endpoints])
    have c' : (a,b)=(u,v) ∨ (a,b)∈rest := List.mem_cons.mp present
    rcases c' with same|ha
    · cases same
      obtain ⟨aMem,rMem⟩ := List.nodup_cons.mp uq
      obtain ⟨bMem,_⟩ := List.nodup_cons.mp rMem
      have ne : a≠b := fun h => aMem (by simp [h])
      have noA : a∉endpoints rest := fun h => aMem (by simp [h])
      change (fill (place a b E) rest)[a]! = b ∧ (fill (place a b E) rest)[b]! = a
      have keep (i : Nat) (ib : i<E.size) (it : i∉endpoints rest) :
          (fill (place a b E) rest)[i]! = (place a b E)[i]! := by
        apply fill_keeps_exterior_absent rest (place a b E)
        · intro x xx; simpa [place_size] using bounds x xx
        · simpa [place_size] using ib
        · exact it
      rw [keep a su noA,keep b sv bMem,lookup_place su sv su,lookup_place su sv sv]
      simp [ne,Ne.symm ne]
    · exact ih (place u v E) (List.nodup_cons.mp (List.nodup_cons.mp uq).2).2
        (fun z hz => by simpa [place_size] using bounds z hz) ha

theorem build_ordered_exterior (pairs : List (Nat×Nat))
    (distinct : (zipper 12 pairs).Nodup) (bound : ∀ i∈zipper 12 pairs, i<14) :
    let E := fill (Array.replicate 14 14) (exteriorPairs 12 pairs)
    exteriorSuccessors E 12 pairs ∧
    ∀ e∈exteriorPairs 12 pairs, E[e.1]! = e.2 ∧ E[e.2]! = e.1 := by
  dsimp only
  have every : ∀ e∈exteriorPairs 12 pairs,
      (fill (Array.replicate 14 14) (exteriorPairs 12 pairs))[e.1]! = e.2 ∧
      (fill (Array.replicate 14 14) (exteriorPairs 12 pairs))[e.2]! = e.1 := by
    intro e he
    exact fill_records_exterior_pairs _ _ (by simpa [endpoints_exteriorPairs] using distinct)
      (by simpa [endpoints_exteriorPairs] using bound) e.1 e.2 he
  exact ⟨ordered_exterior_from_pair_values _ _ _ (fun e he => (every e he).1),every⟩

#print axioms build_ordered_exterior
end PetersenFivePump

namespace PetersenFivePump
open PetersenFiveMatching

private theorem endpoint_pair_distinct {z : List (Nat×Nat)} (u : (endpoints z).Nodup)
    {e : Nat×Nat} (h : e∈z) : e.1≠e.2 := by
  induction z with
  | nil => contradiction
  | cons a as ih =>
    change (a.1::a.2::endpoints as).Nodup at u
    rcases List.mem_cons.mp h with rfl|h
    · exact fun k => (List.nodup_cons.mp u).1 (by simp [k])
    · exact ih (List.nodup_cons.mp (List.nodup_cons.mp u).2).2 h

private theorem mem_endpoints {z : List (Nat×Nat)} {i : Nat} :
    i∈endpoints z ↔ ∃ e∈z, i=e.1 ∨ i=e.2 := by
  unfold endpoints
  simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]

private theorem zipper_length (v : Nat) (p : List (Nat×Nat)) :
    (zipper v p).length=2*p.length+2 := by
  induction p generalizing v with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [zipper,List.length_cons,ih]
    omega

/-- The finite checker enumerates the symmetric matching represented by a
simple ordered traversal of all active ports and the two terminals. -/
theorem exterior_from_order_is_enumerated (M : Array Nat) (pairs : List (Nat×Nat))
    (unique : (zipper 12 pairs).Nodup) (mid : interiorPairs M pairs)
    (all : ∀ i, i∈zipper 12 pairs ↔ supported M i) :
    let X := (List.range 12).filter (fun i => decide (M[i]!<B))
    ∃ E∈perfect 7 (X++[12,13]) (Array.replicate 14 14),
      joins M E 8 12 X.length=true ∧ explicitRoute M E=true ∧
      (∀ e∈exteriorPairs 12 pairs, E[e.1]! = e.2 ∧ E[e.2]! = e.1) := by
  dsimp only
  let X := (List.range 12).filter (fun i => decide (M[i]!<B))
  let A := X++[12,13]
  have xsmall : ∀ i∈X, i<12 := by
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  have nodup : A.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range.filter _,by decide,?_⟩
    intro a ax b bx
    have z := xsmall a ax
    simp at bx
    omega
  have eqmem (i : Nat) : i∈A ↔ i∈zipper 12 pairs := by
    rw [all]
    constructor
    · intro h
      rcases List.mem_append.mp h with hx|ht
      · obtain ⟨hr,hd⟩ := List.mem_filter.mp hx
        exact Or.inl ⟨List.mem_range.mp hr,of_decide_eq_true hd⟩
      · exact Or.inr (by simpa using ht)
    · rintro (hs|ht)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_range.mpr hs.1,decide_eq_true hs.2⟩)
      · exact List.mem_append_right _ (by simpa using ht)
  have alen : A.length≤14 := by
    have h := List.length_filter_le (fun i => decide (M[i]!<B)) (List.range 12)
    simp only [List.length_range] at h
    change X.length≤12 at h
    change (X++[12,13]).length≤14
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have asmall : ∀ i∈A, i<14 := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · have q:=xsmall i h; omega
    · simp at h; omega
  let Q := exteriorPairs 12 pairs
  have ep (i : Nat) : i∈endpoints Q ↔ i∈A := by
    rw [show endpoints Q = zipper 12 pairs from endpoints_exteriorPairs 12 pairs]
    exact (eqmem i).symm
  have epnd : (endpoints Q).Nodup := by simpa [Q,endpoints_exteriorPairs] using unique
  let E₀ := fill (Array.replicate 14 14) Q
  have value : ∀ e∈Q, E₀[e.1]! = e.2 ∧ E₀[e.2]! = e.1 := by
    intro e he
    apply fill_records_exterior_pairs Q _ epnd (fun i h => by simpa using asmall i ((ep i).mp h)) _ _ he
  let f : Nat → Nat := (E₀[·]!)
  have fv : ∀ i∈A, f i∈A ∧ f (f i)=i ∧ f i≠i := by
    intro i hi
    obtain ⟨e,he,h⟩ := mem_endpoints.mp ((ep i).mpr hi)
    obtain ⟨x,y⟩ := value e he
    have ne := endpoint_pair_distinct epnd he
    have aMem := (ep e.1).mp (mem_endpoints.mpr ⟨e,he,Or.inl rfl⟩)
    have bMem := (ep e.2).mp (mem_endpoints.mpr ⟨e,he,Or.inr rfl⟩)
    change f e.1=e.2 at x
    change f e.2=e.1 at y
    rcases h with rfl|rfl
    · exact ⟨x.symm ▸ bMem,by rw [x,y],by simpa [x] using Ne.symm ne⟩
    · exact ⟨y.symm ▸ aMem,by rw [y,x],by simpa [y] using ne⟩
  obtain ⟨E,enum,read⟩ := every_exterior_array f 7 A (Array.replicate 14 14) nodup (by omega)
    (fun i h => by simpa using asmall i h) (fun i h => (fv i h).1)
    (fun i h => (fv i h).2.1) (fun i h => (fv i h).2.2)
  have es : ∀ e∈Q, E[e.1]! = e.2 ∧ E[e.2]! = e.1 := by
    intro e he
    have aMem := (ep e.1).mp (mem_endpoints.mpr ⟨e,he,Or.inl rfl⟩)
    have bMem := (ep e.2).mp (mem_endpoints.mpr ⟨e,he,Or.inr rfl⟩)
    exact ⟨(read e.1 aMem).trans (value e he).1,(read e.2 bMem).trans (value e he).2⟩
  have success := ordered_exterior_from_pair_values E 12 pairs (fun e h => (es e h).1)
  have perm := (List.perm_ext_iff_of_nodup nodup unique).mpr eqmem
  have len := perm.length_eq
  rw [zipper_length] at len
  change (X++[12,13]).length=2*pairs.length+2 at len
  have exactLen : X.length=2*pairs.length := by simpa using len
  have fb : pairs.length<8 := by
    change (X++[12,13]).length≤14 at alen
    simp only [List.length_append,List.length_cons,List.length_nil] at alen
    omega
  exact ⟨E,enum,by rw [exactLen]; exact joins_of_ordered_cut M E pairs 12 8 fb mid success,
    explicit_of_ordered_cut M E pairs fb mid success (fun i h => (all i).mpr h),es⟩

#print axioms exterior_from_order_is_enumerated
end PetersenFivePump
