import URMCodeLayout

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {I : Type} [Fintype I]

def digit (c : Code I) : Option I → ℕ
  | none => 0
  | some i => (c i).val

def keyList (xs : List (Option I)) (c : Code I) := xs.map (digit c)

variable [DecidableEq I]

def put (i : I) (v : Fin (Fintype.card I+1)) (c : Code I) : Code I :=
  fun j => if j = i then v else c j

/-- Expand one block per digit, with the suffix varying fastest. -/
def product (vs : List (Fin (Fintype.card I+1))) : List (Option I) → List (Code I)
  | [] => [fun _ => 0]
  | none :: xs => product vs xs
  | some i :: xs =>
    let tail := product vs xs
    vs.flatMap fun v => tail.map (put i v)

theorem product_covers (xs : List (Option I)) (c : Code I) :
    ∃ y ∈ product (indices (Fintype.card I+1)) xs, ∀ i, some i ∈ xs → y i = c i := by
  induction xs with
  | nil => exact ⟨fun _ => 0,by simp [product],by simp⟩
  | cons x xs ih =>
    obtain ⟨y,hy,agree⟩ := ih
    cases x with
    | none =>
      refine ⟨y,hy,fun i hi => agree i ?_⟩
      simpa using hi
    | some i =>
      refine ⟨put i (c i) y,List.mem_flatMap.mpr
        ⟨c i,index_mem _,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
      intro j hj
      by_cases h : j = i
      · simp [put,h]
      · rw [put,if_neg h]
        exact agree j (by simpa [h] using hj)

theorem put_key (xs : List (Option I)) (i : I) (fresh : i ∉ active xs)
    (v : Fin (Fintype.card I+1)) (c : Code I) :
    keyList (some i :: xs) (put i v c) = v.val :: keyList xs c := by
  have tail : keyList xs (put i v c) = keyList xs c := by
    apply List.map_congr_left
    intro x hx
    cases x with
    | none => rfl
    | some j =>
      have ne : j ≠ i := by
        intro h
        subst j
        exact fresh ((active_mem xs i).mpr hx)
      simp only [digit,put,if_neg ne]
  change (put i v c i).val :: keyList xs (put i v c) = _
  rw [tail,put,if_pos rfl]

theorem blocks_order (xs : List (Option I)) (i : I) (fresh : i ∉ active xs)
    (cs : List (Code I)) (h : cs.Pairwise (fun c e => keyList xs c < keyList xs e))
    (vs : List (Fin (Fintype.card I+1))) (ord : vs.Pairwise (· < ·)) :
    (vs.flatMap fun v => cs.map (put i v)).Pairwise
      (fun c e => keyList (some i :: xs) c < keyList (some i :: xs) e) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    rw [List.flatMap_cons,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,ih tail,?_⟩
    · apply h.imp
      intro c e lt
      rw [put_key xs i fresh,put_key xs i fresh]
      exact List.Lex.cons lt
    · intro c hc e he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
      obtain ⟨w,hw,mem⟩ := List.mem_flatMap.mp he
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
      rw [put_key xs i fresh,put_key xs i fresh]
      exact List.Lex.rel (show v.val < w.val from head w hw)

theorem product_order (xs : List (Option I)) (nd : (active xs).Nodup) :
    (product (indices (Fintype.card I+1)) xs).Pairwise
      (fun c e => keyList xs c < keyList xs e) := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    cases x with
    | none =>
      rw [product]
      exact (ih nd).imp (fun lt => List.Lex.cons lt)
    | some i =>
      have h : (i :: active xs).Nodup := nd
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
      rw [product]
      exact blocks_order xs i fresh _ (ih tail) _ (List.pairwise_ofFn.mpr (fun _ _ lt => lt))

variable {E : Type} [Fintype E] [DecidableEq E] {b q : ℕ}

theorem keyList_eq (a : Fin b → Bool) (f : Fin q ≃ E) (c : Code (Pins a E)) :
    keyList (layout a f) c =
      List.ofFn (Program.array a f c ∘ (finSumFinEquiv.symm : Fin (b+q) → Token b q)) := by
  have eq : digit c ∘ coordinate a f = Program.array a f c := by
    funext x
    cases x with
    | inl x => by_cases h : a x = true <;> simp [coordinate,digit,Program.array,h]
    | inr x => rfl
  rw [keyList,layout,List.map_map,eq,positions,List.map_ofFn]

/-- Strict order plus coverage identifies every position, even for a
completely blank bag or two codes with a long common prefix. -/
theorem product_spec (a : Fin b → Bool) (f : Fin q ≃ E) :
    letI := codeOrder a f f.surjective
    let cs := product (indices (Fintype.card (Pins a E)+1)) (layout a f)
    cs.Pairwise (· < ·) ∧ (∀ c, c ∈ cs) := by
  letI := codeOrder a f f.surjective
  constructor
  · apply (product_order _ (layout_nodup a f)).imp
    intro c e lt
    rw [keyList_eq,keyList_eq] at lt
    exact lt
  · intro c
    obtain ⟨y,hy,agree⟩ := product_covers (layout a f) c
    have eq : y = c := funext fun i => agree i (layout_mem a f i)
    exact eq ▸ hy

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.product_covers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.put_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.blocks_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.product_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.keyList_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.product_spec
