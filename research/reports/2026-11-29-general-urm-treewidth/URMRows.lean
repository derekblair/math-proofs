import URMFiniteKey

namespace URMForestLift.Reduction.Summary.Bits
variable {b n m : ℕ} {T : Type} [Fintype T]

/-- Index by the number of strictly smaller tokens, including multiplicities. -/
def indexRank {R : Type} [LinearOrder R] (r : T → R) (i : T) :
    Fin (Fintype.card T + 1) :=
  ⟨(Finset.univ.filter fun j => r j < r i).card,
    Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

theorem indexRank_le {R : Type} [LinearOrder R] (r : T → R) (i j : T) :
    indexRank r i ≤ indexRank r j ↔ r i ≤ r j := by
  constructor
  · intro h
    by_contra! e
    apply (not_lt_of_ge h)
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ h => lt_trans h e), ?_⟩
    intro k
    have := k (show j ∈ Finset.univ.filter (fun x => r x < r i) by simp [e])
    simp at this
  · intro h
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ e => lt_of_lt_of_le e h))

abbrev Token (b m : ℕ) := Fin b ⊕ Fin m
abbrev Vertex (b n : ℕ) := Fin b ⊕ Fin n
abbrev Row (b n m : ℕ) :=
  (Fin b → Bool) × (Fin b → Bool) × (Fin m → Vertex b n × Vertex b n) ×
  (Fin m → Bool) × (Token b m → Fin (Fintype.card (Token b m) + 1))

def rows (b n m : ℕ) : Finset (Row b n m) := Finset.univ

def live (a : Fin b → Bool) : Token b m → Bool := Sum.elim a (fun _ => true)

def decode (x : Row b n m) : Numbered b n m :=
  let (a,d,p,s,r) := x
  ⟨a,d,fun i v => decide ((p i).1 = v ∨ (p i).2 = v),s,
    fun i j => live a i && (live a j && decide (r i ≤ r j))⟩

theorem decode_read (a d : Fin b → Bool) (p : Fin m → Vertex b n × Vertex b n)
    (s : Fin m → Bool) (r : Token b m → Fin (Fintype.card (Token b m) + 1)) :
    (decode (a,d,p,s,r)).read =
    pack (fun i => a i) (fun i => d i) p (fun i => s i) r := by
  refine Summary.ext rfl rfl ?_ rfl ?_
  · funext i v; simp [decode, read, pack]
  · funext i j; cases i <;> cases j <;> simp [decode,read,pack,live]

/-- Dense indices retain the comparisons of any ordered rank type. -/
theorem read_indexRank {R : Type} [LinearOrder R]
    (a d : Fin b → Bool) (p : Fin m → Vertex b n × Vertex b n)
    (s : Fin m → Bool) (r : Token b m → R) :
    (decode (a,d,p,s,indexRank r)).read =
      pack (fun i => a i) (fun i => d i) p (fun i => s i) r := by
  rw [decode_read]
  exact pack_eq (fun i => a i) (fun i => d i) p p (fun i => s i) (indexRank r) r
    (fun _ => Or.inl rfl) (fun i j _ _ => indexRank_le r i j)

theorem rows_complete (a d : Fin b → Bool) (p : Fin m → Vertex b n × Vertex b n)
    (s : Fin m → Bool) (r : Token b m → ℚ) :
    ∃ x ∈ rows b n m, (decode x).read =
      pack (fun i => a i) (fun i => d i) p (fun i => s i) r := by
  exact ⟨(a,d,p,s,indexRank r),Finset.mem_univ _,read_indexRank a d p s r⟩

theorem rows_card (b n m : ℕ) :
    (rows b n m).card = 2^b * (2^b * (((b+n)*(b+n))^m * (2^m * (b+m+1)^(b+m)))) := by
  simp [rows,Row,Token,Vertex]

end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.indexRank_le
#print axioms URMForestLift.Reduction.Summary.Bits.decode_read
#print axioms URMForestLift.Reduction.Summary.Bits.read_indexRank
#print axioms URMForestLift.Reduction.Summary.Bits.rows_complete
#print axioms URMForestLift.Reduction.Summary.Bits.rows_card
