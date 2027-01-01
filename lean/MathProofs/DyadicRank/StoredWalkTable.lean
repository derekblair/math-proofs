import MathProofs.DyadicRank.StoredWalkCount

/-! Issue every branch into one common prefix. The directory is aligned
with the input list. Old outputs stay live, even for empty branches. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

structure Table (p : Nat) where
  code : Code
  entries : List (Blocks p × Nat)

def build (N : Graph n) : List (Blocks p) → Table p
  | [] => ⟨[], []⟩
  | b :: bs =>
    let t := build N bs
    let r := emit (base p n) (branch N b) t.code
    ⟨r.1, (b, r.2) :: t.entries⟩

theorem directory (N : Graph n) (bs : List (Blocks p)) :
    (build N bs).entries.map Prod.fst = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [build, List.map_cons, ih]

theorem build_count (N : Graph n) (bs : List (Blocks p)) :
    (build N bs).code.length = totalOn bs (fun b => gates (branch N b)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [build, emit_count]
    rw [ih, Nat.add_comm]
    rfl

theorem build_bound (N : Graph n) (bs : List (Blocks p))
    (h : ∀ b ∈ bs, digits b = p ∧ b.length ≤ p) :
    (build N bs).code.length ≤ bs.length * ((3*p+2) * walks N) := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    simp only [build, emit_count]
    rw [List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
      (branch_bound N b hb.1 hb.2)

theorem build_spec {K : Type} (op : Bool → K → K → K) (w : Nat → K)
    (N : Graph n) (bs : List (Blocks p)) :
    legal (base p n) (build N bs).code ∧
    ∀ a ∈ (build N bs).entries, live (base p n) (build N bs).code a.2 ∧
      read op w (base p n) (build N bs).code a.2 = eval op w (branch N a.1) := by
  induction bs with
  | nil => simp [build, legal]
  | cons b bs ih =>
    obtain ⟨hl, hk, ho, hv⟩ := emit_spec op w (branch_fits N b) ih.1
    refine ⟨hl, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨ho, hv⟩
    · obtain ⟨hi, he⟩ := ih.2 a hm
      obtain ⟨hi', he'⟩ := hk _ hi
      exact ⟨hi', he'.trans he⟩

end DyadicRank.StoredWalk
