import MathProofs.DyadicRank.StoredWalkAssign

/-! Square-freeness uses distinct middle roles, not distinct images.
The two endpoints occupy their own roles. The integer identity passes to
every positive modulus by reduction at each individual gate. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

def roles (bs : Blocks p) : List (Fin (p+2)) :=
  bs.flatten.map role ++ [⟨0, by omega⟩, ⟨1, by omega⟩]

theorem assigned_roles (a : Pair n) (bs : Blocks p) (m : Word p n)
    (hm : m ∈ assignments a bs) : m.map Prod.fst = roles bs := by
  induction bs generalizing m with
  | nil =>
    obtain rfl := List.mem_singleton.mp hm
    rfl
  | cons b bs ih =>
    obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    rw [List.map_append, ih t ht]
    simp [roles, tags, List.map_map, Function.comp_def, List.append_assoc]

theorem roles_nodup {bs : Blocks p} (h : bs.flatten.Nodup) : (roles bs).Nodup := by
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr ?_, ?_, ?_⟩
  · exact h.imp (fun hij he => hij (Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))))
  · simp [List.nodup_cons, Fin.ext_iff]
  · intro i hi j hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp [role, Fin.ext_iff] <;> omega

theorem word_nodup (N : Graph n) {bs : Blocks p} (h : bs.flatten.Nodup)
    (m : Word p n) (hm : m ∈ words N bs) : m.Nodup := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
  have hr := roles_nodup h
  rw [← assigned_roles a bs m ha] at hr
  exact (List.pairwise_map.mp hr).imp fun he e => he (congrArg Prod.fst e)

def reduce (q : Int) (a : Jet) : Jet := (a.1 % q, a.2 % q)

def modular (q : Int) (c : Bool) (a b : Jet) := reduce q (Jet.op c a b)

theorem reduce_op (q : Int) (c : Bool) (a b : Jet) :
    modular q c (reduce q a) (reduce q b) = reduce q (Jet.op c a b) := by
  cases c with
  | false => simp [modular, reduce, Jet.op, Jet.plus]
  | true =>
    simp only [modular, reduce, Jet.op, Jet.times, Prod.mk.injEq]
    exact ⟨(Int.mul_emod _ _ _).symm, by
      rw [Int.add_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]⟩

theorem read_reduce (q : Int) (w : Nat → Jet) (k : Nat) (t : Code) (j : Nat) :
    read (modular q) (fun x => reduce q (w x)) k t j = reduce q (read Jet.op w k t j) := by
  induction t generalizing j with
  | nil => rfl
  | cons g t ih =>
    simp only [read]
    split
    · rw [ih, ih, reduce_op]
    · exact ih _

theorem marked_source (q : Int) (N : Graph n) (bs : List (Blocks p))
    (w : Site p n → Int) (i : Site p n) (a : Blocks p × Nat)
    (ha : a ∈ (build N bs).entries) (hd : a.1.flatten.Nodup) :
    let t := (build N bs).code
    let v := load (Jet.mark w i)
    live (base p n) t a.2 ∧
      (read (modular q) (fun x => reduce q (v x)) (base p n) t a.2).2 =
        Jet.pinned w i (words N a.1) % q := by
  obtain ⟨hl, hv⟩ := (build_spec Jet.op (load (Jet.mark w i)) N bs).2 a ha
  refine ⟨hl, ?_⟩
  rw [read_reduce, hv, branch_eval]
  exact congrArg (fun x : Int => x % q) (Jet.retain_sum w i _ (word_nodup N hd))

end DyadicRank.StoredWalk
