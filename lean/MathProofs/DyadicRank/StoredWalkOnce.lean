import MathProofs.DyadicRank.StoredWalkBlocks

/-! Recover the two endpoint identifiers from the last two sites. Within
a pair the first role of a nonempty block identifies its chosen middle.
These facts give multiplicity one before any cancellation. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

theorem work_info (N : Graph n) (a : Pair n) :
    a ∈ work N ↔ a.2.1 ∈ (group N a.1).keys ∧ a.2.2 = (group N a.1).mids a.2.1 := by
  obtain ⟨x,y,zs⟩ := a
  simp [work, jobs, List.mem_finRange, eq_comm]
  constructor
  · rintro ⟨u, v, hv, rfl, rfl, he⟩
    exact ⟨hv, he⟩
  · exact fun h => ⟨x, y, h.1, rfl, rfl, h.2⟩

theorem work_nodup (N : Graph n) : (work N).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, (List.nodup_finRange n).imp ?_⟩
  · intro x _
    refine List.pairwise_map.mpr ((keys_nodup (hits N x)).imp ?_)
    exact fun h he => h (congrArg (fun t : Pair n => t.2.1) he)
  · intro x y h a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact fun he => h (congrArg Prod.fst he)

theorem endpoints (bs : Blocks p) {a b : Pair n} {m : Word p n}
    (ha : m ∈ assignments a bs) (hb : m ∈ assignments b bs) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  induction bs generalizing m with
  | nil =>
    obtain rfl := List.mem_singleton.mp ha
    simpa [assignments] using hb
  | cons c cs ih =>
    obtain ⟨u, _, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    obtain ⟨v, _, hn⟩ := List.mem_flatMap.mp hb
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hn
    have h : r = l := List.append_inj_right he (by simp [tags])
    exact ih hl (h ▸ hr)

theorem assignments_nodup (a : Pair n) (ha : a.2.2.Nodup) (bs : Blocks p)
    (h : ∀ b ∈ bs, b ≠ []) : (assignments a bs).Nodup := by
  induction bs with
  | nil => simp [assignments]
  | cons b bs ih =>
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine List.pairwise_flatMap.mpr ⟨?_, ha.imp ?_⟩
    · intro z _
      exact List.pairwise_map.mpr (ht.imp fun hn he => hn (List.append_cancel_left he))
    · intro x y hn l hl r hr he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      have he' : tags x b = tags y b := List.append_inj_left he (by simp [tags])
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (h b List.mem_cons_self)
      exact hn (congrArg Prod.snd (List.map_inj_left.mp he' i hi))

theorem words_once (N : Graph n) (p : Nat) (w : List Nat) :
    (words N (decode p w)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, (work_nodup N).imp_of_mem ?_⟩
  · intro a ha
    refine assignments_nodup a ?_ _ (decode_nonempty w)
    rw [((work_info N a).mp ha).2]
    exact mids_nodup (hits_nodup N _) _
  · intro a b ha hb hn l hl r hr e
    subst r
    obtain ⟨hx, hy⟩ := endpoints _ hl hr
    apply hn
    refine Prod.ext hx (Prod.ext hy ?_)
    rw [((work_info N a).mp ha).2, ((work_info N b).mp hb).2, hx, hy]

end DyadicRank.StoredWalk
