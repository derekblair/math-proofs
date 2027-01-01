import MathProofs.DyadicRank.StoredWalkMarked

/-! Use the position of a middle role in the word, without reversing
the role order. Keep one block for each used label, even for arbitrary
nonconsecutive labels. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

def color (w : List Nat) (i : Fin p) := w[i.val]?.getD 0

def names (p : Nat) (w : List Nat) := unique ((List.finRange p).map (color w))

def fiber (p : Nat) (w : List Nat) (j : Nat) :=
  (List.finRange p).filter fun i => color w i == j

def decode (p : Nat) (w : List Nat) : Blocks p :=
  (names p w).map (fiber p w)

theorem in_fiber (w : List Nat) (i : Fin p) (j : Nat) :
    i ∈ fiber p w j ↔ color w i = j := by
  simp [fiber, List.mem_finRange]

theorem in_names (w : List Nat) (i : Fin p) : color w i ∈ names p w :=
  (mem_unique _ _).mpr (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)

theorem decode_nonempty (w : List Nat) (b : Block p) (hb : b ∈ decode p w) : b ≠ [] := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ((mem_unique _ _).mp hj)
  exact fun he => List.not_mem_nil (he ▸ (in_fiber w i _).mpr rfl : i ∈ [])

theorem together (w : List Nat) (i j : Fin p) :
    (∃ b ∈ decode p w, i ∈ b ∧ j ∈ b) ↔ color w i = color w j := by
  constructor
  · rintro ⟨b, hb, hi, hj⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
    exact ((in_fiber _ _ _).mp hi).trans ((in_fiber _ _ _).mp hj).symm
  · intro h
    exact ⟨fiber p w (color w j), List.mem_map.mpr ⟨_, in_names w j, rfl⟩,
      (in_fiber _ _ _).mpr h, (in_fiber _ _ _).mpr rfl⟩

theorem decode_nodup (p : Nat) (w : List Nat) : (decode p w).flatten.Nodup := by
  refine List.pairwise_flatten.mpr ⟨?_, List.pairwise_map.mpr ?_⟩
  · intro b hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
    exact (List.nodup_finRange p).filter _
  · have hd : (names p w).Nodup := unique_nodup _
    refine hd.imp ?_
    intro i j h a ha b hb he
    subst b
    exact h (((in_fiber _ _ _).mp ha).symm.trans ((in_fiber _ _ _).mp hb))

theorem decode_size (p : Nat) (w : List Nat) :
    digits (decode p w) = p ∧ (decode p w).length ≤ p := by
  have hp : (decode p w).flatten.Perm (List.finRange p) := by
    refine (List.perm_ext_iff_of_nodup (decode_nodup p w) (List.nodup_finRange p)).mpr ?_
    intro i
    obtain ⟨b, hb, hi, _⟩ := (together w i i).mpr rfl
    exact iff_of_true (List.mem_flatten_of_mem hb hi) (List.mem_finRange i)
  have hl := (unique_nodup ((List.finRange p).map (color w))).length_le_of_subset
    (fun _ h => (mem_unique _ _).mp h)
  exact ⟨by simpa [digits, totalOn] using hp.length_eq, by simpa [decode, names] using hl⟩

def compile (p : Nat) (N : Graph n) (ws : List (List Nat)) :=
  build N (ws.map (decode p))

theorem prefix_bound (p : Nat) (N : Graph n) (ws : List (List Nat)) :
    (compile p N ws).code.length ≤ ws.length * ((3*p+2) * walks N) := by
  have h := build_bound N (ws.map (decode p)) (by
    intro b hb
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
    exact decode_size p w)
  rwa [List.length_map] at h

theorem prefix_spec (q : Int) (N : Graph n) (ws : List (List Nat)) :
    let t := compile p N ws
    legal (base p n) t.code ∧ t.entries.map Prod.fst = ws.map (decode p) ∧
    ∀ u ∈ ws, ∃ j, (decode p u, j) ∈ t.entries ∧ live (base p n) t.code j ∧
      ∀ (w : Site p n → Int) (i : Site p n),
        (read (modular q) (fun x => reduce q (load (Jet.mark w i) x)) (base p n) t.code j).2 =
          Jet.pinned w i (words N (decode p u)) % q := by
  refine ⟨(build_spec Jet.op (fun _ => Jet.zero) N _).1, directory N _, ?_⟩
  intro u hu
  have hm : decode p u ∈ (compile p N ws).entries.map Prod.fst := by
    rw [compile, directory]
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  obtain ⟨⟨b,j⟩, hj, he⟩ := List.mem_map.mp hm
  change b = decode p u at he
  subst b
  exact ⟨j, hj, ((build_spec Jet.op (fun _ => Jet.zero) N _).2 _ hj).1,
    fun w i => (marked_source q N _ w i _ hj (decode_nodup p u)).2⟩

end DyadicRank.StoredWalk
