import MathProofs.DyadicRank.StoredWalkOnce

/-! Relate the list expansion to role assignments on unsorted rows.
At positive arity every admissible endpoint pair is active. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

abbrev Label (p n : Nat) := Fin (p+2) → Fin n

def left (p : Nat) : Fin (p+2) := ⟨0, by omega⟩
def right (p : Nat) : Fin (p+2) := ⟨1, by omega⟩

def encode (f : Label p n) (bs : Blocks p) : Word p n :=
  (roles bs).map fun i => (i, f i)

theorem encoded (f : Label p n) (a : Pair n) (bs : Blocks p) :
    encode f bs ∈ assignments a bs ↔
      (f (left p) = a.1 ∧ f (right p) = a.2.1) ∧
        ∀ b ∈ bs, ∃ z ∈ a.2.2, ∀ i ∈ b, f (role i) = z := by
  induction bs with
  | nil => simp [assignments, encode, roles, left, right]
  | cons b bs ih =>
    have he : encode f (b :: bs) =
        (b.map fun i => (role i, f (role i))) ++ encode f bs := by
      simp [encode, roles, List.map_map, Function.comp_def, List.append_assoc]
    rw [he, assignments, List.mem_flatMap, List.forall_mem_cons]
    constructor
    · rintro ⟨z, hz, hm⟩
      obtain ⟨t, ht, h⟩ := List.mem_map.mp hm
      obtain ⟨hh, rfl⟩ := List.append_inj h (by simp [tags])
      obtain ⟨he', ht'⟩ := ih.mp ht
      exact ⟨he', ⟨z, hz, fun i hi =>
        (congrArg Prod.snd (List.map_inj_left.mp hh i hi)).symm⟩, ht'⟩
    · rintro ⟨h, ⟨z,hz,he'⟩, ht⟩
      refine ⟨z, hz, List.mem_map.mpr ⟨_, ih.mpr ⟨h, ht⟩, ?_⟩⟩
      exact congrArg (· ++ encode f bs) (List.map_inj_left.mpr fun i hi =>
        Prod.ext rfl (he' i hi).symm)

def accepts (N : Graph n) (w : List Nat) (f : Label p n) :=
  f (left p) ≠ f (right p) ∧
    (∀ i, f (role i) ∈ N (f (left p)) ∧ f (right p) ∈ N (f (role i))) ∧
      ∀ i j, color w i = color w j → f (role i) = f (role j)

theorem label_iff (hp : 0 < p) (N : Graph n) (w : List Nat) (f : Label p n) :
    encode f (decode p w) ∈ words N (decode p w) ↔ accepts N w f := by
  rw [words, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hs⟩
    obtain ⟨⟨hx,hy⟩, hb⟩ := (encoded f a _).mp hs
    obtain ⟨hk,hm⟩ := (work_info N a).mp ha
    obtain ⟨_, _, _, hn⟩ := (key_spec N _ _).mp hk
    refine ⟨by rw [hx,hy]; exact Ne.symm hn, ?_, ?_⟩
    · intro i
      obtain ⟨b, h, hi, _⟩ := (together w i i).mpr rfl
      obtain ⟨z,hz,hf⟩ := hb b h
      rw [hm] at hz
      obtain ⟨hl,hr,_⟩ := (middle_spec N _ _ _).mp hz
      rw [hx,hy,hf i hi]
      exact ⟨hl,hr⟩
    · intro i j e
      obtain ⟨b,h,hi,hj⟩ := (together w i j).mpr e
      obtain ⟨z,_,hf⟩ := hb b h
      exact (hf i hi).trans (hf j hj).symm
  · rintro ⟨hne,he,hc⟩
    let x := f (left p)
    let y := f (right p)
    refine ⟨(x,y,(group N x).mids y), (work_info N _).mpr ⟨?_,rfl⟩,
      (encoded f _ _).mpr ⟨⟨rfl,rfl⟩,?_⟩⟩
    · let i : Fin p := ⟨0,hp⟩
      exact (key_spec N x y).mpr ⟨f (role i), (he i).1, (he i).2, Ne.symm hne⟩
    · intro b hb
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (decode_nonempty w b hb)
      exact ⟨f (role i), (middle_spec N x y _).mpr ⟨(he i).1, (he i).2, Ne.symm hne⟩,
        fun j hj => hc j i ((together w j i).mp ⟨b,hb,hj,hi⟩)⟩

end DyadicRank.StoredWalk
