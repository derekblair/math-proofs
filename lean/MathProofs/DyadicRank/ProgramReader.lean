import MathProofs.DyadicRank.ProgramWriter

/-! The forward pass has only the store and cursor as its instruction
source. A successful fetch frees that very cell for the saved frame.
Fuel is an upper bound on reads, including the stop record. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots Cache.Slots.Deferred
variable {I : Type} [Fintype I] {b L q : ℕ}

theorem Loaded.keep {neg : Word b} {m : Store I b} {i : ℕ} {ps : Code I}
    (h : Loaded neg m i ps) (j : ℕ) (hj : j < i) (v : Record I b) :
    Loaded neg (m.setIfInBounds j v) i ps := by
  have keep (k : ℕ) (hk : j < k) : (m.setIfInBounds j v)[k]? = m[k]? := by
    rw [Array.getElem?_setIfInBounds]
    split_ifs <;> first | rfl | omega
  induction ps generalizing i with
  | nil =>
    rw [Loaded,keep i hj]
    exact h
  | cons head ps ih =>
    obtain ⟨r,g⟩ := head
    rw [Loaded] at h ⊢
    rw [keep i hj]
    exact ⟨h.1,ih h.2 (by omega)⟩

def fetchCode (q : ℕ) (r : Array (Word b)) (m : Store I b) (i : ℕ) :=
  match m[i]? with
  | none => none
  | some v => issue q r v

/-- The second component accounts for program reads separately from
the arithmetic, frame write, register transfers and loop tests in Top. -/
def play (q a : ℕ) : ℕ → Array (Word b) → Store I b → Word L → Top I b L × ℕ
  | 0, r, m, i => (⟨r,m,i,0⟩,0)
  | fuel+1, r, m, i =>
    match fetchCode q r m i.val with
    | none => (⟨r,m,i,1⟩,framePort b a L)
    | some (j,y) =>
      let d := advance L i.val 1
      let z := play q a fuel (set r j y.1.1) (m.setIfInBounds i.val (encodeFrame y.2)) d.1
      let fee := z.1.fee + (y.1.2 + (3*transfer a b + framePort b a L + d.2 + 1))
      ({z.1 with fee := fee},z.2 + framePort b a L)

/-- Agreement with the list machine includes the complete final store.
On well-formed programs neither bad addresses nor fuel exhaustion stop a scan. -/
theorem play_spec [Fact q.Prime] (hq : q ≤ 2^b) {neg : Word b} (hn : neg.val = q-1)
    (a : ℕ) (ps : Code I) (hp : SimpleCode ps) (fuel : ℕ) (hf : ps.length < fuel)
    (r : Array (Word b)) (m : Store I b) (i : Word L) (h : Loaded neg m i.val ps)
    (hc : i.val + ps.length < 2^L) :
    play q a fuel r m i = (fill q a ps r m i,(ps.length+1)*framePort b a L) := by
  induction ps generalizing fuel r m i with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [Loaded] at h
      simp only [play,fetchCode,h,issue_halt,fill,List.length_nil,zero_add,one_mul]
  | cons head ps ih =>
    obtain ⟨j,g⟩ := head
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [List.length_cons] at hc hf
      rw [Loaded] at h
      let y := execute q r j g
      let m' := m.setIfInBounds i.val (encodeFrame y.2)
      let d := advance L i.val 1
      have hd : d.1.val = i.val + 1 := (advance_spec (L := L) (x := i.val) (y := 1) (by omega)).2
      have ht : Loaded neg m' d.1.val ps := by
        rw [hd]
        exact h.2.keep i.val (Nat.lt_succ_self _) (encodeFrame y.2)
      have hg : Simple g := hp (j,g) List.mem_cons_self
      have hs : SimpleCode ps := fun t ht => hp t (List.mem_cons_of_mem _ ht)
      have he := ih hs fuel (by omega) (set r j y.1.1) m' d.1 ht (by rw [hd]; omega)
      dsimp only [m',d,y] at he
      have reads : (((j,g)::ps).length+1)*framePort b a L =
          (ps.length+1)*framePort b a L + framePort b a L :=
        Nat.succ_mul (ps.length+1) (framePort b a L)
      rw [reads]
      simp only [play,fetchCode,h.1,issue_instruction hq hn r j g hg,he,fill]

end DyadicRank.Tape.Ram
