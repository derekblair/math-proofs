import MathProofs.HasseJump.BinaryIndex

/-! # Charging the binary indexing loop

Separate the call to the prefix counter from the polynomial work on its
answer. The counter may have a parameter-dependent running time. The bound
on that time is needed only on requests of at most m bits.
-/

namespace HasseJump.BinaryIndex
open Binary (Word)
open HasseTreedepth Param

private theorem step_length (ask : Word → Word) (seek : Bool) (arg : Word) (s : Cursor) (k : ℕ) :
    (step ask seek arg s k).1.length = s.1.length + 1 := by
  simp only [step,move,List.length_append,List.length_singleton]

theorem prefix_length (ask : Word → Word) (seek : Bool) (arg : Word) (l : List ℕ) :
    (l.foldl (step ask seek arg) ([],[])).1.length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l k ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,step_length,ih,
      List.length_append,List.length_singleton]

theorem run_length (ask : Word → Word) (m : ℕ) (seek : Bool) (arg : Word) :
    (run ask m seek arg).1.length = m := by
  rw [run,prefix_length,List.length_range]

private theorem move_bound (seek : Bool) (arg : Word) (s : Cursor) (z : Word) :
    (move seek arg s z).2.length ≤ max s.2.length z.length + 1 := by
  let b := bif seek then leBits (Binary.add s.2 z) arg else arg.getD s.1.length false
  change (bif b then Binary.add s.2 z else s.2).length ≤ _
  cases b
  · exact Nat.le_succ_of_le (le_max_left _ _)
  · exact (Binary.add_length _ _).le

/-- One extra high bit per addition suffices without trimming zeroes. -/
theorem lower_length {ask : Word → Word} {m : ℕ}
    (short : ∀ w : Word, w.length ≤ m → (ask w).length ≤ m+1)
    (seek : Bool) (arg : Word) (l : List ℕ) (hl : l.length ≤ m) :
    (l.foldl (step ask seek arg) ([],[])).2.length ≤ m+1+l.length := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton l k ih =>
    rw [List.length_append,List.length_singleton] at hl
    have len := prefix_length ask seek arg l
    let s := l.foldl (step ask seek arg) ([],[])
    have small : (s.1 ++ [false]).length ≤ m := by
      unfold s
      rw [List.length_append,List.length_singleton,len]
      exact hl
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,← Nat.add_assoc]
    exact (move_bound seek arg s (ask (s.1 ++ [false]))).trans
      (Nat.succ_le_succ (max_le (ih (by omega)) ((short _ small).trans (Nat.le_add_right _ _))))

theorem cursor_size {ask : Word → Word} {m : ℕ}
    (short : ∀ w : Word, w.length ≤ m → (ask w).length ≤ m+1)
    (seek : Bool) (arg : Word) (l : List ℕ) (hl : l.length ≤ m) :
    csize (l.foldl (step ask seek arg) ([],[])) ≤ 9*m+6 := by
  let s := l.foldl (step ask seek arg) ([],[])
  have a := (csize_bools s.1).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 ((prefix_length ask seek arg l).le.trans hl)) 1)
  have b := (csize_bools s.2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (lower_length short seek arg l hl)) 1)
  change csize s.1 + csize s.2 + 1 ≤ _
  omega

variable {A : Type} [Code A] {M : CostModel}

private abbrev Frame (A : Type) := A × Cursor × ℕ

private def request (f : Frame A) : A × Word := (f.1,f.2.1.1 ++ [false])

private theorem pts_request : PTS M (request (A := A)) :=
  PTS.fst.pair (PTS.append' PTS.snd.fst'.fst' (PTS.const [false]))

variable {mode : A → Bool} {arg : A → Word} {m : A → ℕ}
  {ask : A × Word → Word} {τ : A × Word → ℕ} {T : A → ℕ}

private theorem pts_move (b : PTS M mode) (a : PTS M arg) :
    PTS M fun q : Frame A × Word => move (mode q.1.1) (arg q.1.1) q.1.2.1 q.2 := by
  have x : PTS M fun q : Frame A × Word => q.1.1 := PTS.fst.fst'
  have s : PTS M fun q : Frame A × Word => q.1.2.1 := PTS.fst.snd'.fst'
  have edge := Binary.pts_add s.snd' PTS.snd
  have test := ((edge.pair (x.comp a)).comp Binary.pts_scan).snd'.snd'
  have bit := PTS.cond' (x.comp b) test (PTS.getD' (x.comp a) (PTS.length' s.fst') false)
  exact (PTS.append' s.fst' (PTS.cons' bit (PTS.const []))).pair (PTS.cond' bit edge s.snd')

/-- Pair the reply with the frame once, so the Boolean branch law cannot
charge a second evaluation of the counter. -/
private theorem step_time (b : PTS M mode) (a : PTS M arg) (call : M.Runs ask τ) :
    ∃ (t : Frame A → ℕ) (C e : ℕ),
      M.Runs (fun f : Frame A =>
        step (fun w => ask (f.1,w)) (mode f.1) (arg f.1) f.2.1 f.2.2) t ∧
      ∀ f, t f ≤ C * (csize (f,ask (request f)) + 1)^e + τ (request f) := by
  obtain ⟨u,pre,pc⟩ := (pts_request (A := A) (M := M)).1
  obtain ⟨v,post,vc⟩ := (pts_move b a).1
  obtain ⟨c,idRun⟩ := M.ident (α := Frame A)
  have first : PolyIn (fun q : Frame A × Word => u q.1) csize :=
    PolyIn.comp (f := Prod.fst) pc (PolyIn.self.mono csize_fst_le)
  obtain ⟨C,e,lim⟩ := ((PolyIn.const c).add first).add vc
  refine ⟨_,C,e,M.comp (M.pair idRun (M.comp pre call)) post,?_⟩
  intro f
  have h := lim (f,ask (request f))
  change c + (u f + τ (request f)) + v (f,ask (request f)) ≤ _
  change c + u f + v (f,ask (request f)) ≤ _ at h
  omega

private theorem frame_bounds
    (short : ∀ x (w : Word), w.length ≤ m x → (ask (x,w)).length ≤ m x+1)
    (x : A) (b : Bool) (i : Word) (p : Cursor × ℕ)
    (hp : p ∈ foldAccs (step (fun w => ask (x,w)) b i) ([],[]) (List.range (m x))) :
    (request (x,p)).2.length ≤ m x ∧
    csize ((x,p),ask (request (x,p))) ≤ csize x + 13*m x + 14 := by
  obtain ⟨k,hk,eq,mem⟩ := mem_foldAccs hp
  rw [List.length_range] at hk
  have tick := List.mem_range.mp mem
  have len : ((List.range (m x)).take k).length = k := by
    rw [List.length_take,List.length_range,min_eq_left hk.le]
  have words : (request (x,p)).2.length ≤ m x := by
    change (p.1.1 ++ [false]).length ≤ _
    rw [List.length_append,List.length_singleton,eq,prefix_length,len]
    exact hk
  have state : csize p.1 ≤ 9*m x+6 := by
    rw [eq]
    exact cursor_size (ask := fun w => ask (x,w)) (short x) b i _ (len.le.trans hk.le)
  have ans : (ask (request (x,p))).length ≤ m x+1 := short x _ words
  have bits := csize_bools (ask (request (x,p)))
  refine ⟨words,?_⟩
  change csize x + (csize p.1 + (p.2+1) + 1) + 1 + csize (ask (request (x,p))) + 1 ≤ _
  omega

/-- Both directions take at most one counter call per bit plus polynomial
overhead in the original coded input. No polynomial bound on T is assumed. -/
theorem run_time (n : PTS M m) (b : PTS M mode) (a : PTS M arg) (call : M.Runs ask τ)
    (time : ∀ x (w : Word), w.length ≤ m x → τ (x,w) ≤ T x)
    (short : ∀ x (w : Word), w.length ≤ m x → (ask (x,w)).length ≤ m x+1) :
    ∃ overhead, PolyIn overhead csize ∧
      M.Runs (fun x => run (fun w => ask (x,w)) (m x) (mode x) (arg x))
        (fun x => overhead x + m x * T x) := by
  obtain ⟨t,C,e,exec,lim⟩ := step_time b a call
  have prep : PTS M fun x : A => (x,(([],[]) : Cursor),List.range (m x)) :=
    PTS.ident.pair ((PTS.const ([],[])).pair (PTS.range' n))
  obtain ⟨u,start,pu⟩ := prep.1
  let budget := fun x => C * (csize x + 13*m x + 14 + 1)^e
  have pm : PolyIn m csize := n.2.mono fun _ => by simp
  have ps : PolyIn (fun x => csize x + 13*m x + 14) csize :=
    (PolyIn.self.add ((PolyIn.const 13).mul pm)).add (PolyIn.const 14)
  have pb : PolyIn budget csize := by
    have pow : PolyIn (fun z : ℕ => C * (z+1)^e) (fun z => z) := ⟨C,e,fun _ => le_rfl⟩
    exact PolyIn.comp (f := fun x => csize x + 13*m x + 14) pow ps
  refine ⟨_,pu.add (((pm.mul pb).add pm).add (PolyIn.const 1)),?_⟩
  refine M.mono (M.comp start (M.foldl exec)) ?_
  intro x
  let path := foldAccs (step (fun w => ask (x,w)) (mode x) (arg x)) ([],[]) (List.range (m x))
  have each (p : Cursor × ℕ) (hp : p ∈ path) : t (x,p) ≤ budget x + T x := by
    obtain ⟨w,s⟩ := frame_bounds short x (mode x) (arg x) p hp
    exact (lim (x,p)).trans (Nat.add_le_add
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ s) e))
      (time x _ w))
  have total : (path.map (fun p => t (x,p))).sum ≤
      (path.map (fun _ => budget x + T x)).sum := List.sum_le_sum each
  have len : path.length = m x := (foldAccs_length _ _ _).trans (List.length_range _)
  rw [sum_map_const',len,Nat.mul_add] at total
  change u x + ((path.map (fun p => t (x,p))).sum + (List.range (m x)).length + 1) ≤
    u x + (m x * budget x + m x + 1) + m x * T x
  rw [List.length_range]
  omega

end HasseJump.BinaryIndex
