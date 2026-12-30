import MathProofs.HasseJump.BagGrowthScan

/-! # Cost of one step of the vertex scan

The typed accumulator carries the source as well as the proved width
of the accepted prefix. Thus even the step machine on an arbitrary
accumulator invokes its subroutine only on a promised instance.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param Transfer.Traversal

variable {M : CostModel} {b : ℕ → ℕ} {t : Input → ℕ} {d : Input → Bool}

theorem pts_start : PTS M start :=
  (PTS.ident.pair ((PTS.const (0 : ℕ)).pair (PTS.const (2 : ℕ)))).recode fun _ => rfl

theorem pts_raw : PTS M fun s : Cursor => s.val := PTS.ident.recode fun _ => rfl

theorem pts_source : PTS M fun q : Question => q.2.val := PTS.snd.recode fun _ => rfl

theorem pts_steps : PTS M steps :=
  PTS.range' ((pts_source.comp pts_posetCode).comp pts_N)

theorem pts_finish : PTS M finish :=
  PTS.eq' pts_raw.snd'.fst' (((pts_raw.fst'.comp pts_source).comp pts_posetCode).comp pts_N)

theorem pts_probe : PTS M probe := by
  have p : PTS M fun s : Cursor => s.val.1.2.val := pts_raw.fst'.comp pts_source
  have r : PTS M fun s : Cursor => s.val.2.1 + 1 := pts_raw.snd'.fst'.add (PTS.const 1)
  have x : PTS M fun a : Cursor × ℕ × ℕ => a.2.1 := PTS.snd.fst'
  have y : PTS M fun a : Cursor × ℕ × ℕ => a.2.2 := PTS.snd.snd'
  have bit := ((Pairs.pts_edge (pts_up p) x y).and' (PTS.lt' x (pts_up r))).and'
    (PTS.lt' y (pts_up r))
  have q := pts_lower (R := fun s : Cursor => exposed s.val.1.2 (s.val.2.1+1))
    bit ((p.comp pts_posetCode).comp pts_N)
  exact (pts_raw.snd'.snd'.pair q).recode fun _ => rfl

theorem pts_commit : PTS M fun z : Bool × Raw => commit z.2 z.1 := by
  have i : PTS M fun z : Bool × Raw => z.2.2.2 := PTS.snd.snd'.snd'
  have j := pts_switch PTS.fst i (i.add (PTS.const 1))
  have next : PTS M fun z : Bool × Raw => z.2.2.1 + 1 :=
    PTS.snd.snd'.fst'.add (PTS.const 1)
  exact PTS.ite (PTS.le' j PTS.snd.fst'.fst').1
    (PTS.snd.fst'.pair (next.pair j)) PTS.snd

abbrev Step := ℕ × Cursor × ℕ

theorem tick_time (ok : Answers d) (run : M.Runs d t)
    (cost : PolyIn t (fun q => b q.val.1 + csize q)) :
    ∃ u, M.Runs (fun z : Step => tick ok z.2.1) u ∧
      PolyIn u (fun z => b z.2.1.val.2.2 + csize z) := by
  let scale := fun z : Step => b z.2.1.val.2.2 + csize z
  let ask := fun z : Step => probe z.2.1
  let reply := fun z : Step => (d (ask z),z.2.1.val)
  have before : PTS M ask := PTS.snd.fst'.comp pts_probe
  have keep : PTS M fun z : Step => z.2.1.val := PTS.snd.fst'.comp pts_raw
  have small : SizePoly reply := SizePoly.pair (SizePoly.bool (fun z : Step => d (ask z))) keep.2
  have source : PolyIn (fun z : Step => csize z) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have param : PolyIn (fun z : Step => b z.2.1.val.2.2) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  obtain ⟨_,prepare,hp⟩ := before.1
  obtain ⟨_,copy,hc⟩ := keep.1
  obtain ⟨_,post,hr⟩ := (pts_commit (M := M)).1
  have charge := PolyIn.comp (f := ask) cost
    (param.add (PolyIn.comp (f := id) before.2 source))
  have endCost := PolyIn.comp (f := reply) hr (PolyIn.comp (f := id) small source)
  exact ⟨_,M.recode (M.comp (M.pair (M.comp prepare run) copy) post) (fun _ => rfl),
    (((PolyIn.comp (f := id) hp source).add charge).add
      (PolyIn.comp (f := id) hc source)).add endCost⟩

theorem size_le (q : Question) : q.2.val.code.N ≤ csize q :=
  (PosetCode.N_le_csize q.2.val.code).trans (csize_snd_le q)

theorem cursor_size (q : Question) (s : Cursor)
    (same : s.val.1 = q) (pos : s.val.2.1 ≤ q.2.val.code.N)
    (cap : s.val.2.2 ≤ max 2 q.1) : csize s ≤ 3 * csize q + 6 := by
  have k := csize_fst_le q
  rw [csize_nat] at k
  have n := size_le q
  change csize s.val.1 + (s.val.2.1 + 1 + (s.val.2.2 + 1) + 1) + 1 ≤ _
  rw [same]
  omega

theorem visited (ok : Answers d) (q : Question) {p : Cursor × ℕ}
    (m : p ∈ foldAccs (fun s _ => tick ok s) (start q) (steps q)) :
    p.1.val.2.2 ≤ max 2 q.1 ∧ csize ((0 : ℕ),p.1,p.2) ≤ 4 * csize q + 10 := by
  obtain ⟨j,lt,eq,mem⟩ := mem_foldAccs m
  rw [steps,List.length_range] at lt
  rw [fold_ticks,steps,List.length_take,List.length_range,min_eq_left lt.le] at eq
  obtain ⟨same,le,cap,_⟩ := progress ok q j
  have size := cursor_size q _ same (le.trans lt.le) cap
  have item : p.2 < q.2.val.code.N := List.mem_range.mp mem
  have n := size_le q
  rw [eq]
  refine ⟨cap,?_⟩
  simp only [csize_prod,csize_nat]
  omega

end HasseJump.Frontier.Exact.Incidence.Coded.Growth
