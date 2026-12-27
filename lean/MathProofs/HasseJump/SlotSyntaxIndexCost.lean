import MathProofs.HasseJump.SlotSyntaxTime

/-! # The index and vertex algorithms need only the single-expression bound

No correctness or validity assumption enters the running time argument.
The field length bounds even the intermediate cursors on malformed codes.
-/
namespace HasseJump.Clique.Slots.Syntax
open HasseTreedepth Param
open Binary (Word)
variable {M : CostModel} {solve : Solver} {g : ℕ → ℕ}

def querySize (g : ℕ → ℕ) (q : Query) := csize q + g (q.1.1+2)

private theorem carrier_le (q : Query) : q.1.2.1 ≤ csize q :=
  (Nat.le_succ q.1.2.1).trans ((csize_fst_le q.1.2).trans
    ((csize_snd_le q.1).trans (csize_fst_le q)))

theorem walk_size (solve : Solver) (q : Query) : csize (walk solve q) ≤ 9*(2*q.1.2.1)+6 :=
  BinaryIndex.cursor_size (ask := fun w => reply solve (q,w)) (m := 2*q.1.2.1)
    (fun w _ => (reply_length solve q w).le) q.2.2.1 q.2.2.2 (List.range (2*q.1.2.1))
    List.length_range.le

theorem walk_time (p : Within M (charge g) solve) :
    Within M (querySize g) (walk solve) := by
  obtain ⟨τ,exec,c,e,lim⟩ := (reply_time p).1
  let T := fun q : Query => c * ((7*querySize g q + 2)+1)^e
  have bound (q : Query) (w : Word) (hw : w.length ≤ 2*q.1.2.1) : τ (q,w) ≤ T q := by
    have sz : csize (q,w) + g (q.1.1+2) ≤ 7*querySize g q + 2 := by
      rw [csize_prod,querySize]
      have len := csize_bools w
      have n := carrier_le q
      omega
    exact (lim (q,w)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.succ_le_succ sz) e))
  have m : PTS M fun q : Query => 2*q.1.2.1 := (PTS.const 2).mul PTS.fst.snd'.fst'
  have mode : PTS M fun q : Query => q.2.2.1 := PTS.snd.snd'.fst'
  have arg : PTS M fun q : Query => q.2.2.2 := PTS.snd.snd'.snd'
  obtain ⟨u,pu,run⟩ := BinaryIndex.run_time m mode arg exec bound
    (fun q w _ => (reply_length solve q w).le)
  have base : PolyIn (fun q : Query => csize q) (querySize g) :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have slots : PolyIn (fun q : Query => 2*q.1.2.1) (querySize g) :=
    (PolyIn.const 2).mul (base.mono carrier_le)
  have power : PolyIn (fun z : ℕ => c * (z+1)^e) id := ⟨c,e,fun _ => le_rfl⟩
  have cost : PolyIn T (querySize g) :=
    PolyIn.comp (f := fun q => 7*querySize g q + 2) power
      (((PolyIn.const 7).mul PolyIn.self).add (PolyIn.const 2))
  exact ⟨⟨_,run,(PolyIn.comp (f := id) pu base).add (slots.mul cost)⟩,
    (((PolyIn.const 9).mul slots).add (PolyIn.const 6)).mono (walk_size solve)⟩

theorem optimal_time (p : Within M (charge g) solve) :
    Within M (fun q : PosetCode × Source × Word => csize q + g (q.2.1.1+2))
      (optimal solve) := by
  have input : PTS M fun q : PosetCode × Source × Word =>
      (q.2.1,(true,0),true,q.2.2) :=
    PTS.snd.fst'.pair ((PTS.const (true,0)).pair ((PTS.const true).pair PTS.snd.snd'))
  have order : PTS M fun q : PosetCode × Source × Word => q.1 := PTS.fst
  have r := Within.pre (r := fun q : Query => g (q.1.1+2))
    input (walk_time p) (fun q => g (q.2.1.1+2)) (fun _ => rfl)
  have finish : PTS M fun q : PosetCode × BinaryIndex.Cursor => Machine.vertices (q.1,q.2.1) :=
    (PTS.fst.pair PTS.snd.fst').comp Machine.pts_vertices
  exact ((Within.of_pts order (fun _ => Nat.le_add_right _ _)).pair r).post finish

end HasseJump.Clique.Slots.Syntax
