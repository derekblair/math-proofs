import MathProofs.DyadicRank.StoredArchiveSweep

/-! Dispatch in preorder, visiting both orientations before the
children. No graph, cut list or rank bound enters the scheduler. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive

def cuts : ℕ → ℕ → ℕ → List Job
  | 0, _, _ => []
  | d+1, i, a =>
    if a < 2 then [] else
      let k := a/2
      ⟨i,k,(i+k,i+a)⟩ :: ⟨i+k,a-k,(i,i+k)⟩ ::
        (cuts d i k ++ cuts d (i+k) (a-k))

variable {n i a d q h r w : ℕ} {N : Rows}

theorem halves_eq (i a : ℕ) :
    left (List.range' i a) = List.range' i (a/2) ∧
      right (List.range' i a) = List.range' (i+a/2) (a-a/2) := by
  simp only [left,right,List.length_range',List.take_range'_of_length_ge (Nat.div_le_self ..),
    List.drop_range',Nat.mul_one,and_self]

theorem shore_eq (i : ℕ) (ha : 0 < a) : span (List.range' i a) = (i,i+a) := by
  have he : (List.range' i a).headD 0 = i := by
    cases a with
    | zero => omega
    | succ a => rfl
  rw [span,he,List.length_range']

theorem cuts_count (hx : a ≤ 2^d) : (cuts d i a).length = 2*(a-1) := by
  induction d generalizing i a with
  | zero => simp only [pow_zero] at hx; simp [cuts,show a-1 = 0 by omega]
  | succ d ih =>
    rw [cuts]
    split
    · simp only [List.length_nil]; omega
    · rw [pow_succ] at hx
      rw [List.length_cons,List.length_cons,List.length_append,ih (by omega),ih (by omega)]
      omega

theorem safe_cuts (hi : i+a ≤ n)
    (hp : (tree (Raw.compact N) (pick q) h d (List.range' i a)).peak ≤ r) :
    ∀ j ∈ cuts d i a, Safe n q h r N j := by
  induction d generalizing i a with
  | zero => simp [cuts]
  | succ d ih =>
    rw [cuts]
    split
    · simp
    · rename_i ha
      rw [tree,List.length_range',ite_eq_right ha,(halves_eq i a).1,(halves_eq i a).2] at hp
      simp only [splitGrid,max_le_iff,shore_eq i (show 0 < a/2 by omega),
        shore_eq (i+a/2) (show 0 < a-a/2 by omega),
        show i+a/2+(a-a/2) = i+a by omega] at hp
      intro j hj
      simp only [List.mem_cons,List.mem_append] at hj
      rcases hj with rfl | rfl | hj | hj
      · exact ⟨by dsimp; omega,hi,hp.1.1⟩
      · exact ⟨by dsimp; omega,by dsimp; omega,hp.1.2⟩
      · exact ih (by omega) hp.2.1 j hj
      · exact ih (by omega) hp.2.2 j hj

theorem price_cuts (N : Rows) (q w h d i a : ℕ) :
    price q w h N (cuts d i a) = Pool.totalPrice q w h N d (List.range' i a) := by
  induction d generalizing i a with
  | zero => rfl
  | succ d ih =>
    rw [cuts,Pool.totalPrice,List.length_range']
    split
    · rfl
    · dsimp only
      rw [(halves_eq i a).1,(halves_eq i a).2,shore_eq i (show 0 < a/2 by omega),
        shore_eq (i+a/2) (show 0 < a-a/2 by omega),show i+a/2+(a-a/2) = i+a by omega,← ih,← ih]
      simp only [price,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
        Job.price,Job.rows,Nat.add_assoc]

def reserve (r a v : ℕ) := (2+r)*a+v

theorem space_cuts (N : Rows) (r d i a : ℕ) :
    space r N (cuts d i a) ≤ d*reserve r a (volume N (List.range' i a)) := by
  induction d generalizing i a with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [cuts]
    split
    · exact Nat.zero_le _
    · have hv := volume_append N (left (List.range' i a)) (right (List.range' i a))
      rw [halves,(halves_eq i a).1,(halves_eq i a).2] at hv
      have he : reserve r a (volume N (List.range' i a)) =
          reserve r (a/2) (volume N (List.range' i (a/2))) +
            reserve r (a-a/2) (volume N (List.range' (i+a/2) (a-a/2))) := by
        rw [hv,reserve,reserve,reserve,← Nat.add_add_add_comm,← Nat.mul_add,
          Nat.add_sub_of_le (Nat.div_le_self ..)]
      have hu := Nat.add_le_add (ih i (a/2)) (ih (i+a/2) (a-a/2))
      rw [← Nat.mul_add,← he] at hu
      rw [Nat.succ_mul,Nat.add_comm (d*_)]
      simp only [space,List.map_cons,List.sum_cons,List.map_append,List.sum_append,Job.allow,
        Job.rows] at hu ⊢
      rw [← Nat.add_assoc _ _ (_+_)]
      refine Nat.add_le_add ?_ hu
      rw [he,reserve,reserve,Nat.add_mul,Nat.add_mul]
      omega

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
