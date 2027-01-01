import MathProofs.DyadicRank.StoredPassCommit
import MathProofs.DyadicRank.StoredPassSeek
import MathProofs.DyadicRank.StoredPassLoad

/-! Only the file end and the two moving cursors are needed at a
run boundary. The fuel argument bounds the number of runs by the
number of keys. It does not control the detection of boundaries. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code

def program (q a endPos : ℕ) : ℕ → ℕ → ℕ → Code ℕ
  | 0, _, r => done r
  | fuel+1, p, r =>
    if p < endPos then
      seq (fun z : ℕ × ℕ =>
        seq (fun o =>
          match o with
          | none => program q a endPos fuel z.2 r
          | some i => seq (fun _ => program q a endPos fuel z.2 (r+1))
              (commit q a r i z.1))
          (search (List.range a)))
        (gather q a (endPos-p) p)
    else done r

def Output (a : ℕ) (h : Store) : ℕ → List ℕ → List Record → Prop
  | _, [], [] => True
  | r, x :: xs, e :: es => Entry a r h x e ∧ Output a h (r+1) xs es
  | _, _, _ => False

def Names (xs : List ℕ) (h : Store) (w : ℕ) :=
  ∀ i < xs.length, h (Site.pool i) = xs[i]?.getD 0 ∧ h (Site.pool i) < 2^w

variable {q w p r a : ℕ} {xs : List ℕ} {h g : Store}

theorem Names.copy (hx : Names xs h w) (hf : Fixed r a h g) : Names xs g w := by
  intro i hi
  rw [hf.names]
  exact hx i hi

theorem empty (q a w p r fuel : ℕ) (h : Store) :
    Steps w (program q a p fuel p r) h r h [] := by
  cases fuel with
  | zero => exact .stop
  | succ fuel => rw [program,ite_eq_right (lt_irrefl p)]; exact .stop

set_option maxHeartbeats 1200000 in
theorem program_spec (hq : 0 < q) (hw : q ≤ 2^w) (hx : Names xs h w)
    {cs : List (List ℕ)} (hc : Blocks xs.length cs)
    (hf : File h p cs.flatten) (hk : ∀ k ∈ cs.flatten, k < 2^w)
    {m : Array ℕ} (hm : Square xs.length h m)
    {fuel : ℕ} (ht : cs.length ≤ fuel) (r : ℕ) :
    let a := xs.length
    let z := drive q xs cs m
    ∃ g, Steps w (program q a (p+cs.flatten.length) fuel p r) h
          (r+z.result.kept.length) g (trace q a cs m p r) ∧
      Fixed r a h g ∧ Output a g r z.result.kept z.tape := by
  induction cs generalizing h p m fuel r with
  | nil =>
    exact ⟨h,empty ..,⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,trivial⟩
  | cons c cs ih =>
    cases fuel with
    | zero => simp at ht
    | succ fuel =>
      have ht' := Nat.le_of_succ_le_succ ht
      rw [List.flatten_cons] at hf hk
      have hn := hc.1
      have hl := List.length_pos_iff.mpr hn
      have hj : label xs.length c < 2^w := (Nat.div_le_self _ _).trans_lt
        (hk _ (List.mem_append_left _ (head_mem hn)))
      have hk' : ∀ k ∈ cs.flatten, k < 2^w :=
        fun _ h => hk _ (List.mem_append_right _ h)
      obtain ⟨u,hu,hv,hp⟩ := gather_spec hq hw hm hf hc
      have hf' := hf.rest.copy (g := u) (hp.fixed r).keys
      have hx' := hx.copy (hp.fixed r)
      have hm' := hp.square hm
      simp only [program,List.flatten_cons,List.length_append,ite_eq_left
        (show p < p+(c.length+cs.flatten.length) by omega),Nat.add_sub_cancel_left,
        trace,drive]
      rw [← Nat.add_assoc p c.length]
      split
      next he =>
        obtain ⟨g,hg,hr,ho⟩ := ih hx' hc.2.2.2 hf' hk' hm' ht' r
        refine ⟨g,?_,(hp.fixed r).join hr,ho⟩
        simp only [he,List.append_assoc]
        apply hu.thenDo
        apply (no_pivot hv he).thenDo
        exact hg
      next i he =>
        have hi := List.mem_range.mp (List.mem_of_find?_eq_some he)
        obtain ⟨b,hb,hb',fb,eb⟩ :=
          commit_spec hq hw hm' hv hi (hx' i hi).2 hj r
        obtain ⟨g,hg,hr,ho⟩ := ih (hx'.copy fb) hc.2.2.2 (hf'.copy fb.keys) hk' hb' ht' (r+1)
        rw [(hx' i hi).1] at eb
        refine ⟨g,?_,(hp.fixed r).join (fb.join hr.prev),eb.keep hr,ho⟩
        simp only [he,List.append_assoc,List.length_cons,clear_eq]
        rw [Nat.add_comm (drive q xs cs (update q xs.length m
          (sample q xs.length m c) i)).result.kept.length 1, ← Nat.add_assoc r 1]
        apply hu.thenDo
        apply (found hv he).thenDo
        apply hb.thenDo
        exact hg

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
