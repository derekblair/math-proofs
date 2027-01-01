import MathProofs.DyadicRank.StoredPassKeys

/-! Read the column label, then discover the next key cursor with
no supplied partition of the file. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code

def gather (q a fuel p : ℕ) : Code (ℕ × ℕ) :=
  read (key p) fun k =>
    seq (fun _ => seq (fun u => done (k/a,u)) (consume q a (k/a) fuel p)) (reset a)

variable {a w q p : ℕ} {h : Store} {m : Array ℕ} {c : List ℕ} {cs : List (List ℕ)}

theorem flatten_empty (hs : Blocks a cs) : cs.flatten.isEmpty = cs.isEmpty := by
  cases cs with
  | nil => rfl
  | cons d ds =>
    have hd := hs.1
    cases d with
    | nil => contradiction
    | cons => rfl

theorem gather_spec (hq : 0 < q) (hw : q ≤ 2^w) (hm : Square a h m)
    (hf : File h p (c ++ cs.flatten)) (hc : Blocks a (c :: cs)) :
    ∃ g, Steps w (gather q a (c.length+cs.flatten.length) p) h
        (label a c,p+c.length) g (load a p c cs) ∧
      Vector a g (cell (sample q a m c)) ∧ Local a h g := by
  obtain ⟨hn,he,hl,hs⟩ := hc
  have hk : h (key p)/a = label a c := by
    cases c with
    | nil => contradiction
    | cons k c => exact congrArg (· / a) hf.1
  obtain ⟨u,hu,hv,hp⟩ := reset_spec w a h
  obtain ⟨g,hg,hz,ho⟩ := consume_spec hq hw (hp.square hm) hv
    (hf.copy (fun i => hp (key i) (by simp))) he hl
  refine ⟨g,?_,value_spec hz,hp.chain ho⟩
  rw [gather,load,List.append_assoc,List.append_assoc,List.singleton_append]
  refine .get ?_
  rw [hk]
  rw [boundary,flatten_empty hs] at hg
  apply hu.thenDo
  simpa only [List.append_nil] using
    hg.thenDo (f := fun i => done (label a c,i)) (.stop)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
