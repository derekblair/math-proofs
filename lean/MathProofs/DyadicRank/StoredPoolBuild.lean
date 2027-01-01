import MathProofs.DyadicRank.StoredPoolIndex

/-! Scatter the absolute address of each length word by source identifier.
The next address comes from that length, so this pass skips every payload.
Untouched directory cells may have arbitrary contents. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch put store_spec fetch_probes put_probes)
open Arena (narrow narrow_ok)
open Lookup (Packed)

def build : ℕ → ℕ → ℕ → ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, _, _, _, b => (b,0)
  | a+1, src, names, dir, w, b =>
    let x := fetch w names b
    let h := fetch w src b
    let u := put w (dir+w*x.1.val) (narrow w src) b
    let v := build a (src+w+w*h.1.val) (names+w) dir w u.1
    (v.1,x.2+h.2+u.2+v.2)

variable {N : Rows} {xs : List ℕ} {x src names dir w cut : ℕ} {b : Bank}

theorem scatter_cell (hc : dir+w*x+w ≤ cut) (hr : cut ≤ b.size) (hf : src < 2^w) :
    let c := (put w (dir+w*x) (narrow w src) b).1
    Window dir cut b c ∧ ptr dir w x c = src ∧
      ∀ y ≠ x, ptr dir w y c = ptr dir w y b := by
  obtain ⟨hu,he⟩ := store_spec (narrow w src) (hc.trans hr)
  refine ⟨hu.widen (Nat.le_add_right ..) hc,
    (congrArg Fin.val he).trans (narrow_ok _ _ hf),fun y hy => ?_⟩
  refine congrArg Fin.val (hu.read (k := dir+w*y) (w := w) ?_)
  rw [Nat.add_assoc,Nat.add_assoc,← Nat.mul_succ,← Nat.mul_succ]
  exact (lt_or_gt_of_ne hy).imp
    (fun h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    (fun h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

set_option maxHeartbeats 600000 in
theorem build_cells (hd : xs.Nodup) (hn : Packed names w b xs)
    (hp : Packed src w b (Emit.serial N xs)) (he : names+w*xs.length ≤ dir)
    (hs : src+w*(Emit.serial N xs).length ≤ dir) (hc : ∀ x ∈ xs, dir+w*x+w ≤ cut)
    (hw : 0 < w) (hf : dir ≤ 2^w) (hl : dir ≤ cut) (hr : cut ≤ b.size) :
    let z := build xs.length src names dir w b
    Index N xs dir w cut z.1 ∧ Window dir cut b z.1 ∧
      (∀ y ∉ xs, ptr dir w y z.1 = ptr dir w y b) ∧ z.2 = xs.length*(3*w) := by
  induction xs generalizing src names b with
  | nil =>
    exact ⟨⟨hc,by simp,by simp,hl⟩,Window.refl ..,fun _ _ => rfl,(Nat.zero_mul _).symm⟩
  | cons x xs ih =>
    obtain ⟨hx,hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨hx',hn'⟩ := Emit.packed_cons.mp hn
    rw [Emit.serial] at hp
    obtain ⟨hh,hp'⟩ := Emit.packed_cons.mp hp
    obtain ⟨ha,ht⟩ := Emit.packed_append.mp hp'
    have hb : Packed src w b (block N x) := Emit.packed_cons.mpr ⟨hh,ha⟩
    rw [List.length_cons,Nat.mul_succ] at he
    rw [Emit.serial,List.length_cons,List.length_append,Nat.mul_succ,Nat.mul_add] at hs
    have hb' : src+w*(block N x).length ≤ dir := by
      rw [block,List.length_cons,Nat.mul_succ]
      omega
    obtain ⟨hu,hu',hsame⟩ := scatter_cell (src := src) (hc x List.mem_cons_self) hr
      (lt_of_lt_of_le (by omega) hf)
    obtain ⟨hi,hv,hfree,hcost⟩ := ih hd' (hn'.keep hu (.inl (by omega)))
      (ht.keep hu (.inl (by omega))) (by omega) (by omega)
      (fun y hy => hc y (List.mem_cons_of_mem x hy)) (hr.trans_eq hu.size.symm)
    have hwin := hu.trans hv
    have hptr := (hfree x hx).trans hu'
    simp only [List.length_cons,build,hx',hh,fetch_probes,put_probes]
    refine ⟨⟨hc,?_,?_,hl⟩,hwin,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [hptr]
        exact hb.keep hwin (.inl hb')
      · exact hi.rows y hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [hptr]
        exact hb'
      · exact hi.ends y hy
    · intro y hy
      exact (hfree y (fun h => hy (List.mem_cons_of_mem x h))).trans
        (hsame y (fun h => hy (List.mem_cons.mpr (.inl h))))
    · rw [hcost,Nat.succ_mul xs.length]
      omega

theorem build_spec (hd : xs.Nodup) (hn : Packed names w b xs)
    (hp : Packed src w b (Emit.serial N xs)) (he : names+w*xs.length ≤ dir)
    (hs : src+w*(Emit.serial N xs).length ≤ dir) (hc : ∀ x ∈ xs, dir+w*x+w ≤ cut)
    (hw : 0 < w) (hf : dir ≤ 2^w) (hl : dir ≤ cut) (hr : cut ≤ b.size) :
    let z := build xs.length src names dir w b
    Index N xs dir w cut z.1 ∧ Window dir cut b z.1 ∧ z.2 = xs.length*(3*w) := by
  obtain ⟨hi,hu,_,heq⟩ := build_cells hd hn hp he hs hc hw hf hl hr
  exact ⟨hi,hu,heq⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
