import MathProofs.HasseJump.ExpressionPendantSuffix

/-! # A pendant path on an arbitrary numbered core

The ray is indexed from its attachment point at zero. Values outside
the indicated interval are immaterial.
-/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param Term Finset Exterior
open Profiles (target width)

structure Ray (p : Poset) (n : ℕ) where
  r : ℕ → Fin p.code.N
  inj : ∀ i ≤ n, ∀ j ≤ n, r i = r j → i = j
  adj : ∀ i < n, ∀ x, target false p (r (i+1)) x ↔
    x = r i ∨ (i+1 < n ∧ x = r (i+2))

namespace Ray
variable {p : Poset} {n k : ℕ} (q : Ray p n)

def names (i : Fin n) := q.r (i.val+1)

theorem injective : Function.Injective q.names := by
  intro i j eq
  exact Fin.ext (Nat.succ.inj (q.inj _ i.isLt _ j.isLt eq))

theorem path (i j : Fin n) :
    target false p (q.names i) (q.names j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by
  rw [names,names,q.adj i.val i.isLt]
  constructor
  · rintro (eq | ⟨h,eq⟩)
    · exact .inr (q.inj _ j.isLt _ i.isLt.le eq)
    exact .inl (Nat.succ.inj (q.inj _ h _ j.isLt eq.symm))
  rintro (eq|eq)
  · exact .inr ⟨by omega,congrArg q.r (by omega)⟩
  exact .inl (congrArg q.r eq)

def more := suffixSet q.names 4

theorem more_iff (x) : x ∈ q.more ↔ x.val ∈ extras q.names := by
  rw [more,suffix_mem,extras_iff]

theorem beyond (i : ℕ) (hi : i ≤ n) (x : Fin p.code.N) (e : x = q.r i) (out : x ∉ q.more) :
    i ≤ 4 := by
  by_contra! h
  exact out ((suffix_mem _ _ _).mpr ⟨⟨i-1,by omega⟩,by simp only; omega,by
    change q.r (i-1+1) = x
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),← e]⟩)

variable (d : Bool) (long : 4 ≤ n)

include long in
theorem stem_path (i j : Fin 5) : touches (target d p) (q.r i.val) (q.r j.val) ↔
    i.val+1 = j.val ∨ j.val+1 = i.val := by
  rw [tail_adj]
  have basic (a b : Fin 5) (pos : 0 < a.val) : target false p (q.r a.val) (q.r b.val) ↔
      a.val+1 = b.val ∨ b.val+1 = a.val := by
    have step := q.adj (a.val-1) (by omega) (q.r b.val)
    rw [Nat.sub_add_cancel pos] at step
    rw [step]
    constructor
    · rintro (eq|⟨h,eq⟩)
      · have := q.inj _ (by omega : b.val ≤ n) _ (by omega : a.val-1 ≤ n) eq
        omega
      have := q.inj _ (by omega : b.val ≤ n) _ (by omega : a.val-1+2 ≤ n) eq
      omega
    rintro (e|e)
    · exact .inr ⟨by omega,congrArg q.r (by omega)⟩
    exact .inl (congrArg q.r (by omega))
  by_cases a : 0 < i.val
  · exact basic i j a
  by_cases b : 0 < j.val
  · exact (or_comm.trans (basic j i b)).trans or_comm
  have e : i.val = j.val := by omega
  rw [e]
  exact iff_of_false (Cuts.no_loop _ p _) (by omega)

def strip (long : 4 ≤ n) : Strip (Fin p.code.N) where
  d := d
  G := target d p
  v i := q.r i.val
  E := q.more
  D := ListedTail (extras q.names)
  path := q.stem_path d long
  base := by
    intro i m
    obtain ⟨j,h,e⟩ := (suffix_mem _ _ _).mp m
    have := q.inj _ j.isLt i.val (by omega) e
    omega
  near := by
    intro x y mx ny e
    have onRay : ∃ i : Fin n, x = q.names i := by
      rcases mx with ⟨j,h,rfl⟩|m
      · exact ⟨⟨j.val-1,by omega⟩,congrArg q.r (Nat.sub_add_cancel h).symm⟩
      obtain ⟨j,_,eq⟩ := (suffix_mem _ _ _).mp m
      exact ⟨j,eq.symm⟩
    obtain ⟨i,rfl⟩ := onRay
    rcases (q.adj i.val i.isLt y).mp ((tail_adj d p _ _).mp e) with eq|⟨lt,eq⟩
    · exact ⟨⟨_,Nat.lt_succ_of_le (q.beyond _ i.isLt.le _ eq ny)⟩,eq⟩
    exact ⟨⟨_,Nat.lt_succ_of_le (q.beyond _ lt _ eq ny)⟩,eq⟩
  small := by
    intro A sub
    exact .inr ⟨0,fun x m => iff_of_false (fun a => sub x a ((q.more_iff _).mpr m)) (by simp)⟩
  large := by
    intro A sub
    exact .inr ⟨(extras q.names).length,fun x m => by
      rw [List.take_length]
      exact iff_of_true (sub ((q.more_iff _).mpr m)) m⟩

end Ray
end HasseJump.Clique.Search.Pendant
