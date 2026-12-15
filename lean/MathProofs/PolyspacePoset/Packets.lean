import MathProofs.PolyspacePoset.FlatExecution

/-! Finite local programs with calls to a first-order controller.
The depth parameter bounds simultaneous calls. Siblings both get
the same remaining depth. The observed count is cumulative. -/
namespace PolyspacePoset.Store

inductive Packet (α : Type)
  | block (c : Code)
  | ask (x : α)
  | seq (x y : Packet α)
  | branch (i : ℕ) (x y : Packet α)

structure Trace where
  out : Report
  calls : ℕ
  complete : Bool

variable {α : Type} {f : α → Packet α} {h d : ℕ} {x y : Packet α} {p q : Code}

def Packet.exec (next : α → Memory → Trace) : Packet α → Memory → Trace
  | .block c,m => ⟨run c m,0,true⟩
  | .ask t,m => next t m
  | .seq u v,m =>
    let a := u.exec next m
    let b := v.exec next a.out.mem
    ⟨⟨b.out.mem,a.out.ticks+b.out.ticks,max a.out.top b.out.top⟩,
      a.calls+b.calls,a.complete && b.complete⟩
  | .branch i u v,m =>
    let b := if m i then u.exec next m else v.exec next m
    ⟨⟨b.out.mem,1+b.out.ticks,max (i+1) b.out.top⟩,b.calls,b.complete⟩

def drive (expand : α → Packet α) : ℕ → α → Memory → Trace
  | 0,_,m => ⟨⟨m,0,0⟩,0,false⟩
  | k+1,t,m =>
    let r := (expand t).exec (drive expand k) m
    ⟨r.out,1+r.calls,r.complete⟩

def Accounts (h : ℕ) (a : Trace) (b : Report) :=
  a.out = b ∧ a.calls ≤ h*b.ticks ∧ a.complete = true

def Simulates (f : α → Packet α) (h : ℕ) (x : Packet α) (p : Code) :=
  ∀ k, h ≤ k → ∀ m, Accounts h (x.exec (drive f k) m) (run p m)

def Productive (p : Code) := ∀ m, 0 < (run p m).ticks

theorem block_ok (p : Code) : Simulates f h (.block p) p :=
  fun _ _ _ => ⟨rfl,Nat.zero_le _,rfl⟩

theorem Simulates.more (g : Simulates f h x p) (e : h ≤ d) : Simulates f d x p := by
  intro k a m
  obtain ⟨r,b,c⟩ := g k (e.trans a) m
  exact ⟨r,b.trans (Nat.mul_le_mul_right _ e),c⟩

theorem Simulates.change (g : Simulates f h x p) (e : ∀ m, run p m = run q m) :
    Simulates f h x q := by
  intro k a m
  rw [← e]
  exact g k a m

theorem Simulates.seq (g : Simulates f h x p) (j : Simulates f h y q) :
    Simulates f h (.seq x y) (.seq p q) := by
  intro k a m
  obtain ⟨r,b,c⟩ := g k a m
  obtain ⟨s,e,u⟩ := j k a (run p m).mem
  simp only [Accounts,Packet.exec,run,r,s,c,u,Bool.and_self,Nat.mul_add]
  exact ⟨trivial,Nat.add_le_add b e,trivial⟩

theorem Simulates.branch (i : ℕ) (g : Simulates f h x p) (j : Simulates f h y q) :
    Simulates f h (.branch i x y) (.branch i p q) := by
  intro k a m
  rw [Packet.exec,run]
  split
  · obtain ⟨r,b,c⟩ := g k a m
    exact ⟨by simp only [r],b.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)),c⟩
  · obtain ⟨r,b,c⟩ := j k a m
    exact ⟨by simp only [r],b.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)),c⟩

theorem charge {t : α} (g : Simulates f h (f t) p) (j : Productive p) :
    Simulates f (h+1) (.ask t) p := by
  rintro (_|k) a m
  · omega
  obtain ⟨r,b,c⟩ := g k (Nat.le_of_succ_le_succ a) m
  have pos := j m
  exact ⟨r,show 1+_ ≤ _ by rw [Nat.succ_mul]; omega,c⟩

theorem productive_left (h : Productive p) (q : Code) : Productive (.seq p q) :=
  fun m => (h m).trans_le (Nat.le_add_right ..)

theorem productive_right (p : Code) (h : Productive q) : Productive (.seq p q) :=
  fun m => (h (run p m).mem).trans_le (Nat.le_add_left ..)

theorem productive_branch (i : ℕ) (p q : Code) : Productive (.branch i p q) :=
  fun _ => Nat.add_pos_left (by decide) _

end PolyspacePoset.Store
