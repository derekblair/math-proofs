import MathProofs.TomarPencil.MixedLatin

/-! A track selects one class in each square of one cyclic order.
Both the classes and their paired fifth labels must be distinct. -/
namespace TomarPencil.Mixed

def Track (p : Panel) (x : Vec) : Prop := x ∈ perms ∧ pick p x ∈ perms

theorem trace_track {v : Rule} (h : v.valid) {i : ℕ} (j : i < 3) :
    Track (sheet v) (traceAt v i) := by
  have all : rules.all (fun r => offsets.all fun m =>
      perms.contains (traceAt r m) && perms.contains (pick (sheet r) (traceAt r m))) = true := by
    decide +kernel
  simpa [Track] using List.all_eq_true.mp
    (List.all_eq_true.mp all v (Rule.mem h)) i (mem_offsets j)

theorem trace_ne {v : Rule} {i j : ℕ} (a : i < 3) (b : j < 3) (e : i ≠ j) :
    traceAt v i ≠ traceAt v j := by
  intro k
  have t := congrArg Tri.x k
  simp only [traceAt,Tri.tab,Nat.mul_zero,zero_add,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at t
  exact e t

def indexOf (p : Vec) (c : ℕ) := if c = p.x then 0 else if c = p.y then 1 else 2

def undo (p : Panel) : Panel := p.map fun row => Tri.tab (indexOf row)

def reorder (p : Panel) (a : Grid) : Grid :=
  let f (q : Vec) (u : Panel) := u.map fun w => q.map w.at3
  ⟨f (undo p).x a.x,f (undo p).y a.y,f (undo p).z a.z⟩

theorem by_rule {v : Rule} (h : v.valid) (a : Grid) : reorder (sheet v) a = byLabel v a := by
  have inv : rules.all (fun r => decide (undo (sheet r) =
      Tri.tab (fun k => Tri.tab fun c => (r.s * (c + 9 - (r.t*k + r.u))) % 3))) = true := by
    decide +kernel
  have eq := of_decide_eq_true (List.all_eq_true.mp inv v (Rule.mem h))
  simp only [reorder,eq,Tri.tab,Tri.map,byLabel,reindex,Tri.at3,Nat.mod_mod]

def omittedA (r a : Grid) (j : ℕ) (x : Vec) : Vec :=
  Tri.tab fun k => third r a k (k+3-j) (x.at3 k)

def omittedB (r b : Grid) (j : ℕ) (x : Vec) : Vec :=
  Tri.tab fun k =>
    let l := k+3-j
    third r.transpose b l k (x.at3 l)

theorem trace_read (v : Rule) (i k : ℕ) : (traceAt v i).at3 k = (v.s*v.t*k+i) % 3 := by
  have eq : v.s*v.t*k % 3 = v.s*v.t*(k%3) % 3 := by
    rw [Nat.mul_mod (v.s*v.t) k,Nat.mul_mod (v.s*v.t) (k%3),Nat.mod_mod]
  conv => rhs; rw [Nat.add_mod,eq,← Nat.add_mod]
  unfold traceAt Tri.tab Tri.at3
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h|h|h <;> rw [h] <;> rfl

theorem left_trace (r a : Grid) (j i : ℕ) :
    omittedA r a j (traceAt standard i) = lineA r a j i := by
  unfold omittedA lineA
  apply congrArg Tri.tab
  funext k
  rw [trace_read]
  simp only [standard,one_mul,third,Tri.at3,Nat.mod_mod]

theorem right_trace (r b : Grid) (v : Rule) (j i : ℕ) :
    omittedB r b j (traceAt v i) = lineB r b v j i := by
  simp only [omittedB,lineB,trace_read]
  simp only [third,Tri.at3,Nat.mod_mod]

theorem each_of_forall {p : ℕ → Bool} (h : ∀ i < 3, p i = true) : each p = true := by
  simp only [each,h 0 (by decide),h 1 (by decide),h 2 (by decide),Bool.and_self]

theorem distinct_of_forall (p : ℕ → Vec)
    (h : ∀ i < 3, ∀ j < 3, i ≠ j → agreements (p i) (p j) ≤ 1) :
    distinct (Tri.tab p) = true := by
  simp only [distinct,Tri.tab,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true (h 0 (by decide) 1 (by decide) (by decide)),decide_eq_true (h 0 (by decide) 2 (by decide) (by decide))⟩,
    decide_eq_true (h 1 (by decide) 2 (by decide) (by decide))⟩

theorem all_of_forall {α : Type} (p : ℕ → α) (q : α → Bool)
    (h : ∀ i < 3, q (p i) = true) : (Tri.tab p).all q = true := by
  simp only [Tri.tab,Tri.all,Bool.and_eq_true]
  exact ⟨⟨h 0 (by decide),h 1 (by decide)⟩,h 2 (by decide)⟩

end TomarPencil.Mixed
