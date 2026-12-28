import MathProofs.DyadicRank.MomentLevelAddressCompare

/-! Scatter a common prefix and one side bit at each vertex of
a final shore. Count a vertex read, a side write, and one read
and one write for each prefix bit. Writes use logical indexing. -/
noncomputable section
namespace DyadicRank.MomentLevel
variable {n : ℕ}

def stamp (p : List Bool) (b : Bool) :
    List (Fin n) → (Fin n → Addr) → (Fin n → Addr) × ℕ
  | [], t => (t,0)
  | x::xs, t =>
    let r := stamp p b xs t
    (Function.update r.1 x (p,b),r.2+(2*p.length+2))

theorem stamp_read (p : List Bool) (b : Bool) (vs : List (Fin n)) (t : Fin n → Addr) (x : Fin n) :
    (stamp p b vs t).1 x = if x ∈ vs.toFinset then (p,b) else t x := by
  induction vs with
  | nil => simp [stamp]
  | cons y ys ih =>
    by_cases he : x = y
    · subst y
      simp [stamp]
    · simp only [stamp,Function.update_of_ne he,ih,List.toFinset_cons,Finset.mem_insert,
        or_iff_right he]

theorem stamp_fee (p : List Bool) (b : Bool) (vs : List (Fin n)) (t : Fin n → Addr) :
    (stamp p b vs t).2 = vs.length*(2*p.length+2) := by
  induction vs with
  | nil => simp [stamp]
  | cons y ys ih => simp only [stamp,ih,List.length_cons,Nat.succ_mul]

/-- Read and write each vertex in a split. At internal nodes also
read the current prefix twice and write both extended prefixes. -/
def paint : ℕ → List (Fin n) → List Bool → (Fin n → Addr) → (Fin n → Addr) × ℕ
  | 0, vs, p, t =>
    let l := stamp p false (left vs) t
    let r := stamp p true (right vs) l.1
    (r.1,l.2+r.2+2*vs.length)
  | d+1, vs, p, t =>
    if vs = [] then (t,0) else
    let l := paint d (left vs) (p ++ [false]) t
    let r := paint d (right vs) (p ++ [true]) l.1
    (r.1,l.2+r.2+2*vs.length+(4*p.length+2))

def prepend (p : List Bool) (u : Addr) : Addr := (p ++ u.1,u.2)

theorem prepend_extend (p : List Bool) (b : Bool) (u : Addr) :
    prepend p (extend b u) = prepend (p ++ [b]) u := by
  simp [prepend,extend,List.append_assoc]

end DyadicRank.MomentLevel
