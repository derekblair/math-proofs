import MathProofs.PolyspacePoset.BitReturn

/-! Signed work records. The unbounded integer is used only
in the specification. The stored coefficient is its residue.
A child consumes one component and appends the chosen sites
and doors. Siblings are emitted in expansion order. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

def signedTape {d : ℕ} (cs : List ℕ) (v : Word d) (fs gs c : List ℕ) (bs : Strip) :=
  keyList cs ++ (wordFields v ++ (keyList fs ++ (keyList gs ++ (keyList c ++ bs))))

def pendingCall (u : Strip) : Source := .call :: (u.map Mark.bit ++ [.endArg])

structure Signed (s : Sample) where
  rest : List (Component (Vertex s))
  term : TermData (Vertex s)

variable {s : Sample}

def Signed.safe (p : Signed s) :=
  p.term.sites.length + Volume.mass p.rest ≤ s.n ∧
  p.term.doors.length + Volume.mass p.rest ≤ s.n

def Signed.tape (p : Signed s) :=
  let e := vertexKey s
  signedTape (p.rest.map e.up.code) (p.term.coeff : Word (precision s.n))
    (p.term.sites.map (siteKey e)) (p.term.doors.map (doorKey e))
    ((coreLabels s).map e.code) (flagTape s)

def Signed.children (p : Signed s) : List (Signed s) :=
  match p.rest with
  | [] => []
  | a::l => (termsFor a).map fun b => ⟨l,p.term.extend b⟩

def Signed.calls (p : Signed s) := p.children.flatMap fun t => pendingCall t.tape

def opening (s : Sample) : Signed s := ⟨residual s,⟨1,[],[]⟩⟩

theorem opening_safe (s : Sample) : (opening s).safe := by
  have h := (route_recovery (distinct_points s) (decomp_perm _ (select (points s)))).1
  rw [points_size] at h
  exact ⟨(Nat.add_le_add_right (Nat.zero_le _) _).trans h.le,
    (Nat.add_le_add_right (Nat.zero_le _) _).trans h.le⟩

theorem child_sizes {α : Type} (a : Component α) (t : TermData α) (h : t ∈ termsFor a) :
    t.sites.length = Volume.labels a ∧ t.doors.length ≤ Volume.labels a := by
  cases a <;> simp only [termsFor,List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl <;> simp [Volume.labels]
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Volume.labels]

theorem Signed.safe_child {p q : Signed s} (h : p.safe) (e : q ∈ p.children) :
    q.safe ∧ q.rest.length+1 = p.rest.length := by
  unfold children at e
  cases g : p.rest with
  | nil => simp [g] at e
  | cons a l =>
    rw [g] at e
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
    obtain ⟨u,v⟩ := child_sizes a b hb
    simp only [safe,g,Volume.mass,List.map_cons,List.sum_cons,TermData.extend,List.length_append,
      List.length_cons] at h ⊢
    exact ⟨⟨by omega,by omega⟩,trivial⟩

end PolyspacePoset.Store.Physical.Builder
