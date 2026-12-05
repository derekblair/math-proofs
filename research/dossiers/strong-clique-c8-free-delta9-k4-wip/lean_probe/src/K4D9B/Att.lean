module

public import K4D10S.ChordSound

/-!
K4D9B.Att — Bool leaf checker for the gate-0B degree-≤3 attachment certificates n → n+1 (9 → 10, 10 → 11; core Lean,
no Mathlib; native, Neon review pending). `child n P Nb` adds vertex `n` to the parent `P` joined to `Nb`.
Certificates: `.c8 c` an 8-cycle of the child; `.deg v` a vertex of degree > 9; `.d7 s` 7 distinct vertices spanning
≥ 18 edges; `.iso t p` a bijection `p` of `0..n` with child(i,j) = t(p i, p j).
`c8B_sound`: an `.c8` certificate refutes `C8free (n+1) g` for every `g ⊇ child`.
-/

@[expose] public section
namespace K4D9B
open K4D10S.CS

inductive AC
  | c8 (c : List Nat)
  | deg (v : Nat)
  | d7 (s : List Nat)
  | iso (t : Nat) (p : List Nat)

def child (n P : Nat) (Nb : List Nat) : Nat := Nb.foldl (fun A u => add A u n) P

def c8B (m A : Nat) (c : List Nat) : Bool := witOK m A c && has A (c.getD 0 0) (c.getD 1 0)

def ec7 (A : Nat) (s : List Nat) : Nat :=
  ((List.range 7).flatMap (fun i => (List.range 7).filter (fun j => decide (i < j) &&
    has A (s.getD i 0) (s.getD j 0)))).length

def isoB (m A T : Nat) (p : List Nat) : Bool :=
  p.length == m && nodupB p && p.all (· < m) &&
    (List.range m).all (fun i => (List.range m).all (fun j => has A i j == has T (p.getD i 0) (p.getD j 0)))

def attOK (n P : Nat) (Nb : List Nat) : AC → Bool
  | .c8 c => c8B (n + 1) (child n P Nb) c
  | .deg v => decide (v < n + 1) && decide (9 < deg (n + 1) (child n P Nb) v)
  | .d7 s => s.length == 7 && nodupB s && s.all (· < n + 1) && decide (18 ≤ ec7 (child n P Nb) s)
  | .iso t p => isoB (n + 1) (child n P Nb) t p

theorem c8B_sound {m A : Nat} {g : Nat → Nat → Bool} (hm : m ≤ 16) (hI : Inv g A 0) {c : List Nat}
    (h : c8B m A c = true) : ¬ C8free m g := by
  intro hf
  simp only [c8B, witOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hnd⟩, hlt⟩, hw⟩, h01⟩ := h
  have hlt' : ∀ i, c.getD i 0 < 16 :=
    getD_lt (fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hm) (by decide)
  refine hf c hl hnd (fun x hx => hlt x hx) (fun i hi => ?_)
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · have : i = 0 := by omega
    subst this
    exact (hI _ _ (hlt' 0) (hlt' 1)).1 h01
  · have := hw (i - 1) (List.mem_range.2 (by omega))
    have e1 : i - 1 + 1 = i := by omega
    have e2 : (i - 1 + 2) % 8 = (i + 1) % 8 := by omega
    rw [e1, e2] at this
    exact (hI _ _ (hlt' _) (hlt' _)).1 this

end K4D9B
end
