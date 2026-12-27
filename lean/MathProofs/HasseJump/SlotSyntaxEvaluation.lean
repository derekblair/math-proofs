import MathProofs.HasseJump.SlotSyntaxCost

/-! # A reduction to unconditioned binary histograms

The only external operation acts on one anonymous directed expression.
It never sees the prefix, the vertex names or the requested degree.
The corner with no copies supplies the original unconditioned histogram.
-/
namespace HasseJump.Clique.Slots.Syntax
open HasseTreedepth Param
open Binary (Word)
open Extrema.Program (bins top top_ranked)
open scoped Classical

abbrev Solver := ℕ × Tape → List Word

/-- A fixed-width histogram for each ranked presentation. Only the
resulting words are prescribed. The implementation can order its
internal rows differently from the classical compiler. -/
def Correct (solve : Solver) : Prop :=
  ∀ {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
    {t : Term V K} {E : V → V → Bool},
    t.Presents true (fun x y => E x y = true) →
    ∀ d : V → ℕ, (∀ x y, E x y = true → d x < d y) →
    ∀ (k : ℕ) (c : K → ℕ), Function.Injective c → (∀ i, c i < k) →
      solve (k,anonymous c t) = bins (Extrema.Program.prepare t)

def responses (solve : Solver) (q : ℕ × List (List Tape)) : Packets.Data :=
  q.2.map fun row => row.map fun xs => solve (q.1,xs)

def corner (xs : Packets.Data) : List Word := ((xs.getD 0 []).getD 0 [])

variable {solve : Solver} {n k : ℕ} {t : Term (Fin n) (Fin k)} {E : Fin n → Fin n → Bool}

theorem responses_eq (ok : Correct solve) (pres : t.Presents true (fun x y => E x y = true))
    (d : Fin n → ℕ) (hd : ∀ x y, E x y = true → d x < d y) (w : Word) :
    responses solve (requests (source t,w)) =
      Packets.run (Packets.grid t (prefixRequest n w)) := by
  simp only [responses,requests,source,dimension_eq,Packets.run,Packets.grid,
    List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro a _
  apply List.map_congr_left
  intro b _
  let p := prefixRequest n w
  obtain ⟨h,f,hf⟩ := probe_ranked (copyOwner (marks p false) (marks p true) a b) pres d hd
  rw [expand_eq]
  exact ok h f hf (k+2) (palette k) (palette_injective k) palette_lt

theorem expand_zero (t : Term (Fin n) (Fin k)) (w : Word) :
    expand k w 0 0 (named t) = anonymous Fin.val t := by
  have zero (x : ℕ) (d : Bool) : amount w 0 0 x d = 0 := by
    unfold amount
    cases hit w x d false <;> cases hit w x d true <;> rfl
  unfold expand named anonymous
  induction t with
  | empty i => rfl
  | leaf x i => simp [encode,replace,zero,copiesCode]
  | fork l r il ir =>
    rw [encode,List.flatMap_append,List.flatMap_append,il,ir]
    rfl
  | paint i j t ih =>
    rw [encode,List.flatMap_append,ih]
    rfl
  | link i j t ih =>
    rw [encode,List.flatMap_append,ih]
    rfl

private theorem first {A : Type} (f : ℕ → A) (m : ℕ) (z : A) :
    ((List.range (m+1)).map f).getD 0 z = f 0 := by
  rw [List.range_succ_eq_map,List.map_cons,List.getD_cons_zero]

theorem corner_eq (solve : Solver) (t : Term (Fin n) (Fin k)) (w : Word) :
    corner (responses solve (requests (source t,w))) = solve (k+2,anonymous Fin.val t) := by
  simp only [corner,responses,requests,source,List.map_map,Function.comp_def]
  rw [first,first,expand_zero]

theorem corner_best (ok : Correct solve) (pres : t.Presents true (fun x y => E x y = true))
    (d : Fin n → ℕ) (hd : ∀ x y, E x y = true → d x < d y) (w : Word) :
    top (corner (responses solve (requests (source t,w)))) = Extrema.best t := by
  rw [corner_eq,ok pres d hd (k+2) Fin.val Fin.val_injective (fun i => by omega)]
  exact top_ranked pres d hd

/-- Data for the arithmetic stage. The dimensions are obtained by
scanning only the first two slots per vertex. -/
abbrev Results := ℕ × ℕ × ℕ × Packets.Data

def results (solve : Solver) (q : Input) : Results :=
  (q.1.2.1,dimension q.1.2.1 q.2 false,dimension q.1.2.1 q.2 true,
    responses solve (requests q))

def extract (r : Results) :=
  let m := 2*r.1+1
  Packed.extractWord ((r.1+1)*m) m r.2.1 r.2.2.1 r.2.2.2

def counts (solve : Solver) (q : Input) :=
  Packed.fields q.1.2.1 (extract (results solve q))

theorem extract_eq (ok : Correct solve) (pres : t.Presents true (fun x y => E x y = true))
    (d : Fin n → ℕ) (hd : ∀ x y, E x y = true → d x < d y) (w : Word) :
    extract (results solve (source t,w)) = Packed.packed (Packed.prepare t (prefixRequest n w)) := by
  rw [results,responses_eq ok pres d hd w,Packed.prepare,ite_eq_left (prefix_disjoint n w)]
  simp only [source,dimension_eq,Fintype.card_fin,extract,Packed.packed]

theorem counts_eq (ok : Correct solve) (pres : t.Presents true (fun x y => E x y = true))
    (d : Fin n → ℕ) (hd : ∀ x y, E x y = true → d x < d y) (w : Word) :
    (counts solve (source t,w)).map Binary.value =
      (List.range (n+1)).map fun j => Packed.count E (prefixRequest n w) j := by
  rw [counts,extract_eq ok pres d hd]
  have h := Packed.histogram_eq pres d hd (prefixRequest n w)
  rw [Packed.histogram,Packed.prepare_card,Fintype.card_fin] at h
  exact h

end HasseJump.Clique.Slots.Syntax
