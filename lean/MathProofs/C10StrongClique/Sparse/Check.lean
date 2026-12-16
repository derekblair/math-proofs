import MathProofs.C10StrongClique.Sparse.Budget
import MathProofs.C10StrongClique.Sparse.Transfer

/-! The same certificate is checked at all three degree caps. -/

namespace C10Profile.Sparse
open Ports Contacts
open C8Skeleton (Graph)

structure Proof where
  upper : Graph
  table : Table
  rows : List Estimate
  tree : Budget
  seven : Option (Tree 1)

def Proof.data (p : Proof) : Data 1 := ⟨p.upper,0,[],[]⟩

def Valid (d : ℕ) (l : Rel 1) (p : Proof) :=
  (∀ i : Index, accepts d l p.data i p.rows[i.val]! = true) ∧
    check d l p.data (fun i => value d l p.rows[i.val]!) p.tree = true

instance (d l p) : Decidable (Valid d l p) := by unfold Valid; infer_instance

def atSeven (l : Rel 1) (p : Proof) : Bool :=
  match p.seven with
  | none => decide (Valid 7 l p)
  | some t => Contacts.check 7 [] l (graph p.upper) t

def Certified (gs : List Graph) (g : Graph) (p : Proof) :=
  let l := graph (n := 1) g
  (∀ x y, l x y = l y x) ∧ Tight gs l (graph p.upper) p.table ∧
    atSeven l p = true ∧ Valid 8 l p ∧ Valid 9 l p

instance (gs g p) : Decidable (Certified gs g p) := by unfold Certified; infer_instance

theorem add {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {d : ℕ} {gs : List Graph} {g : Graph} {p : Proof}
    (range : d = 7 ∨ d = 8 ∨ d = 9) (e : Excess G H d) (small : SmallMatching H 6)
    (prior : Gone G H gs) (v : Certified gs g p) : Gone G H (g :: gs) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl|hm
  · intro c min m
    obtain ⟨sym,t,z,a,b⟩ := v
    have model := Sparse.enclose m e.free min prior t
    have ctx : Context G H c d (graph f) p.data :=
      ⟨model,e.sub,e.strong,e.free,e.cap,small⟩
    have finish (h : Valid d (graph f) p) : False :=
      e.big.not_ge (budget ctx sym (fun i => value d (graph f) p.rows[i.val]!)
        (fun i => estimate ctx min i _ (h.1 i)) p.tree h.2)
    rcases range with rfl|rfl|rfl
    · unfold atSeven at z
      split at z
      · exact finish (of_decide_eq_true z)
      · exact excludes e small (gs := []) (by simp [Avoid]) _ model z
    · exact finish a
    · exact finish b
  exact prior _ hm

end C10Profile.Sparse
