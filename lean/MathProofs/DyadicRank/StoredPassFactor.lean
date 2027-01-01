import MathProofs.DyadicRank.StoredPassResult

/-! Read the packed transcript by offset. The coefficient rows
remain field vectors and the support matrix is a mathematical input.
No array of abstract records is an argument of the decoder. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

variable {q n a : ℕ} [Fact q.Prime]

def recover (h : Store) (B : Matrix (Fin a) (Fin n) (ZMod q)) (v : Fin n → ZMod q) :
    ℕ → ℕ → (Fin a → ZMod q) → Fin a → ZMod q
  | 0, _, c => c
  | k+1, r, c =>
    let j := h (.record (r*(a+1)))
    let u : Fin a → ZMod q := fun i => h (.record (r*(a+1)+1+i.val))
    if hj : j < n then recover h B v k (r+1) (StoredPivot.correct B v c ⟨j,hj⟩ u)
    else recover h B v k (r+1) c

theorem recover_eq {h : Store} {r : ℕ} {ids : List ℕ} {tape : List Record}
    (ho : Output a h r ids tape)
    (B : Matrix (Fin a) (Fin n) (ZMod q)) (v : Fin n → ZMod q) (c : Fin a → ZMod q) :
    recover h B v ids.length r c = replay B v tape c := by
  induction ids generalizing tape r c with
  | nil =>
    cases tape with
    | nil => rfl
    | cons => exact False.elim ho
  | cons x ids ih =>
    cases tape with
    | nil => exact False.elim ho
    | cons e es =>
      rw [Output] at ho
      have hu (i : Fin a) : h (.record (r*(a+1)+1+i.val)) = cell e.norm i.val :=
        ho.1.normal i.val i.isLt
      simp only [List.length_cons,recover,ho.1.target,hu,replay,ih ho.2]

def coefficients (q n : ℕ) [Fact q.Prime] (N : Rows) (t : Shore)
    (xs ys : List ℕ) (base w : ℕ) (b : Bank) :=
  let l := layout N t ys base w
  let z := run q l b
  let B := panel (ZMod q) n N t ys
  Matrix.of fun x : Fin xs.length =>
    recover (peek l z.bank) B (row (ZMod q) n N t (xs.get x)) z.val 0 0

theorem packed_factor {N : Rows} {t : Shore} {xs : List ℕ} (hd : xs.Nodup)
    (hn : simple N xs) (ht : t.2 ≤ n) (d : ℕ) {w base : ℕ} {b : Bank}
    (hw : q ≤ 2^w) (hb : Input N t (merge N (pick q) t d xs).chosen base w b) :
    let ys := (merge N (pick q) t d xs).chosen
    let A := panel (ZMod q) n N t xs
    let B := panel (ZMod q) n N t ys
    (run q (layout N t ys base w) b).val = A.rank ∧
      coefficients q n N t xs ys base w b * B = A := by
  intro ys A B
  have hy : Basis (ZMod q) n N t xs ys := (merge_rank (q := q) hd hn ht d).1
  have hs : simple N ys := fun x hx => hn x (hy.subset hx)
  obtain ⟨hv,ho,_⟩ := run_spec hy.distinct hs hw hb
  obtain ⟨hr,hl,_,he⟩ := factor (q := q) hd hn ht d
  have hz : (batch q N t ys).tape.length = (batch q N t ys).result.kept.length :=
    (sizes q ys (columns ys.length (keys N t ys)) (identity ys.length)).1
  refine ⟨hv.trans (hz.symm.trans (hl.trans hr)),?_⟩
  unfold coefficients
  dsimp only
  rw [hv]
  simp only [recover_eq ho]
  exact he

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
