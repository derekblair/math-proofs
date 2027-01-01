import MathProofs.DyadicRank.UniformTable
import MathProofs.DyadicRank.GridMoments
import MathProofs.DyadicRank.SlotSelection
import MathProofs.DyadicRank.ArchivedPaths

/-! Store and reopen the signed boards in selection order. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier
variable {n : ℕ} {h : Heap n} {p d : ℕ} {N : Input n} {xs ys vs : List (Fin n)}
variable {o : Order (Fin n)} {v : Image n}

structure Panel (xs : List (Fin n)) where
  z : Selected xs.toFinset
  divisor : Word (spanBits n (keys z.ids).card + 1)
  coeffs : Words (spanBits n (keys z.ids).card + 1)

/-- Reconstruct supports by reading the trie of each slot row. This
dense scan is separate from the arithmetic of the uniform table. -/
def supports (h : Heap n) (p : ℕ) (xs : List (Fin n)) (i : xs.toFinset) :=
  Finset.univ.filter fun y => indicator h p xs i y = 1

theorem supports_eq (t : Index h p (panel N xs ys).1) :
    supports h p xs = support N xs.toFinset ys.toFinset := by
  funext i
  ext y
  simp [supports,indicator_eq t,Sparse.binary]

def saveRun (α : ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Panel xs × ℕ :=
  let z := panelSelection h p xs
  let s := keys z.ids
  let m := decode (rowOrder xs) (winnerOrder z) (rectangleWords h p xs z)
  let g := restrictRows s m
  let b := spanBits n s.card
  let u := Bits.uniformTable α (supports h p xs) s
  (⟨z,bias b g.det,pack (rowOrder xs) (winnerOrder z) (fun i j => bias b (u.1 i j))⟩,u.2)

theorem saveRun_spec (α : ℕ) (t : Index h p (panel N xs ys).1) :
    let z := panelSelection h p xs
    let s := keys z.ids
    let u := slotBoard h p xs z
    let b := Bits.wordWidth (s.card+1) (limit (Fin n))
    let k := Nat.clog 2 (limit (Fin n)+1)
    let qs := moduli 1 (radius (Fin n) s.card)
    (saveRun α h p xs).1 = (⟨z,u.divisor,u.coeffs⟩ : Panel xs) ∧
    (saveRun α h p xs).2 ≤ Bits.uniformBudget xs.toFinset.card s.card b k qs.length α := by
  simp only [saveRun,supports_eq t]
  generalize panelSelection h p xs = z
  let R := support N xs.toFinset ys.toFinset
  have hm := rectangleWords_eq t z
  obtain ⟨he,hc⟩ := Bits.uniformTable_spec α R (keys z.ids)
  refine ⟨?_,by simpa only [Fintype.card_coe] using hc⟩
  unfold R at he
  simp only [slotBoard,he,hm]
  rfl

def save (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Panel xs :=
  (saveRun (Nat.clog 2 (n+1)) h p xs).1

theorem save_eq (t : Index h p (panel N xs ys).1) :
    let z := panelSelection h p xs
    let u := slotBoard h p xs z
    save h p xs = (⟨z,u.divisor,u.coeffs⟩ : Panel xs) :=
  (saveRun_spec _ t).1

def reopen (K : Type) [Field K] (h : Heap n) (p : ℕ) (xs : List (Fin n)) (u : Panel xs) :=
  render K xs.toFinset (keys u.z.ids) (readBoard xs u.z u.coeffs)
    (readInt u.divisor) (indicator h p xs)

theorem reopen_eq (K : Type) [Field K] (t : Index h p (panel N xs ys).1) :
    reopen K h p xs (save h p xs) = asStrip K N xs.toFinset ys.toFinset := by
  obtain ⟨hs,hd,hm⟩ := slotBoard_spec t
  rw [save_eq t]
  dsimp only [reopen]
  erw [hm,hd,hs,indicator_eq t]
  rfl

theorem det_eq (t : Index h p (panel N xs ys).1) :
    readInt (save h p xs).divisor = denominator N xs.toFinset ys.toFinset := by
  obtain ⟨hs,hd,_⟩ := slotBoard_spec t
  rw [save_eq t]
  dsimp only
  erw [hd,hs]
  rfl

def Tree : ℕ → List (Fin n) → Type
  | 0, _ => Unit
  | d+1, vs => Tree d (left vs) × Tree d (right vs) × Panel (left vs) × Panel (right vs)

def record (h : Heap n) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Tree d vs
  | 0, _, _ => ()
  | d+1, vs, p =>
    let a := h.read (p-1)
    let b := h.read p
    (record h d (left vs) a.1,record h d (right vs) a.2,
      save h b.1 (left vs),save h b.2 (right vs))

def factors (K : Type) [Field K] (v : Image n) :
    (d : ℕ) → (vs : List (Fin n)) → ℕ → Tree d vs → Store (Fin n) K d
  | 0, _, _, _ => lookup K v
  | d+1, vs, p, f =>
    let a := v.mem.read (p-1)
    let b := v.mem.read p
    ⟨factors K v d (left vs) a.1 f.1,factors K v d (right vs) a.2 f.2.1,
      reopen K v.mem b.1 (left vs) f.2.2.1,reopen K v.mem b.2 (right vs) f.2.2.2⟩

def divisors : (d : ℕ) → (vs : List (Fin n)) → Tree d vs → ℕ
  | 0, _, _ => 1
  | d+1, vs, f =>
    (divisors d (left vs) f.1 * divisors d (right vs) f.2.1) *
    ((readInt f.2.2.1.divisor).natAbs * (readInt f.2.2.2.divisor).natAbs)

theorem divisors_eq (t : Represents h d p (route N d vs).1) :
    divisors d vs (record h d vs p) = common N d vs := by
  induction d generalizing vs p with
  | zero => rfl
  | succ d ih =>
    simp only [Represents,route] at t
    simp only [record,divisors,common,ih t.2.1,ih t.2.2.1,det_eq t.2.2.2.1,det_eq t.2.2.2.2]

theorem factors_eq (K : Type) [Field K] (e : Ready o N v)
    (t : Represents v.mem d p (route N d vs).1) :
    factors K v d vs p (record v.mem d vs p) = buildOver K N d vs := by
  induction d generalizing vs p with
  | zero =>
    rw [factors,buildOver]
    funext x y
    simp only [lookup,edge,e.mem]
  | succ d ih =>
    simp only [Represents,route] at t
    simp only [record,factors,buildOver,ih t.2.1,ih t.2.2.1,
      reopen_eq K t.2.2.2.1,reopen_eq K t.2.2.2.2]
    rfl

def oracle (o : Order (Fin n)) (v : Image n) (f : Tree (depth o) o.vertices)
    (diag : Bool) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) : Radix.Oracle :=
  fun q hp =>
    let : Fact q.Prime := ⟨hp⟩
    let a := stored o (factors (ZMod q) v (depth o) o.vertices v.root f)
    let l := ks.map (liftPath (ZMod q))
    let x := fun i => (u i : ZMod q)
    let y := fun i => (z i : ZMod q)
    let r := if (16 : ZMod q) = 0 then
        Hier.count 0 diag l x y (depth o) o.vertices a
      else GridMoments.visit (Nat.clog 2 q) diag l x y (depth o) o.vertices a
    (r.val,0)

theorem oracle_eq (e : Ready o N v)
    (diag : Bool) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :
    oracle o v (record v.mem (depth o) o.vertices v.root) diag ks u z =
    pathOracle (freeze o v) diag 0 ks u z := by
  funext q hp
  let : Fact q.Prime := ⟨hp⟩
  have he : fieldStore (freeze o v) (ZMod q) = buildOver (ZMod q) N (depth o) o.vertices :=
    openTree_eq _ e e.tree
  simp only [oracle,pathOracle,he,factors_eq _ e e.tree]
  split
  · rfl
  next hn => rw [GridMoments.visit_eq (Nat.le_pow_clog (by decide) _) hn]

def paths (σ : PrimeTable.Screening) (o : Order (Fin n)) (v : Image n)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :=
  let f := record v.mem (depth o) o.vertices v.root
  let D := divisors (depth o) o.vertices f
  let p := (ks.map List.length).sum
  Radix.generate σ (max 1 D) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p)
    (oracle o v f diag ks u z)

theorem paths_eq (σ : PrimeTable.Screening) (e : Ready o N v)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :
    paths σ o v diag M ks u z = Cache.paths σ (freeze o v) diag 0 M ks u z := by
  simp only [paths,Cache.paths,oracle_eq e,divisor,freeze,divisors_eq e.tree,product_eq e.tree]

theorem parallel (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (M : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ)
    (hu : ∀ i, |u i| ≤ (M:ℤ)) (hz : ∀ i, |z i| ≤ (M:ℤ))
    (hk : ∀ ws ∈ ks, ∀ f ∈ ws, ∀ i, |f i| ≤ (M:ℤ)) :
    (paths σ o (restore n (Arena.compile o N)) true M ks u z).1 = Hier.total N ks u z := by
  rw [paths_eq σ (compiled o N).1]
  exact Cache.parallel σ o N 0 M ks u z hu hz hk

end DyadicRank.Cache.Slots
