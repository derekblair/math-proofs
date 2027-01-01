import MathProofs.DyadicRank.StoredPoolRoom
import MathProofs.DyadicRank.StoredPoolIds
import MathProofs.DyadicRank.StoredProjectGrid

/-! A level collects the additional probes for gathering rows
and returning identifiers. The level sums use the selector's own grid. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def charge (w : ℕ) (u : Level) :=
  let a := (u.sizes.map Prod.fst).sum
  Project.selectorCost w u + gatherFee w a u.seen + a*(3*w)

def layers (w : ℕ) : ℕ → (ℕ → Level) → ℕ
  | 0, _ => 0
  | d+1, f => charge w (f 0) + layers w d (fun j => f (j+1))

theorem charge_join (w : ℕ) (u v : Level) :
    charge w (join u v) = charge w u + charge w v := by
  unfold charge
  rw [Project.selector_join]
  simp only [gatherFee,join,List.map_append,List.sum_append]
  ring

theorem charge_one (w : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :
    charge w (one xs.length (inspect N t xs.length xs 0)) =
      gatherFee w xs.length (volume N xs) +
        localCost w xs.length (volume N xs) (keys N t xs).length := by
  unfold charge
  rw [Project.one_cost]
  simp only [one,keys,List.map_singleton,List.sum_singleton,
    (inspect_size N t xs.length xs 0).1,localCost]
  ring

theorem layers_join (w d : ℕ) (f g : ℕ → Level) :
    layers w d (fun i => join (f i) (g i)) = layers w d f + layers w d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [layers,layers,layers,charge_join,ih (fun i => f (i+1)) (fun i => g (i+1))]
    omega

theorem layers_empty (w d : ℕ) : layers w d (fun _ => FastLoop.empty) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [layers,ih]
    simp [charge,Project.selectorCost,gatherFee,FastLoop.empty]

structure Delivered (dst w top : ℕ) (b : Bank) (xs : List ℕ) (price : ℕ) (z : Emit.Sent) : Prop where
  count : z.count = xs.length
  packed : Packed dst w z.bank xs
  window : Window dst top b z.bank
  probes : z.probes ≤ price

def node (q : ℕ) (t : Shore) (a dir names dst tmp out w : ℕ) (b : Bank) :=
  let u := gatherRows dir w a names tmp b
  let v := relocate q t a tmp names dst out w u.1
  Emit.extra u.2 v

variable {N : Rows} {t : Shore} {xs : List ℕ} {b : Bank}
  {q dir w cut names dst tmp out top : ℕ} [Fact q.Prime]

theorem node_spec (hd : xs.Nodup) (hn : simple N xs) (hq : q ≤ 2^w)
    (hw : t.2*xs.length ≤ 2^w) (hi : Index N xs dir w cut b)
    (hp : Packed names w b xs) (he : names+w*xs.length ≤ tmp)
    (hl : cut ≤ dst) (hs : dst+w*xs.length ≤ tmp)
    (hr : Room N t xs tmp out w top) (ht : top ≤ b.size) :
    Delivered dst w top b (keep q N t xs)
      (charge w (one xs.length (inspect N t xs.length xs 0)))
      (node q t xs.length dir names dst tmp out w b) := by
  have h₁ : dst ≤ tmp := (Nat.le_add_right ..).trans hs
  have h₂ : tmp ≤ out := (Nat.le_add_right ..).trans hr.file
  have h₃ : out ≤ top := (Nat.le_add_right ..).trans hr.space
  obtain ⟨hu,pu,cu⟩ := gather_spec hi hp he (hl.trans h₁) (hr.file.trans (h₃.trans ht))
  obtain ⟨hv,pv,wv,cv⟩ := relocate_spec hd hn hq hw pu (hp.keep hu (.inl he))
    hr.file (he.trans h₂) (hs.trans h₂) hr.high (ht.trans_eq hu.size.symm)
  rw [charge_one]
  exact ⟨hv,pv,(hu.widen h₁ (hr.file.trans h₃)).trans wv,Nat.add_le_add cu cv⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
