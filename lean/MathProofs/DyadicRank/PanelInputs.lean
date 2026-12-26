import MathProofs.DyadicRank.PanelLeaves

/-! Signed input rows for parallel paths, including direct edges and
an empty family of paths. No positivity assumption on the weight bound. -/
noncomputable section
namespace DyadicRank.WordSieve
open Hier Sieve
variable {n q r : ℕ} [Fact q.Prime] {o : Order (Fin n)} {N : Route.Input n}

def mapCharged {I J : Type} (f : I → J × ℕ) : List I → List J × ℕ
  | [] => ([],0)
  | i :: is =>
    let x := f i
    let y := mapCharged f is
    (x.1 :: y.1,x.2+y.2)

theorem mapCharged_spec {I J : Type} (f : I → J × ℕ) (v : I → J) (c : I → ℕ)
    (xs : List I) (hf : ∀ i ∈ xs, f i = (v i,c i)) :
    mapCharged f xs = (xs.map v,(xs.map c).sum) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [mapCharged,hf i List.mem_cons_self,
      ih (fun j h => hf j (List.mem_cons_of_mem _ h)),List.map_cons,List.sum_cons]

def signedRow (b q M : ℕ) (u : Weight (Fin n)) :=
  let x := input b q (Nat.clog 2 (M+1)) u
  (unpack q x.1,x.2)

def rowColumns (n b M : ℕ) := inputPrice b (Nat.clog 2 (M+1)) n

theorem signedRow_spec (b M : ℕ) (hb : q ≤ 2^b) (u : Weight (Fin n)) (hu : small M u) :
    signedRow b q M u = ((fun x => (u x : ZMod q)),rowColumns n b M) := by
  simp only [signedRow,input_spec b hb M u hu,unpack_repr,Fintype.card_fin,rowColumns]

theorem signedPaths_spec (b M : ℕ) (hb : q ≤ 2^b) (ks : List (Weights (Fin n)))
    (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f) :
    mapCharged (mapCharged (signedRow b q M)) ks =
      (ks.map (liftPath (ZMod q)),internal ks * rowColumns n b M) := by
  have hw (ws) (h : ws ∈ ks) :
      mapCharged (signedRow b q M) ws = (liftPath (ZMod q) ws,ws.length*rowColumns n b M) := by
    simpa only [liftPath,List.map_const',List.sum_replicate,smul_eq_mul] using
      mapCharged_spec (signedRow b q M) (fun f x => (f x : ZMod q)) (fun _ => rowColumns n b M)
        ws (fun f hf => signedRow_spec b M hb f (hk ws h f hf))
  have hs : (ks.map (fun ws => ws.length*rowColumns n b M)).sum =
      internal ks * rowColumns n b M := by
    clear hw hk
    induction ks with
    | nil => simp [internal]
    | cons ws ks ih =>
      simp only [internal,List.map_cons,List.sum_cons,add_mul] at ih ⊢
      rw [ih]
  rw [mapCharged_spec (mapCharged (signedRow b q M)) (liftPath (ZMod q))
    (fun ws => ws.length*rowColumns n b M) ks hw,hs]

def pathStore (b M : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (diag : Bool) (ks : List (Weights (Fin n))) (u v : Weight (Fin n)) :=
  let x := signedRow b q M u
  let y := signedRow b q M v
  let l := mapCharged (mapCharged (signedRow b q M)) ks
  let a := contractWords b o t diag l.1 x.1 y.1
  (a.1,x.2+y.2+l.2+a.2)

def pathColumns (n d b M r m j : ℕ) :=
  (2+m)*rowColumns n b M + leafColumns n d b r m m j

theorem pathStore_spec (b M : ℕ) (hb : q ≤ 2^b) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (diag : Bool) (ks : List (Weights (Fin n))) (u v : Weight (Fin n))
    (hu : small M u) (hv : small M v) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f) :
    let y := pathStore b M o t diag ks u v
    y.1 = (masked diag N ks u v : ZMod q).val ∧
    y.2 ≤ pathColumns n (depth o) b M r (internal ks) ks.length := by
  obtain ⟨ha,hc⟩ := contractWords_spec (o := o) b t ht hr he diag ks u v (internal ks) (len_le ks)
  simp only [pathStore,signedRow_spec b M hb u hu,signedRow_spec b M hb v hv,
    signedPaths_spec b M hb ks hk,pathColumns]
  refine ⟨ha,Nat.add_le_add (le_of_eq ?_) hc⟩
  ring

end DyadicRank.WordSieve
