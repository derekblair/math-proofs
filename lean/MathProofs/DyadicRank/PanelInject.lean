import MathProofs.DyadicRank.PanelSolve

/-! Signed injection, with one panel store for all leaves at a prime. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sieve
variable {n p : ℕ} {N : Input n} {o : Order (Fin n)} {v : Image n}

open WordSieve Finset in
private theorem onHeld {q : ℕ} [Fact q.Prime] (b : ℕ) (hq : q ≤ 2^b)
    (t : Hier.Store (Fin n) (ZMod q) (depth o))
    (ht : Hier.Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) :
    onLeaf b q M (onStore o q 0 t) u z w =
      ((target N u z w : ZMod q).val,WordSieve.columns b n M p) := by
  have hf (zs : List (Weight (Fin n))) :
      onStore o q 0 t (reprRow q u) (reprRow q z) (zs.map (reprRow q)) =
        (Hier.masked false N (Sieve.paths zs) u z : ZMod q).val := by
    have he := Hier.count_cast (ZMod q) false o N t ht 0 (Sieve.paths zs) u z
    have hx (x : Weight (Fin n)) : WordSieve.unpack q (reprRow q x) = fun i => (x i : ZMod q) := by
      funext i
      simp [WordSieve.unpack,reprRow]
    rw [← he]
    simp only [onStore,List.map_map,Function.comp_def,Sieve.paths,Hier.liftPath,
      List.map_cons,List.map_nil,hx]
  have hr := WordSieve.run_spec b hq p w (fun zs => Hier.masked false N (Sieve.paths zs) u z)
    (onStore o q 0 t (reprRow q u) (reprRow q z)) hf
  simp only [onLeaf,input_spec b hq M _ hu,input_spec b hq M _ hz,
    fun i => input_spec b hq M _ (hw i),hr,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,WordSieve.columns,target]
  congr 1
  ring

def panelInject (σ : PrimeTable.Screening) (α : ℕ) (o : Order (Fin n)) (v : Image n)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :=
  let f := boards α o v
  screened σ o M p f (injectOracle o v f M u z w)

theorem panelInject_spec (σ : PrimeTable.Screening) (α : ℕ) (e : Ready o N v)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) :
    panelInject σ α o v M u z w = (labeled o N 0 M u z w,
      Radix.requests (WordSieve.bound n M p)*WordSieve.columns (WordSieve.bits n M p) n M p +
      setupColumns σ n (divisors (depth o) o.vertices (boards α o v)) M p) := by
  have hb := WordSieve.radius o N hn M u z w hm hu hz hw
  rw [Fintype.card_fin] at hb
  rw [← WordSieve.target_eq o N 0 M u z w hm hu hz hw]
  apply screened_spec σ α e M p _ _ _ hb
  intro q hp hg hq
  let : Fact q.Prime := ⟨hp⟩
  have he := onHeld _ ((Nat.le_pow_clog (by decide : 1 < 2) q).trans
    (Nat.pow_le_pow_right (by decide) hq)) _ (capture_holds α e e.tree hg) M u z w hu hz hw
  simp only [injectOracle,max_eq_left hq]
  split
  · exact he
  next hn' =>
    simp only [GridMoments.visit_eq (Nat.le_pow_clog (by decide) _) hn']
    exact he

def panelCopies (σ : PrimeTable.Screening) (α : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let z := panelInject σ α o (restore n (Arena.compile o N)) 1 (fun _ => 1) (fun _ => 1)
    (fun _ : Fin p => fun _ => 1)
  Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (inputBits n p) z.1.natAbs

theorem panelCopies_spec (σ : PrimeTable.Screening) (α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hp : 3 ≤ p) :
    panelCopies σ α o N p = ((edgeSets (fun x => (N x).toFinset) p).card,0,
      inputBits n p * (Nat.clog 2 (2*p.factorial)+1)) := by
  have h : small 1 (fun _ : Fin n => 1) := by simp [small]
  rw [panelCopies,panelInject_spec σ α (compiled o N).1 hn 1 _ _
    (fun _ : Fin p => fun _ => 1) le_rfl h h (fun _ => h)]
  simpa only [Sieve.finish,Sieve.numerator,Fintype.card_fin] using finish_spec o N hn hs 0 p hp

end DyadicRank.Cache.Slots
