import MathProofs.C8StrongClique.C8MatchingBound
import MathProofs.C8StrongClique.Counting
import MathProofs.C8StrongClique.C8MatchingFiveAtlas
import MathProofs.C8StrongClique.C8MatchingSixCount

namespace C8Profile
open C8Skeleton C8MaxMatching

variable {V : Type} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}

structure Family (G H : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ) where
  sub : H ≤ G
  strong : StrongEdges G H
  free : Free G
  cap : ∀ v, G.degree v ≤ d
  e : Fin k → Bool → V
  inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2)
  edges : ∀ i, H.Adj (e i false) (e i true)
  maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k

/-- Number the endpoints consecutively for the skeleton certificates. -/
theorem Family.number (F : Family G H d k) {m : ℕ} (pos : 0 < m) (le : m ≤ k) :
    ∃ s : ℕ → V, InjectiveOnPrefix s (2*m) ∧
      ∀ j, j < m → H.Adj (s (2*j)) (s (2*j+1)) := by
  let pair (i : ℕ) : Fin k × Bool :=
    (⟨(i/2)%k,Nat.mod_lt _ (by omega)⟩, decide (i%2=1))
  let s (i : ℕ) := F.e (pair i).1 (pair i).2
  refine ⟨s,?_,?_⟩
  · intro i j hi hj h
    have he : pair i = pair j := F.inj h
    have p := congrArg (fun x : Fin k × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%k = (j/2)%k at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<k),Nat.mod_eq_of_lt (by omega : j/2<k)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  · intro j hj
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have p : (2*j)%2=0 := by omega
    have q : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,p,q,Nat.mod_eq_of_lt (by omega : j < k)] using F.edges ⟨j,by omega⟩

variable [DecidableEq V]

theorem Family.seven (F : Family G H d k) : k ≤ 7 := by
  by_contra! h
  let a (i : Fin 8) : Fin k := ⟨i.val,by omega⟩
  refine no_strong_matching_eight G H F.sub F.strong F.free (fun i => F.e (a i)) ?_
    (fun i => F.edges (a i))
  intro u v e
  have eq : (a u.1,u.2) = (a v.1,v.2) := F.inj e
  exact Prod.ext (Fin.ext (congrArg (fun p : Fin k × Bool => p.1.val) eq)) (congrArg Prod.snd eq)

omit [DecidableEq V] in
set_option maxHeartbeats 0 in
theorem Family.capSix (F : Family G H d k) (h : 6 ≤ k) : 6 ≤ d := by
  obtain ⟨s,inj,edges⟩ := F.number (by decide : 0 < 6) h
  obtain ⟨j,hj,c,amb,_⟩ := normalized_support6 G H s inj edges F.sub F.strong F.free
  have checks : ∀ j : Fin supportBank6.length, ∃ i : Fin 12,
      6 ≤ Ports.rowCount (k := 6) supportBank6[j.val]! i := by decide +kernel
  obtain ⟨i,hi⟩ := checks ⟨j,hj⟩
  exact hi.trans ((Pointwise.rowCount_le_degree (k := 6) G c amb i).trans (F.cap _))

variable [DecidableRel H.Adj]

theorem Family.three (F : Family G H d 3) (charts : List Graph)
    (cert : ∀ i : Fin bank3.length, Certifies charts bank3[i.val]! (missingEdges bank3[i.val]!))
    (all : ∀ j, j < charts.length → Closed 3 charts[j]! d) : H.edgeFinset.card ≤ target d := by
  obtain ⟨s,inj,edges⟩ := F.number (by decide : 0 < 3) le_rfl
  obtain ⟨j,hj,c,amb,pr⟩ :=
    normalized_support3_of_certificates G H s charts cert inj edges F.sub F.strong F.free
  exact all j hj G H c ⟨amb,pr,F.sub,F.strong,F.free,F.cap,F.maximum⟩

theorem Family.four (F : Family G H d 4) (charts : List Graph)
    (cert : ∀ i : Fin bank4.length, Certifies charts bank4[i.val]! (missingEdges bank4[i.val]!))
    (all : ∀ j, j < charts.length → Closed 4 charts[j]! d) : H.edgeFinset.card ≤ target d := by
  obtain ⟨s,inj,edges⟩ := F.number (by decide : 0 < 4) le_rfl
  obtain ⟨j,hj,c,amb,pr⟩ :=
    normalized_support4_of_certificates G H s charts cert inj edges F.sub F.strong F.free
  exact all j hj G H c ⟨amb,pr,F.sub,F.strong,F.free,F.cap,F.maximum⟩

theorem Family.five (F : Family G H d 5)
    (all : ∀ j, j < supportBank5.length → Closed 5 supportBank5[j]! d) :
    H.edgeFinset.card ≤ target d := by
  obtain ⟨s,inj,edges⟩ := F.number (by decide : 0 < 5) le_rfl
  obtain ⟨j,hj,c,amb,pr⟩ := normalized_support5 G H s inj edges F.sub F.strong F.free
  exact all j hj G H c ⟨amb,pr,F.sub,F.strong,F.free,F.cap,F.maximum⟩

theorem Family.six (F : Family G H d 6) (hd : 6 ≤ d) : H.edgeFinset.card ≤ target d := by
  obtain ⟨s,inj,edges⟩ := F.number (by decide : 0 < 6) le_rfl
  obtain ⟨j,hj,c,amb,pr⟩ := normalized_support6 G H s inj edges F.sub F.strong F.free
  exact sixClosed hd ⟨j,hj⟩ G H c ⟨amb,pr,F.sub,F.strong,F.free,F.cap,F.maximum⟩

end C8Profile
