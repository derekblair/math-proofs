import MathProofs.DyadicRank.BitmapUniversal

/-! Thread the returned heap through a batch. The observation
list is a specification of a stream. Its storage and the outer
batch controller are outside the sum of query charges. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
variable {n p M : ℕ} {a : Heap n} {P : Plan}

abbrev TaskData (n p : ℕ) := Input n × Rows n p

def Suitable (P : Plan) (M : ℕ) (x : TaskData n p) :=
  Within P x.1 p ∧ (∀ v, v ∉ x.1 v) ∧ ∀ j, small M (x.2 j)

def answers (xs : List (TaskData n p)) :=
  xs.map fun x => fun j : Role p × Fin n => entry x.1 x.2 j.1 j.2

def savings (xs : List (TaskData n p)) := (xs.map fun x => reservationSaving x.1 p).sum

def charges (σ : PrimeTable.Screening) (M : ℕ) (xs : List (TaskData n p)) :=
  (xs.map fun x => reservationLimit σ x.1 M p).sum

def batch (σ : PrimeTable.Screening) (M : ℕ) (old : InitialBank (WordSieve.bound n M p)) :
    List (TaskData n p) → Heap n → Option (List (Role p × Fin n → ℤ) × Heap n × ℕ)
  | [], a => some ([],a,0)
  | x::xs, a =>
    let r := runQuery a σ x.1 M x.2 old
    match r.1 with
    | none => none
    | some y => (batch σ M old xs r.2).map fun z => (y.1::z.1,z.2.1,y.2+z.2.2)

theorem batch_spec (ha : Ready P a) (hf : ¬ Full a)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hm : 1 ≤ M)
    (old : InitialBank (WordSieve.bound n M p)) (xs : List (TaskData n p))
    (hx : ∀ x ∈ xs, Suitable P M x) :
    ∃ b c, batch σ M old xs a = some (answers xs,b,c) ∧ Ready P b ∧ ¬ Full b ∧
      c + savings xs ≤ charges σ M xs + xs.length * P.fee n := by
  induction xs generalizing a with
  | nil => exact ⟨a,0,rfl,ha,hf,by simp [savings,charges]⟩
  | cons x xs ih =>
    obtain ⟨hq,hn,hw⟩ := hx x (by simp)
    obtain ⟨y,b,hy,hb,hr,hv,hc⟩ := runQuery_spec ha hq hf σ o hn M x.2 hm hw old
    obtain ⟨d,c,he,hd,hu,ht⟩ := ih hb (hr.not_full hf)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    refine ⟨d,y.2+c,?_,hd,hu,?_⟩
    · rw [batch,hy]
      simp only [he,Option.map_some,hv,answers,List.map_cons]
    · simp only [savings,charges,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      unfold savings charges at ht
      omega

def startBatch (P : Plan) (σ : PrimeTable.Screening) (M : ℕ)
    (old : InitialBank (WordSieve.bound n M p)) (xs : List (TaskData n p)) :=
  (provision n P).bind fun a =>
    (batch σ M old xs a.1).map fun z => (z.1,z.2.1,z.2.2+a.2)

theorem startBatch_spec (h : Ports n P) (hs : 0 < P.slots)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hm : 1 ≤ M)
    (old : InitialBank (WordSieve.bound n M p)) (xs : List (TaskData n p))
    (hx : ∀ x ∈ xs, Suitable P M x) :
    ∃ b c, startBatch P σ M old xs = some (answers xs,b,c) ∧ Ready P b ∧ ¬ Full b ∧
      c + savings xs ≤ charges σ M xs + xs.length * P.fee n + setupFee n P := by
  obtain ⟨a,ha,hr,hf⟩ := start_ready h hs
  obtain ⟨b,c,he,hb,hu,hc⟩ := batch_spec hr hf σ o hm old xs hx
  exact ⟨b,c+setupFee n P,by simp [startBatch,ha,he],hb,hu,by omega⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
