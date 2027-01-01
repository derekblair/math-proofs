import URMFusedUnary
import URMFusedJoin
import URMAttachKeys

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Returns Linker KeyBits.Canon
variable {w h n m b : ℕ}

def ready (b : ℕ) (v : Loaded) : Attach.Cursor b × ℕ := (⟨[],v.bank⟩,v.cost)

def fromKeys (us : List (Payload b)) : Loaded := ⟨us.foldl keyStep initial,0⟩

theorem ready_eq (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (d : ℕ) (len : js.length = us.length) :
    ready b ⟨js.foldl jobStep (us.foldl keyStep initial),d⟩ =
      (Attach.pump js (Attach.start us),d) := by
  have empty := Attach.pump_empty us js initial len
  have bank := Attach.pump_bank js us initial
  rw [split_feed us js initial len]
  change ((⟨[],JobTape.feed us js initial⟩ : Attach.Cursor b),d) =
    (Attach.pump js ⟨us,initial⟩,d)
  rw [← empty,← bank]

theorem leaf_ready (h : ℕ) (us : List (Payload b)) (xs : List (Seed w n m))
    (len : xs.length = us.length) :
    ready b ((seedSink (w := w) (h := h) id).send (fromKeys us) xs) =
      Attach.seeds (h := h) id xs (Attach.start us) := by
  simp only [seed_eq,fromKeys,zero_add,Attach.seeds_eq,List.map_id]
  apply ready_eq
  rw [List.length_map,len]

theorem one_ready (xs : Entries w h n m) (us : List (Payload b))
    (gs : List (List (Seed w n m))) (len : xs.length = gs.length)
    (nJobs : (unary xs gs).length = us.length) :
    ready b ((unarySink xs).send (fromKeys us) gs) =
      Attach.single xs gs (Attach.start us) := by
  rw [unary_eq xs gs _ len,Attach.single_eq]
  simp only [fromKeys,zero_add]
  exact ready_eq us _ _ nJobs

theorem two_ready (xs ys : Entries w h n m) (us : List (Payload b))
    (gs : List (List (List (Seed w n m)))) (len : xs.length = gs.length)
    (each : ∀ g ∈ gs, ys.length = g.length) (nJobs : (binary xs ys gs).length = us.length) :
    ready b ((joinSink (xs.map Prod.snd) ys).send (fromKeys us) gs) =
      Attach.paired (xs.map Prod.snd) ys gs (Attach.start us) := by
  have outer : (xs.map Prod.snd).length = gs.length := by rw [List.length_map,len]
  rw [join_eq _ _ _ _ outer each,Attach.paired_eq]
  simp only [fromKeys,zero_add,binary_unpack]
  exact ready_eq us _ _ nJobs

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.ready_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.leaf_ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.one_ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.two_ready
