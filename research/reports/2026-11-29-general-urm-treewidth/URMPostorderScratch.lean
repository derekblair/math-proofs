import URMPostorderPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Post
open URMChoice
variable {b d w n : ℕ}

/-- Both scratch files use the same widths at every instruction.
The singleton code and the table code need not be compatible. -/
structure Codec (b d w n : ℕ) where
  pack : File b → List Bool
  unpack : List Bool → File b
  fixed : ∀ xs, (pack xs).length = n * rowBits b d w
  recover : ∀ xs, Fits d w n xs → unpack (pack xs) = xs

theorem codec_exists (b d w n : ℕ) : Nonempty (Codec b d w n) := by
  obtain ⟨pack,len,inj⟩ := packing b d w n
  let files := {xs : File b | Fits d w n xs}
  have unique : Set.InjOn pack files := fun _ hx _ hy => inj _ _ hx hy
  exact ⟨pack,Function.invFunOn pack files,len,fun _ h => unique.leftInvOn_invFunOn h⟩

abbrev Frame (b d w : ℕ) := states b * rowBits b d w
abbrev Raw (b d w : ℕ) := attempts b * rowBits b d w

variable (r : Codec b d w 1) (f : Codec b d w (states b))

/-- Top first. The last emission is read first, with the bits of
each singleton in decoder order. -/
def feed (xs : File b) := xs.reverse.flatMap fun p => r.pack [p]

theorem feed_cons (p : Entry b) (xs : File b) :
    feed r (p :: xs) = feed r xs ++ r.pack [p] := by
  simp [feed]

theorem feed_length (xs : File b) : (feed r xs).length = xs.length * rowBits b d w := by
  induction xs with
  | nil => simp [feed]
  | cons p xs ih => rw [feed_cons,List.length_append,ih,r.fixed,one_mul,List.length_cons,Nat.succ_mul]

/-- Process a prefix of the raw file, saving a suffix. Start with
an empty table file and leave the encoded accumulator there. -/
inductive Scan : List Bool → List Bool → List Bool → ℕ → Prop where
  | start {tail : List Bool}
      (room : tail.length ≤ Raw b d w)
      (init : Postorder.Path (Frame b d w) [] (2 * Frame b d w) (f.pack [])) :
      Scan tail tail (f.pack []) (2 * Frame b d w)
  | step {input row tail acc q p}
      (prev : Scan input (row ++ tail) acc q)
      (pop : Postorder.Path (Raw b d w) (row ++ tail) (2 * rowBits b d w) tail)
      (get : Postorder.Path (Frame b d w) acc (2 * Frame b d w) [])
      (decode : r.unpack row = [p])
      (putBack : Postorder.Path (Frame b d w) [] (2 * Frame b d w)
        (f.pack (put p.1 p.2 (f.unpack acc)))) :
      Scan input tail (f.pack (put p.1 p.2 (f.unpack acc)))
        (q + 2 * rowBits b d w + 4 * Frame b d w)

theorem local_tail {p : Entry b} {xs : File b} (ok : Local d w (p :: xs)) :
    Local d w xs := by
  refine ⟨⟨(Nat.le_succ _).trans ok.1.1,fun _ h => ok.1.2 _ (List.mem_cons_of_mem _ h)⟩,
    fun i => ?_⟩
  exact ok.2 (i+1)

theorem scan (xs : File b) (ok : Local d w xs) (tail : List Bool)
    (room : (feed r xs ++ tail).length ≤ Raw b d w) :
    Scan r f (feed r xs ++ tail) tail (f.pack (collect xs))
      (2 * Frame b d w + xs.length * (2 * rowBits b d w + 4 * Frame b d w)) := by
  have write (ys : File b) :
      Postorder.Path (Frame b d w) [] (2 * Frame b d w) (f.pack ys) := by
    simpa only [List.append_nil,f.fixed] using
      Postorder.write (cap := Frame b d w) (f.pack ys) [] (by simp [f.fixed,Frame])
  induction xs generalizing tail with
  | nil =>
    simp only [List.length_nil,zero_mul,add_zero]
    exact .start room (write [])
  | cons p xs ih =>
    rw [feed_cons,List.append_assoc] at room ⊢
    have prev := ih (local_tail ok) (r.pack [p] ++ tail) room
    have pop := Postorder.read (cap := Raw b d w) (r.pack [p]) tail
      (by rw [List.length_append] at room; omega)
    rw [r.fixed,one_mul] at pop
    have get : Postorder.Path (Frame b d w) (f.pack (collect xs)) (2 * Frame b d w) [] := by
      simpa only [List.append_nil,f.fixed] using
        Postorder.read (cap := Frame b d w) (f.pack (collect xs)) [] (by simp [f.fixed,Frame])
    have one : Fits d w 1 [p] := ⟨le_rfl,by
      intro a ha
      rw [List.mem_singleton] at ha
      exact ok.1.2 _ (ha ▸ List.mem_cons_self)⟩
    have step := Scan.step prev pop get (r.recover [p] one) (write _)
    have valid : Fits d w (states b) (collect xs) := ok.2 1
    rw [f.recover _ valid] at step
    rw [List.length_cons,Nat.succ_mul xs.length,← Nat.add_assoc,← Nat.add_assoc]
    exact step

/-- These paths return both scratch files to empty. The last
frame is drained and decoded before the completed stack is written. -/
inductive Scratch (xs : File b) : ℕ → Prop where
  | run {acc q}
      (load : Postorder.Path (Raw b d w) [] (2 * (feed r xs).length) (feed r xs))
      (loop : Scan r f (feed r xs) [] acc q)
      (drain : Postorder.Path (Frame b d w) acc (2 * Frame b d w) [])
      (result : f.unpack acc = collect xs) :
      Scratch xs (2 * (feed r xs).length + q + 2 * Frame b d w)

def scratchCost (b d w n : ℕ) := 4 * (n * rowBits b d w + (n+1) * Frame b d w)

theorem scratch (xs : File b) (ok : Local d w xs) :
    Scratch r f xs (scratchCost b d w xs.length) := by
  have room : (feed r xs ++ []).length ≤ Raw b d w := by
    rw [List.append_nil,feed_length]
    exact Nat.mul_le_mul_right _ ok.1.1
  have load := Postorder.write _ _ room
  have loop := scan r f xs ok [] room
  rw [List.append_nil] at load loop
  have drain : Postorder.Path (Frame b d w) (f.pack (collect xs)) (2 * Frame b d w) [] := by
    simpa only [List.append_nil,f.fixed] using
      Postorder.read (cap := Frame b d w) (f.pack (collect xs)) [] (by simp [f.fixed,Frame])
  have result := Scratch.run load loop drain (f.recover _ (ok.2 0))
  rw [feed_length] at result
  convert result using 1
  unfold scratchCost
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Post

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.codec_exists
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.feed_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.feed_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.local_tail
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.scan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.scratch
