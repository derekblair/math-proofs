import URMPostorderPacketTime
import URMPostorderTrialPass

namespace URMBitRun
variable {α β : Type} {f : α → Option α} {size : α → Nat} {cap n : Nat} {s t : α}

theorem Run.span (h : Run f s n t)
    (cost : ∀ x y, f x = some y → size y ≤ size x + 1)
    (le : size s + n ≤ cap) : Span f size cap s n t := by
  induction h with
  | nil => exact .stop le
  | next e _ ih =>
    have := cost _ _ e
    exact .next (by omega) e (ih (by omega))

theorem Span.lift {g : β → Option β} {space : β → Nat} {limit : Nat}
    (r : Span f size cap s n t) (embed : α → β)
    (fits : ∀ x, size x ≤ cap → space (embed x) ≤ limit)
    (move : ∀ x y, f x = some y → g (embed x) = some (embed y)) :
    Span g space limit (embed s) n (embed t) := by
  induction r with
  | stop h => exact .stop (fits _ h)
  | next h e _ ih => exact .next (fits _ h) (move _ _ e) ih

namespace Process
open Trial

/-- The setup state holds the packet reader's stacks as well as the
trial counter and client. The setup is responsible for generating both
clocks, routing the records and releasing the old packet stacks. -/
abbrev Setup (α : Type) := Packet.State × State × α

inductive Phase (α : Type) where
  | input (s : Packet.State)
  | setup (s : Setup α)
  | solve (s : State × α)

variable (seed : α) (prep : Setup α → Option (Setup α)) (call : Handler α)

def enter (s : Packet.State) : Setup α := (s,start 0 0,seed)

def step : Phase α → Option (Phase α)
  | .input s => if s.pc = .done then some (.setup (enter seed s))
      else (Packet.step s).map .input
  | .setup x => match prep x with
    | some y => some (.setup y)
    | none => some (.solve x.2)
  | .solve x => (drive call x).map .solve

def used (bits : α → Nat) (x : Setup α) := Packet.cells x.1 + live bits x.2

/-- The phase tag takes two bits. Count the suffix or its retained
copy in the client's representation after setup if required. -/
def space (bits : α → Nat) : Phase α → Nat
  | .input s => Packet.cells s + 2
  | .setup x => used bits x + 2
  | .solve x => live bits x + 2

variable {seed prep call} {bits : α → Nat} {P T d j h : Nat} {x : α}
    {act : Word → α → α} {good : α → Prop}

/-- A packet-to-table bound conditional on *two* local implementations.
Setup must start at the physical post-framing state. At handoff the
word and node clocks must already exist, and no saved data may be
hidden in the old reader. Service charges every visit, including
rejected words, the node closes and the final result. -/
theorem execute (p w m : Nat) (xs tail : Packet.Bits)
    (len : xs.length = m * Packet.stride p w) {L U : Nat}
    (setup : Span prep (used bits) L (enter seed (Packet.finish p w m xs tail)) U
      (Packet.start [],start d (j+(j+h)),x))
    (done : prep (Packet.start [],start d (j+(j+h)),x) = none)
    (service : Service call bits (j+(j+h)) P T good act) (hx : good x) :
    let N := (Packet.file p w m xs).length
    let a := j+(j+h)
    let input := Phase.input (α := α) (Packet.start (Packet.file p w m xs ++ tail))
    let run := step seed prep call
    ∃ n, n ≤ 4*N + U + 2 + d*cycle a + (d*2^a)*T ∧
      Run run input n (.solve (start 0 a,(rounds a d).foldr act x)) ∧
      ∀ k z, Run run input k z → k ≤ n ∧
        space bits z ≤ max (5*N + tail.length + 7) (max L (d+a+2+P)) + 2 := by
  intro N a input run
  let K := 5*N + tail.length + 7
  let limit := max K (max L (d+a+2+P)) + 2
  have time := (Packet.budget p w m xs tail len).1
  have first := (Packet.read p w m xs tail len).span (cap := K) Packet.step_growth
    (by simp only [Packet.cells,Packet.start,List.length_append,List.length_nil,K,N]; omega)
  have read := first.lift (g := run) (limit := limit) (space := space bits) Phase.input
    (by intro s le; simp only [space,limit]; omega) (by
      intro s t e
      have ne : s.pc ≠ .done := by
        intro eq
        simp [Packet.step,eq] at e
      simp [run,step,ne,e])
  have prepRun := setup.lift (g := run) (limit := limit) (space := space bits) Phase.setup
    (by intro s le; simp only [space,limit]; omega) (by intro s t e; simp [run,step,e])
  have ok : Ready d a (start d a) := by simp [Ready,start,ones]
  obtain ⟨v,le,body⟩ := service.feed (schedule d a) ok x hx
  rw [visits] at le
  have solve := body.lift (g := run) (limit := limit) (space := space bits) Phase.solve
    (by intro s le; simp only [space,limit]; omega) (by intro s t e; simp [run,step,e])
  have fit {b c : Phase α} {i : Nat} (u : Span run (space bits) limit b i c) :
      space bits c ≤ limit := u.bound u.run (Nat.le_refl _)
  have all := read.append (.next (fit read) rfl (prepRun.append
    (.next (fit prepRun) (by simp [run,step,done,a]) solve)))
  refine ⟨_,by change Packet.time p w m + (U + (v+1)+1) ≤ _; unfold N at *; omega,
    all.run,fun k z r => ?_⟩
  have low := (all.run.split rfl r).1
  exact ⟨low,all.bound r low⟩

/-- The two operand passes recover the raw recurrence, with the saved
environment advanced exactly once per node. Decode need only commute
with scheduled updates. A bounded error sink on a word arriving out
of order needs no semantic interpretation. -/
theorem tables {E A B R C : Type} (jobs : Jobs E A B R C) (e : E)
    (fits : jobs.Fits j h d e) (decode : α → E × C)
    (initial : decode x = (e,jobs.empty))
    (service : Service call bits (j+(j+h)) P T good act) (hx : good x)
    (event : ∀ pre w post, rounds (j+(j+h)) d = pre ++ w::post →
      w.length = j+(j+h) → ∀ z, good z → z = post.foldr act x →
      decode (act w z) = jobs.event j h (value w) (decode z)) :
    let a := j+(j+h)
    decode ((rounds a d).foldr act x) = (jobs.eval h d e,jobs.empty) := by
  intro a
  have lengths : ∀ w ∈ rounds a d, w.length = a := by
    clear fits event
    induction d with
    | zero => simp [rounds]
    | succ d ih =>
      intro w hw
      rw [rounds,List.mem_append] at hw
      exact hw.elim (ih w) (fun h => by simpa using width h)
  have transfer (ws : List Word) (lengths : ∀ w ∈ ws, w.length = a)
      (pre : List Word) (eq : rounds a d = pre ++ ws) :
      good (ws.foldr act x) ∧ decode (ws.foldr act x) =
        ws.foldr (fun w => jobs.event j h (value w)) (decode x) := by
    induction ws generalizing pre with
    | nil => exact ⟨hx,rfl⟩
    | cons w ws ih =>
      obtain ⟨ok,same⟩ := ih (fun v hv => lengths v (List.mem_cons_of_mem _ hv))
        (pre ++ [w]) (by simpa only [List.append_assoc,List.singleton_append] using eq)
      have len := lengths w List.mem_cons_self
      refine ⟨(service.call w len _ ok).1,?_⟩
      rw [List.foldr_cons,event pre w ws eq len _ ok rfl,same,List.foldr_cons]
  rw [(transfer _ lengths [] rfl).2,initial]
  exact jobs.passes j h d e fits

end Process
end URMBitRun

#print axioms URMBitRun.Run.span
#print axioms URMBitRun.Span.lift
#print axioms URMBitRun.Process.step
#print axioms URMBitRun.Process.execute
#print axioms URMBitRun.Process.tables
