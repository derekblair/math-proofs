import URMPostorderProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w cap : ℕ}

def arity (z : Image b d w) : ℕ := if z.1.1 then 2 else if z.1.2 then 1 else 0

theorem arity_image (e : Book b) (d w : ℕ) (op : Inst b) :
    arity (image (bank e d w op)) = Postorder.arity op := by
  cases op <;> rfl

def nodeFee (b d w : ℕ) := issueFee b d w + attempts b * (states b * cellFee b d w)
def rootFee (b d w : ℕ) := states b * probeFee b d w

structure Result (b d w : ℕ) where
  answer : Option (Payload b d w)
  gates : ℕ
  traffic : ℕ
  peak : ℕ

/-- Fixed postorder control. Retain each gate output until its
instruction ends. Count a separate raw file and result frame even
where outputs could be shared. The whole stack, including operands,
remains resident during reduction. Program and query are external. -/
def run (k : Address b) : List (Image b d w) → Stack b d w → Result b d w
  | [], s =>
    let r := seek k (s.headD [])
    ⟨r.bits,r.gates,2*Frame b d w,s.length*Frame b d w + r.gates + rowBits b d w⟩
  | z::zs,s =>
    let a := issue z (s.take (arity z))
    let c := gather a.bits
    let next := run k zs (c.bits :: s.drop (arity z))
    let g := a.gates+c.gates
    let localBits := s.length*Frame b d w + a.bits.length*rowBits b d w + Frame b d w + g
    ⟨next.answer,g+next.gates,2*(arity z+1)*Frame b d w+next.traffic,max localBits next.peak⟩

def workSpace (b d w cap : ℕ) :=
  cap*Frame b d w +
    max (Raw b d w + Frame b d w + nodeFee b d w) (rootFee b d w + rowBits b d w)

variable (e : Book b)

noncomputable def code (d w : ℕ) (ops : List (Inst b)) :=
  ops.map fun op => image (bank e d w op)

def Ready (d w : ℕ) (s : List (File b)) := ∀ t ∈ s, Fits d w (states b) t

theorem reduce_step {op : Inst b} {args : List (File b)} {xs : File b}
    (hz : Short (bank e d w op)) (ok : Ready d w args)
    (reduce : Postorder.fire op args = some xs) (chk : Local d w xs) :
    let raw := issue (image (bank e d w op)) (args.map (frame e d w))
    let c := gather raw.bits
    c.bits = frame e d w (collect xs) ∧ raw.bits.length ≤ attempts b ∧
    raw.gates + c.gates ≤ nodeFee b d w := by
  intro raw c
  have size : raw.bits.length ≤ attempts b ∧ raw.gates ≤ issueFee b d w := by
    refine issue_size _ _ ?_
    intro t ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    exact frame_length _ _ _ _
  refine ⟨gather_eq e _ xs chk (issue_live e hz ok reduce),size.1,Nat.add_le_add size.2 ?_⟩
  exact (gather_size raw.bits).2.le.trans (Nat.mul_le_mul_right _ size.1)

theorem machine {ops : List (Inst b)} {s out : List (File b)}
    (h : Postorder.Run (Local d w) cap ops s out)
    (short : ∀ op ∈ ops, Short (bank e d w op)) (valid : Ready d w s)
    (k : Address b) (last : File b) (final : out = [last]) :
    let r := run k (code e d w ops) (s.map (frame e d w))
    Fits d w (states b) last ∧ r.answer = (seek k (frame e d w last)).bits ∧
    r.gates ≤ ops.length * nodeFee b d w + rootFee b d w ∧
    r.traffic = 4*ops.length*Frame b d w + 2*s.length*Frame b d w ∧
    r.peak ≤ workSpace b d w cap := by
  induction h with
  | @halt s room =>
    subst s
    have root := valid last List.mem_cons_self
    have g : (seek k (frame e d w last)).gates = rootFee b d w := by
      rw [seek_gates,frame_length]; rfl
    have fit := Nat.mul_le_mul_right (Frame b d w) room
    simp only [code,List.map_nil,List.map_cons,run,List.headD_cons,g,List.length_cons,
      List.length_nil,workSpace] at *
    exact ⟨root,trivial,by omega,by ring,by omega⟩
  | @step op args tail xs ops out reduce chk room next ih =>
    have ready : Ready d w args := fun t ht => valid _ (List.mem_append_left _ ht)
    have after : Ready d w (collect xs :: tail) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact chk.2 0
      · exact valid _ (List.mem_append_right _ ht)
    obtain ⟨eq,len,cost⟩ := reduce_step e (short _ List.mem_cons_self) ready reduce chk
    obtain ⟨root,ans,fee,time,space⟩ := ih
      (fun z hz => short z (List.mem_cons_of_mem _ hz)) after final
    have n : arity (image (bank e d w op)) = args.length :=
      (arity_image e _ _ _).trans (Postorder.fire_arity reduce)
    have m : (args.map (frame e d w)).length = args.length := List.length_map _
    have fits := Nat.mul_le_mul_right (Frame b d w) room
    have raw := Nat.mul_le_mul_right (rowBits b d w) len
    simp only [code,List.map_cons] at ans fee time space ⊢
    simp only [run,n,List.map_append,List.take_left' m,List.drop_left' m,eq,
      List.length_map,List.length_append,List.length_cons] at *
    refine ⟨root,ans,?_,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [time]
      ring
    · apply max_le _ space
      unfold workSpace Raw
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.arity_image
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.reduce_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.machine
