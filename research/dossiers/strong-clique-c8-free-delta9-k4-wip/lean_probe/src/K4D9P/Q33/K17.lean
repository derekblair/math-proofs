module

public import K4D9P.QHV
import K4D9P.Q33.R

/-! e(Q) = 17: QH cores 0 (relabelled canonical cores) (U-free CoreQ copy of K4D9P.L43.E17.K0 for cell (3,3), made by sed from the gen_link9.py output; native, Neon review pending). -/

@[expose] public section
namespace K4D9P.Q33.K17
open K4D9C K4D9P K4D9P.Cell43

universe u

theorem ok : ∀ c ∈ ([44336, 44584, 52760, 46256, 52016, 46628, 54804, 87564, 58024, 73256, 58520, 85272, 73008, 53936, 86448, 91404, 58148, 58644, 84776, 63394, 63378, 116234] : List Nat), CoreQ.{u} 5 c :=
  List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 2, 1, 4, 3, 6, 5] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 2, 3, 4, 6, 5] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 3, 1, 6, 2, 5, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 3, 1, 4, 2, 6, 5] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 3, 1, 5, 2, 6, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 3, 2, 4, 6, 5] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 2, 1, 6, 3, 5, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 2, 1, 3, 6, 5, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 2, 3, 5, 6, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 2, 4, 3, 6, 5] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 3, 2, 6, 5, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 3, 2, 6, 1, 5, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 2, 1, 3, 4, 6, 5] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 2, 1, 5, 3, 6, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 2, 1, 3, 5, 6, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 2, 6, 3, 5, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 3, 2, 5, 6, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 1, 2, 3, 6, 5, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 3, 2, 5, 1, 6, 4] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q4 [1, 0, 2, 3, 4, 5, 6] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q4 [0, 2, 1, 6, 5, 4, 3] (by decide +kernel), List.forall_mem_cons.2 ⟨CoreQ.relabel K4D9P.Q33.R.q0 [0, 6, 1, 3, 2, 5, 4] (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end K4D9P.Q33.K17
end
