import Init.Omega

namespace Permit
theorem exact_encoding_injective {State : Type} {n : Nat}
    (encode : (Fin n → Bool) → State)
    (query : State → Fin n → Bool)
    (correct : ∀ s i, query (encode s) i = s i) :
    Function.Injective encode := by
  intro a b same
  funext i
  calc
    a i = query (encode a) i := (correct a i).symm
    _ = query (encode b) i := by rw [same]
    _ = b i := correct b i

theorem cache_update {initial opened sent : Nat}
    (h : opened ≤ initial + sent) :
    initial + sent - opened + opened = initial + sent := by omega

def siblings (h k : Nat) : Nat := ((List.range h).map (fun d => min (2^d) k)).sum
def cache (h k : Nat) : Nat := 1+siblings h k-k
example : siblings 10 512 = 1023 := rfl
example : siblings 10 1024 = 1023 := rfl
example : cache 10 512 = 512 := rfl
example : 1024*3309 = 3388416 := rfl
example : 3309+64+1024*640 = 658733 := rfl
example : 3309+64+1023*64 = 68845 := rfl
example : 3309+32*64+1024*320 = 333037 := rfl
example : 512*64 = 32768 := rfl

#print axioms exact_encoding_injective
#print axioms cache_update
end Permit
