import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk092 : List (Fin 1291) := [920, 921, 922, 923, 924, 925, 926, 927, 928, 929]
theorem keyChunk092_pass : keyChunk092.all keyCheck=true := by decide
#print axioms keyChunk092_pass
end Stencil90
