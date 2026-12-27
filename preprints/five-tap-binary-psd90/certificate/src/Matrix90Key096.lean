import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk096 : List (Fin 1291) := [960, 961, 962, 963, 964, 965, 966, 967, 968, 969]
theorem keyChunk096_pass : keyChunk096.all keyCheck=true := by decide
#print axioms keyChunk096_pass
end Stencil90
