import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk083 : List (Fin 1291) := [830, 831, 832, 833, 834, 835, 836, 837, 838, 839]
theorem keyChunk083_pass : keyChunk083.all keyCheck=true := by decide
#print axioms keyChunk083_pass
end Stencil90
