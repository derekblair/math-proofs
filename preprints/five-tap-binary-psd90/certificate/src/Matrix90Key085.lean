import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk085 : List (Fin 1291) := [850, 851, 852, 853, 854, 855, 856, 857, 858, 859]
theorem keyChunk085_pass : keyChunk085.all keyCheck=true := by decide
#print axioms keyChunk085_pass
end Stencil90
