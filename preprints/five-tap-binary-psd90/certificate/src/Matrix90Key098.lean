import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk098 : List (Fin 1291) := [980, 981, 982, 983, 984, 985, 986, 987, 988, 989]
theorem keyChunk098_pass : keyChunk098.all keyCheck=true := by decide
#print axioms keyChunk098_pass
end Stencil90
