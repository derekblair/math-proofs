import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk093 : List (Fin 1291) := [930, 931, 932, 933, 934, 935, 936, 937, 938, 939]
theorem keyChunk093_pass : keyChunk093.all keyCheck=true := by decide
#print axioms keyChunk093_pass
end Stencil90
