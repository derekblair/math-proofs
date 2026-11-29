# Ordinary Lean check of the 160-endpoint terminal intersection

Every endpoint mask contains, after an S4 relabeling if needed, one
of 22 minimal masks. The 22 minima have 348 distinct labeled images
under S4, computed by the same independently checked coordinate map
as the corrected vertical-terminal replay. The ordinary Lean file
checks all 160 chosen subset certificates and all 22×348=7656
canonical-minimum versus labeled-minimum intersections. Apply the
inverse common relabeling to fix one minimum, so these checks imply
intersection of any two labeled endpoints. This overlay verifies the
finite terminal implication, not the 586 million endpoint-generation
steps or the graph-to-profile proof.

To reproduce, run the Python generator on V-ENDPOINTS.txt and
compare VPair.lean, then run ordinary Lean. The generator, terminal
table and independent coordinate-permutation module accompany this
archive. No native_decide or admitted declarations are used.
