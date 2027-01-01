// Structural subfamilies of the 18/34 inputs, independent of numbering.
static bool extreme(const Graph& core) {
    int twos = 0, sixes = 0;
    for (Mask row : core) {
        twos += size(row)==2;
        sixes += size(row)==6;
    }
    return twos>=3 || sixes>=2;
}
