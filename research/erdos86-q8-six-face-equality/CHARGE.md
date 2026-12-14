# A square charge rules out four retained repair edges

Use the setting of the six-face equality theorem: E=41, the six-face A contains 27 marked squares, and toggling a seven-edge subset R of A changes G to an odd-square graph H. Write t=|R∩E(G)|.

Count incidences of R with internal squares of A. Each edge is in five, for 35 total; 27 squares have odd incidence. If c_i is the number with exactly i edges of R, then 35−27=2c_2+2c_3+4c_4. Therefore at most four internal squares contain two or more repair edges. No exterior square contains two, because all repair edges are in A.

For each e=uv in R∩E(G), the edge e is absent from H. For any of the seven perpendicular directions with both side edges retained in H, the opposite edge of its square must also be in H by oddness. Consequently e is the unique missing H edge of at least max(0,d_H(u)+d_H(v)−7) squares. Each such square must contain a repair edge of H that gets deleted in G, since merely adding e would produce a 4-cycle. Hence it contains both types of repair edge and can be charged at most once, to its unique missing H edge. The sum of these lower bounds over R∩E(G) is at most four. When t=7 there is no deleted repair edge, so in fact each retained repair edge has d_H(u)+d_H(v)≤7.

If t=4, the signed second-moment identity gives parity-side penalty 3t−11=1 on both sides in H. Every H vertex then has degree at least four and each parity side has at most one degree-four vertex. Each of the four retained repair edges makes a charge of at least one, with equality only when both endpoint degrees are four. A simple graph contains at most one edge between those two degree-four vertices, so the required charge is at least seven, a contradiction.

Thus t≥5 in this equality slice. The 189,551 surviving ordered marginal degree-profile pairs from the previous relaxation are unchanged when t=4 is removed, since any pair admitted through that branch also admits another t in the relaxation. The obstruction is to actual repair structure; it is not a full E=41 exclusion.
