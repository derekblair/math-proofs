# Exact directed TSP with a supplied structured core

- [One additive type](additive-core-tsp.md): polynomial space, (O^*(1.85^n)) at 90% core.
- [Independent row and column types](block-additive-core-tsp.md): arbitrary signed binary weights elsewhere; polynomial space for fixed type counts, (O^*(1.995^n)) at 90% core with up to eight types on each side.

Each report includes an integer reference implementation, independent exact tests, and supporting Lean checks. Neither gives these bounds for arbitrary directed TSP.
