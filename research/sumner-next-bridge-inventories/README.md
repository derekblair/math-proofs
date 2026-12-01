# Exact finite inventories and additional branch lemmas

- [Mixed stars](MIXED-STAR.md) characterizes every obstruction at the tight host order and bypasses the obstruction in the larger companion tree, for all three marked root roles and either global orientation.
- [Signed capacity](SIGNED-HALL.md) gives a sufficient leaf-extension criterion for regular hosts.
- [Finite inventories](FINITE-INVENTORIES.md) gives exact counts for the next finite bridges. It establishes neither the full order-26 embedding theorem nor the deficit-16 embedding theorem.

Reproduce the exact finite inventory using Node.js:

```sh
sha256sum -c SOURCE.sha256
node finite-inventories.js > replay.log
cmp replay.log FINITE-INVENTORIES.log
```

The geometric lemmas are written proofs, not end-to-end Lean verified. No priority claim.
