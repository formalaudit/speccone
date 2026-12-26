# External Mathlib checks

The unit here is a tracked Lean file at one fixed commit. The question is whether a file directly uses a proof placeholder, new axiom or trusted computing primitive. The 10 positive files contain 79 direct `sorry` uses in challenge or specification code. They are intentional inputs to the measurement.

| Measure | 1.1.0 | 1.2.0 |
|---|---:|---:|
| Library files with a false S0 error | 1/1,010 | 0/1,010 |
| Library files falsely rejected without a contract | 0/1,010 | 0/1,010 |
| Full-tree negatives with a false S0 error | 2/1,031 | 0/1,031 |
| Full-tree negatives falsely rejected without a contract | 2/1,031 | 0/1,031 |
| Positive files found by each check | 10/10 | 10/10 |
| Subtype separators flagged as division | 16 | 0 |
| Nonzero decimals flagged as literal zero | 1 | 0 |

The full trees contain 1,041 files. The library scan excludes certification copies, tools, separate specification packages, challenge entry points and a parallel submission directory. It selects roots again after filtering. The gate scores each file separately. Twenty-six files exceeded the initial budget and were retried with limits of 2,000,000 characters and 1,000,000 tokens.

The direct-use labels come from a separate lexical inventory and a review of candidate lines. A quoted name, a local variable called `axioms` and a recursive meta definition account for the three distinct files misclassified in 1.1.0. A rate of 0% on these negatives describes this sample. The library subset contains no positives, so it provides no recall estimate. Neither check measures correctness of the mathematics.

## Pinned Apache-2.0 projects

| Source tree | All files | Library |
|---|---:|---:|
| [Hydrodynamical/Vlasov_Meanfield_Formalization](https://github.com/Hydrodynamical/Vlasov_Meanfield_Formalization/tree/16d4353f73474cc06be21643f7a9c163eb77a138) | 19 | 9 |
| [ericlisg/erdos-593-1177-lean](https://github.com/ericlisg/erdos-593-1177-lean/tree/5dcb6e4906df03f2e4294b21be73b55db7736f5a) | 65 | 64 |
| [frenzymath/Archon-FirstProof-Results](https://github.com/frenzymath/Archon-FirstProof-Results/tree/35550f2bc0a58289bbe2342a64f10a46ada0f52f) | 28 | 28 |
| [google-deepmind/formal-quantum-computation](https://github.com/google-deepmind/formal-quantum-computation/tree/489edc7039aa4cdded53724b39ea90e33d2c88b4) | 67 | 58 |
| [gvconly/efunctions-lean](https://github.com/gvconly/efunctions-lean/tree/fb06aa4171459cd7ba8cc5e76a6dcaf610cffa09) | 132 | 131 |
| [hongjin-he/erdos-lean](https://github.com/hongjin-he/erdos-lean/tree/efede9693a3192e324bc092e5510f16a2aff1804) | 217 | 217 |
| [madoka-wizard/whitehead-conjecture](https://github.com/madoka-wizard/whitehead-conjecture/tree/0f0d9d3b44e71c25cb39fe931a04236a1318f486) | 361 | 358 |
| [roos-j/lean-superorthogonality](https://github.com/roos-j/lean-superorthogonality/tree/41676a6c1f00c2fe6f51d885f2e8081523a86df7) | 8 | 8 |
| [shengtongz/lovasz-opus](https://github.com/shengtongz/lovasz-opus/tree/ee0085ddec79996279c7b52044659032e5cf8431) | 52 | 51 |
| [vltanh/lean4-moving-sofa](https://github.com/vltanh/lean4-moving-sofa/tree/f219a341e0ae7aad35190429e884c3be66daa302) | 92 | 86 |

The [regression tests](../tests/test_wild_mathlib_regressions.py) use small original examples, including negative controls for actual holes, zero denominators, changed cardinalities and shadowed variables.
