# Rank three LP algebras

Code and data for _Exchange polytopes of rank three Laurent phenomenon algebras_.

The [catalogue](proof/catalogue.json) lists all 254 combinatorial types, their vertex–facet incidences, and seeds realising them. The largest type, `S245`, has 90 clusters. [View the polytopes in 3D](https://oliverdaisey.github.io/code/).

See [Computational verification in SageMath](COMPUTATIONS.md) for the algorithms, data formats, and a worked example tracing component 545 to `S245`.

## Reproduction

The main calculation requires [SageMath](https://www.sagemath.org/). It was tested on Linux with SageMath 10.1.beta1 and Python 3.10. The repository includes [LPASeed](sage-check/vendor/lp_algebra_seed.py) and all input data.

From the repository root, with Python assertions enabled, run

```sh
sage -python sage-check/verify.py --save
```

This script enumerates the decorated states of Section 6, verifies the explicit seeds, and matches all 559 positive components. A successful run ends with `Sage verification passed.` The `--save` option keeps `flags.csv` and `orbits.csv` in `sage-check/output/`. Omit it to run the same checks without keeping the tables.

The inputs are the [seeds](proof/seeds.jsonl), [irreducibility certificates](proof/lines.jsonl), [catalogue](proof/catalogue.json), and [rational coordinates](proof/rational-coordinates.json).
