---
title: FinSc-Box README
---

# FinSc-Box

**Layer 1 domain-free pure hereditary multiset, nested `Box`, quadratic exchange, and time-horizon freeze-out algebra in total Idris 2.**

```text
FinSc-Box (Layer 1: Pure Nested Box, HereditaryMSet, Space n, GohBound, QuadraticTriple)
    │
    ▼
FinSc-Space (Layer 2: Geometry.{Affine, Projective} + Dynamics)
    │
    ▼
FinSc-Lens (Layer 3: External non-perturbing horizons, projective & frame readouts)
    │
    ▼
FinSc-Physics (Layer 4: Variational, GaugeSpin, Conservation -> Finite-Science shell)
```

## Modules

- [`BoxInt.idr`](src/FinScBox/BoxInt.idr) — Arbitrary-precision signed integer multiplicity scalar (`BoxInt`) with total `O(log N)` binary/Euclidean division (`tdivPosBox`, `rdivPosBox`, `divBox`, `modBox`) via stack-unwinding `divModStepPos` (zero `List` allocation, `2^512` quotient range).
- [`Interfaces.idr`](src/FinScBox/Interfaces.idr) — Coordinate interfaces (`MonoidCoord`, `GroupCoord`), constructive `SignedCoord` and `Space n`, multiplicity carriers (`BoxInt`, `SignedBit`, `MultisetBit`), split `ZeroGroup` / `MultisetWeight` / `MultisetLinear` hierarchy, and algebraic operators (`MultisetAlgebra`, `MultisetHadamard`, `MultisetOuter`).
- [`Box.idr`](src/FinScBox/Box.idr) — Height-cached zero-pruning AVL container (`Box v k`) supporting arbitrary parent-child nesting (`Box (Box v b) a`), derived transpose/diagonal/partition (`diagNested`, `partitionDiagOffNested`), Hadamard/Kronecker/composition/Laplace determinant (`det`, `detOn`), `fromSeqBox`, `filterNestedBox`, `disjointBox`, and canonical AVL/nested recognizers (`isCanonicalBox`, `isCanonicalNestedBox`).
- [`HereditaryMSet.idr`](src/FinScBox/HereditaryMSet.idr) — Recursive `HereditaryMSet c` / `PureMultiset`, `hyperOp` (`+`, `*`, `^`), bilinear caret scale separation (`scaleChildrenHMSet`, `caretNestedHMSet`), `PureMultiset` Goh spread polynumbers (`spreadZHMSet`, `gohPsiBoxUpTo`), intrinsic `GohBound`/`AnyGohBound`, `Time` horizons, `TimeStream`, Bresenham `paceStreamStep`, and `freezeStateStreamWith`/`freezeTimeStreamWith`.
- [`QuadraticExchange.idr`](src/FinScBox/QuadraticExchange.idr) — Parametric Pythagorean/Gaussian triples (`QuadraticTriple`) and conservative 2-body exchanges (`exchangeQuadraticTriple`, `exchangeQuadratic`).
- [`MultisetCodec.idr`](src/FinScBox/MultisetCodec.idr) — Total canonical base-10/bracket renderer, parser, and `Dec` text recognizer (`recognizePureMultisetText`, `decodeCanonicalMultiset`).
- [`Views.idr`](src/FinScBox/Views.idr) — Non-destructive quantum views (`AntiBoxView`, `DualChannelView`) and streaming peel-work accounting (`streamPeelWorkHMSet`, `fastPeelWorkHMSet`).
- [`BlackRedZoom.idr`](src/FinScBox/BlackRedZoom.idr) — Opposite-polarity scale shifts (`blackShift`, `redShift`) and invertible `zoomTime` / `zoomSpace` transformations.
- [`Lenses.idr`](src/FinScBox/Lenses.idr) — Compile-time `QTT 1` non-perturbing `PureObservation` handle (`0 same : uOut = uIn`) and passive `ExternalLens`.

## Building & Installing

```bash
cd FinSc-Box
idris2 --build finsc-box.ipkg
idris2 --install finsc-box.ipkg
```

## License

Released under the MIT License.
