---
title: FinSc-Box README
---

# FinSc-Box

**Layer 1 domain-free pure hereditary multiset, nested `Box`, integer polynumber, and quadratic exchange algebra in total Idris 2.**

```text
FinSc-Box (Layer 1: Pure Nested Box, RecBox, PolyNumber + Goh divisors, Space n, QuadraticTriple)
    │
    ▼
FinSc-SpaceTime (Layer 2: Time.{Horizon, Stream}, Geometry.{Affine, Projective} + 4-Channel Dynamics)
    ├──▶ FinSc-Physics (Operator Kernel) ──▶ FinSc-Action-Dynamics (91 Laws & Catalog)
    └──▶ FinSc-Lens (ExternalLens, Horizons, Readouts & Universe Lab)
```

## Modules

- [`BoxInt.idr`](src/FinScBox/BoxInt.idr) — Arbitrary-precision signed integer multiplicity scalar (`BoxInt`) with total `O(log N)` binary/Euclidean division (`tdivPosBox`, `rdivPosBox`, `divBox`, `modBox`) via stack-unwinding `divModStepPos` (zero `List` allocation, `2^512` quotient range).
- [`Interfaces.idr`](src/FinScBox/Interfaces.idr) — Coordinate interfaces (`MonoidCoord`, `GroupCoord`), multiplicity carriers (`BoxInt`, `SignedBit`, `MultisetBit`), `ZeroGroup` / `MultisetWeight` / `MultisetAlgebra` hierarchy (`peelQuantum`, `.*.`, `<.>`), `MultisetOuter`, and total power/iteration helpers (`powWith`, `iterateN`, `powMonoid`).
- [`Coord.idr`](src/FinScBox/Coord.idr) — Constructive signed integer coordinate (`SignedCoord` with `addSignedAssoc` / `addSignedInvLaw` proofs) and fixed-dimension `Space n` coordinate algebra.
- [`Box.idr`](src/FinScBox/Box.idr) — Height-cached zero-pruning AVL container (`Box v k`) with single-level algebraic operations, `fromSeqBox`, `disjointBox`, `unitStencilBox`, and canonical AVL recognizers (`isCanonicalBox`, `recognizeBy`, `toSubsetBy`).
- [`NestedBox.idr`](src/FinScBox/NestedBox.idr) — Rank-2 parent-child nested `Box (Box v b) a` operator algebra: `tensorNested` (`><`), `transposeNested`, `composeNested`, `actNestedR`, `contractRNested` / `contractLNested`, `diagNested` / `offDiagNested` / `partitionDiagOffNested`, `kroneckerNested`, `shiftConvolveNested`, `det` / `detOn`, `setMirroredEdge`, `planarBlockOn` / `adjugateOn`, `coupledQuatUnits`, `filterNestedBox`, and `isCanonicalNestedBox`.
- [`RecBox.idr`](src/FinScBox/RecBox.idr) — Recursive `RecBox c` / `RecBox BoxInt`, `hyperOp` (`+`, `*`, `^`), bilinear caret scale separation (`scaleChildrenRecBox`, `caretNestedRecBox`), `SupportStats`, and pure structural shifts (`blackShift`, `redShift`, `shiftKeysRecBox`, `shiftDepthRecBox`).
- [`PolyNumber.idr`](src/FinScBox/PolyNumber.idr) — Univariate/multivariate integer polynumbers (`PolyNumber = RecBox BoxInt`, `polyVar`), Sterling recognition (`isPolyNumber`, `recognizePolyNumber`, `toPolyNumber`), general calculus (`polyX`, `derivePoly`, `divExactPoly`, `evalPolyAt`, `evalHomogPoly`), and Cigler–Herbig Goh spread divisor factorization (`spreadZ`, `gohDivisorBox`, `gohPsiFactor`, `gohDivisorFactors`).
- [`QuadraticExchange.idr`](src/FinScBox/QuadraticExchange.idr) — Parametric Pythagorean/Gaussian triples (`QuadraticTriple`) and conservative 2-body exchanges (`exchangeQuadraticTriple`, `exchangeQuadratic`).
- [`MultisetCodec.idr`](src/FinScBox/MultisetCodec.idr) — Total canonical base-10/bracket renderer, parser, and `Dec` text recognizer (`recognizeRecBoxText`, `decodeCanonicalRecBox`).
- [`Views.idr`](src/FinScBox/Views.idr) — Non-destructive quantum & linear views (`AntiBoxView`, `DualChannelView`, `PureObservation` / `observePure`) and streaming peel-work accounting (`streamPeelWorkRecBox`, `fastPeelWorkRecBox`).

## Building & Installing

```bash
cd FinSc-Box
idris2 --build finsc-box.ipkg
idris2 --install finsc-box.ipkg
```

## License

Released under the MIT License.
