---
title: FinSc-Box README
---

# FinSc-Box

**Layer 1 domain-free pure hereditary multiset, nested `Box`, integer polynumber, and quadratic exchange algebra in total Idris 2.**

```text
FinSc-Box (Layer 1: Pure Nested Box, RecBox, PolyNumber, Space n, QuadraticTriple)
    │
    ▼
FinSc-SpaceTime (Layer 2: Time.{Horizon, Stream}, Geometry.{Affine, Projective, GohSpread} + Dynamics)
    │
    ▼
FinSc-Lens (Layer 3: ExternalLens, horizons, projective & frame readouts)
    │
    ▼
FinSc-Physics (Layer 4: Variational, GaugeSpin, Conservation -> Finite-Science shell)
```

## Modules

- [`BoxInt.idr`](src/FinScBox/BoxInt.idr) — Arbitrary-precision signed integer multiplicity scalar (`BoxInt`) with total `O(log N)` binary/Euclidean division (`tdivPosBox`, `rdivPosBox`, `divBox`, `modBox`) via stack-unwinding `divModStepPos` (zero `List` allocation, `2^512` quotient range).
- [`Interfaces.idr`](src/FinScBox/Interfaces.idr) — Coordinate interfaces (`MonoidCoord`, `GroupCoord`), constructive `SignedCoord` and `Space n`, multiplicity carriers (`BoxInt`, `SignedBit`, `MultisetBit`), split `ZeroGroup` / `MultisetWeight` / `MultisetLinear` hierarchy, algebraic operators (`MultisetAlgebra`, `MultisetHadamard`, `MultisetOuter`), and the `QTT 1` read-only witness `PureObservation`.
- [`Box.idr`](src/FinScBox/Box.idr) — Height-cached zero-pruning AVL container (`Box v k`) supporting arbitrary parent-child nesting (`Box (Box v b) a`), derived transpose/diagonal/partition (`diagNested`, `partitionDiagOffNested`), Hadamard/Kronecker/composition/Laplace determinant (`det`, `detOn`), `fromSeqBox`, `filterNestedBox`, `disjointBox`, and canonical AVL/nested recognizers (`isCanonicalBox`, `isCanonicalNestedBox`).
- [`RecBox.idr`](src/FinScBox/RecBox.idr) — Recursive `RecBox c` / `RecBox BoxInt`, `hyperOp` (`+`, `*`, `^`), bilinear caret scale separation (`scaleChildrenRecBox`, `caretNestedRecBox`), `SupportStats`, and pure structural shifts (`blackShift`, `redShift`, `shiftKeysRecBox`, `shiftDepthRecBox`).
- [`PolyNumber.idr`](src/FinScBox/PolyNumber.idr) — Univariate integer polynumbers (`PolyNumber = RecBox BoxInt`), Sterling recognition (`isPolyNumber`, `recognizePolyNumber`, `toPolyNumber`), and general calculus (`polyX`, `derivePoly`, `divExactPoly`, `evalPolyAt`, `evalHomogPoly`).
- [`QuadraticExchange.idr`](src/FinScBox/QuadraticExchange.idr) — Parametric Pythagorean/Gaussian triples (`QuadraticTriple`) and conservative 2-body exchanges (`exchangeQuadraticTriple`, `exchangeQuadratic`).
- [`MultisetCodec.idr`](src/FinScBox/MultisetCodec.idr) — Total canonical base-10/bracket renderer, parser, and `Dec` text recognizer (`recognizeRecBoxText`, `decodeCanonicalRecBox`).
- [`Views.idr`](src/FinScBox/Views.idr) — Non-destructive quantum views (`AntiBoxView`, `DualChannelView`) and streaming peel-work accounting (`streamPeelWorkRecBox`, `fastPeelWorkRecBox`).

## Building & Installing

```bash
cd FinSc-Box
idris2 --build finsc-box.ipkg
idris2 --install finsc-box.ipkg
```

## License

Released under the MIT License.
