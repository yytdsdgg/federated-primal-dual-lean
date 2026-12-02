# Lean proofs for federated primal–dual optimization

This repository accompanies *A Byzantine-Robust Primal–Dual Method for Federated Optimization on Embedded Manifolds*. It contains machine-checked components of the analysis in Lean 4.

## Main results covered

- [Riemannian client descent](Convergence/RiemannianClientDescent.lean) relates a projected tangent step to the change in the client objective. [Endpoint reset](Convergence/EndpointResetBound.lean) treats the change in the augmented block at the multiplier update.
- [Broadcast gradient identity](Convergence/BroadcastGradientIdentity.lean) combines the server and first client optimality equations at a common broadcast. [Honest report dispersion](Convergence/HonestReportDispersion.lean) bounds the contribution of honest-client variation.
- [Intrinsic stationarity](Convergence/IntrinsicStationarity.lean) studies the retracted residual and its relation to the composite objective. [Moreau estimates](Convergence/MoreauBounds.lean) give the scalar bounds for the entrywise one-norm.
- [Finite-horizon bounds](Convergence/MoreauBudget.lean) derive a weighted residual bound and sufficient round counts from the stated one-round inequalities. The paper supplies the geometric hypotheses, sampling arguments and their application to the algorithm.

The comparison results for earlier endpoint and local models use separate assumptions. Their formalizations include [endpoint geometry](Convergence/EndpointGeometry.lean), the [circle example](Convergence/CircleMinVar.lean), [local dynamics](Convergence/RobustLocalDynamics.lean) and the [local recurrence](Convergence/RobustRecurrence.lean). Each Lean theorem gives its precise hypotheses. [All module imports](Convergence.lean)

## Build

Install [elan](https://github.com/leanprover/elan) and Git. In a clone of this repository, run

```sh
lake exe cache get
lake build
```

The project pins Lean 4.19.0 in `lean-toolchain` and the mathlib revision in `lake-manifest.json`. The first command downloads mathlib's precompiled dependencies. The second checks the proof modules imported by `Convergence.lean`.
