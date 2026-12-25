# Sharp Bimolecular Thresholds for Biochemical Homeostasis (`ACR`) with Isolated Multistationarity and Discrete-Molecule Stochastic Recovery

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of minimal structural and molecular action-sufficiency thresholds in Chemical Reaction Network Theory (`CRNT`), extending *Action Sufficiency, Resource Economy, and Distributed Intelligence* ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)).

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CRNT.bimolecular_acr_multistationarity_sharp_threshold`** — Proves that no bimolecular mass-action network (`∑ i, y c i ≤ 2`) with stoichiometric rank `≤ 1` or with `2` species can simultaneously exhibit Absolute Concentration Robustness (`HasACR`) and isolated positive multistationarity (`IsFiniteMulti`), while constructing an explicit `(3 species, 5 complexes, 3 reactions)` bimolecular witness with `HasACR` at `x₀ = 1` and isolated bistable steady states `(1, 2, 1/2)` and `(1, 1/2, 2)`.
2. **`SF.stochastic_acr_extinction_and_basal_floor_recovery`** — Proves deterministic ACR (`x₀ = l/k`) for the Shinar–Feinberg motif (`A + B → 2B`, `B → A`), complete discrete-molecule stochastic extinction at basal rate `e = 0` on `M` molecules with strict Lyapunov drift `tau`, and unique strictly positive stationary recovery `law k l e M` under any basal floor `e > 0` (`A → B`) with explicit `O(1/M)` mean concentration around `l/k`.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
