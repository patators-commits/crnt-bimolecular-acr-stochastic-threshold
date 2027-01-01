# Bimolecular Exclusions and `(3, 5, 3)` Witness for Coexisting `ACR` and Isolated Multistationarity, with Discrete-Molecule Stochastic Recovery

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry` in `Solution` and proof modules, `0 native_decide`) formalization of structural exclusions and basal-reaction recovery in Chemical Reaction Network Theory (`CRNT`), extending *Action Sufficiency, Resource Economy, and Distributed Intelligence* ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)) and complementing the stochastic ACR extinction analysis of Anderson, Enciso, and Johnston ([`doi:10.1098/rsif.2013.0943`](https://doi.org/10.1098/rsif.2013.0943), 2014).

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CRNT.bimolecular_acr_multistationarity_sharp_threshold`** — Rules out simultaneous Absolute Concentration Robustness (`HasACR`) and isolated positive multistationarity (`IsFiniteMulti`) for all bimolecular mass-action networks (`∑ i, y c i ≤ 2`) of stoichiometric rank `≤ 1` and for all `2`-species bimolecular networks, and establishes existence via a witness network of size `3` species, `5` complexes, and `3` reactions exhibiting `HasACR` with isolated positive multistationarity (as internal proof-witness details beyond the existentially quantified theorem statement, `CrntBimolecularAcr.Core` uses ACR setpoint `x₀ = 1` and positive equilibria `(1, 2, 1/2)` and `(1, 1/2, 2)` in `x₁ + x₂ = 5/2`).
2. **`SF.stochastic_acr_extinction_and_basal_floor_recovery`** — For the Shinar–Feinberg motif (`A + B → 2B`, `B → A`), proves deterministic ACR (`x₀ = l/k`) with a unique positive steady state in each conservation class `T > l/k`; for the uniformized discrete-molecule Markov operator `P k l e` on `M` molecules (which preserves stationary laws and the sign of the generator drift while dividing generator drift by the positive uniformization scale `scale k l e M`), proves unique boundary stationarity (`p 0 = 1`) and explicit one-step Lyapunov drift `tau k l M` at `e = 0` (complementing Anderson, Enciso & Johnston 2014), and proves unique strictly positive reversible stationary recovery `law k l e M` under any basal reaction rate `e > 0` (`A → B`) with an explicit `O(1/M)` bound on the absolute difference `|mean (law k l e M) - l/k|` between the stationary expected `A` count and `l/k` for fixed positive rates `k, l, e > 0`.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
