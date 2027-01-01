module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Bimolecular Exclusions and `(3, 5, 3)` Witness for Coexisting ACR and Isolated Multistationarity, with Discrete-Molecule Stochastic Recovery

Standalone formal verification surface establishing:
1. **`CRNT.bimolecular_acr_multistationarity_sharp_threshold`**: rules out simultaneous Absolute
   Concentration Robustness (`HasACR`) and isolated positive multistationarity (`IsFiniteMulti`)
   for mass-action bimolecular chemical reaction networks (`∑ i, y c i ≤ 2`) of stoichiometric rank
   `≤ 1` and for `2`-species bimolecular networks, and establishes existence via a witness network
   of size `3` species, `5` complexes, and `3` reactions exhibiting `HasACR` together with isolated
   positive multistationarity (in the internal proof witness beyond the existentially quantified
   theorem statement, `x₀ = 1` is the ACR value and `(1, 2, 1/2)` and `(1, 1/2, 2)` are the
   isolated positive equilibria in the class `x₁ + x₂ = 5/2`).
2. **`SF.stochastic_acr_extinction_and_basal_floor_recovery`**: formalizes the Shinar--Feinberg
   `2`-species ACR motif (`A + B → 2B`, `B → A`), proving deterministic ACR at `x₀ = l / k` and a
   unique positive steady state in each conservation class with `T > l / k`, unique boundary
   stationarity on `M` molecules at basal rate `e = 0` (`Stationary k l 0 p ↔ p 0 = 1 ∧ ∀ i > 0, p i = 0`)
   with explicit one-step uniformized Lyapunov supermartingale drift `P k l 0 (tau k l M) i + 1 ≤ tau k l M i`
   (where `P k l e f - f` equals the continuous-time generator drift divided by the positive
   uniformization scale `scale k l e M`), and unique strictly positive reversible stationary
   recovery `law k l e M` under any positive basal reaction rate `e > 0` (`A → B`) with an explicit
   `O(1 / M)` bound on the absolute difference `|mean (law k l e M) - l / k|` between the stationary
   expected `A` count and `l / k` for fixed positive rates `k, l, e > 0`.
-/

noncomputable section
open Finset Filter Set Module
open scoped BigOperators Topology

namespace CRNT

structure CRN (S C R : ℕ) where
  y : Fin C → Fin S → ℕ
  src : Fin R → Fin C
  tgt : Fin R → Fin C
  k : Fin R → ℝ
  pos : ∀ r, 0 < k r
  bimol : ∀ c, ∑ i, y c i ≤ 2

variable {S C R : ℕ}

abbrev State (S : ℕ) := Fin S → ℝ

def vec (N : CRN S C R) (r : Fin R) : State S :=
  fun i => (N.y (N.tgt r) i : ℝ) - N.y (N.src r) i

def flux (N : CRN S C R) (x : State S) (r : Fin R) :=
  N.k r * ∏ i, x i ^ N.y (N.src r) i

def rateVec (N : CRN S C R) (x : State S) : State S :=
  ∑ r, flux N x r • vec N r

def W (N : CRN S C R) :=
  Submodule.span ℝ (Set.range (vec N))

def StoichEquiv (N : CRN S C R) (x y : State S) :=
  x - y ∈ W N

def PositiveSteadyState (N : CRN S C R) (x : State S) :=
  (∀ i, 0 < x i) ∧ rateVec N x = 0

def HasACR (N : CRN S C R) (i : Fin S) :=
  (∃ x, PositiveSteadyState N x) ∧
  ∀ x y, PositiveSteadyState N x →
    PositiveSteadyState N y → x i = y i

def IsMultistationary (N : CRN S C R) :=
  ∃ x y, PositiveSteadyState N x ∧ PositiveSteadyState N y ∧
    x ≠ y ∧ StoichEquiv N x y

def IsFiniteMulti (N : CRN S C R) :=
  ∃ x y, PositiveSteadyState N x ∧ PositiveSteadyState N y ∧
    x ≠ y ∧ StoichEquiv N x y ∧
    Set.Finite {z | PositiveSteadyState N z ∧ StoichEquiv N x z}

end CRNT

namespace SF

open CRNT

def sfY : Fin 4 → Fin 2 → ℕ := ![![1, 1], ![0, 2], ![0, 1], ![1, 0]]
def sfSrc : Fin 2 → Fin 4 := ![0, 2]
def sfTgt : Fin 2 → Fin 4 := ![1, 3]

abbrev Count (M : ℕ) := Fin (M+1)

variable {M : ℕ}

def A (i : Count M) : ℝ := (M : ℝ) - i.val

def birth (k e : ℝ) (i : Count M) : ℝ :=
  (k * i.val + e) * A i

def death (l : ℝ) (i : Count M) : ℝ := l * i.val

def scale (k l e : ℝ) (M : ℕ) : ℝ :=
  (k * M + e + l) * M + 1

def up (i : Count M) : Count M :=
  ⟨min (i.val+1) M, Nat.lt_succ_of_le (Nat.min_le_right (i.val+1) M)⟩

def down (i : Count M) : Count M :=
  ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

def P (k l e : ℝ) (f : Count M → ℝ) (i : Count M) : ℝ :=
  f i + (birth k e i * (f (up i) - f i) +
    death l i * (f (down i) - f i)) / scale k l e M

def Stationary (k l e : ℝ) (p : Count M → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
  ∀ f : Count M → ℝ, ∑ i, p i * P k l e f i = ∑ i, p i * f i

def DB (k l e : ℝ) (p : Count M → ℝ) : Prop :=
  ∀ i : Fin M, p i.castSucc * birth k e i.castSucc =
    p i.succ * death l i.succ

def tau (k l : ℝ) (M : ℕ) (i : Count M) : ℝ :=
  let q := 1 + (k * M + scale k l 0 M) / l
  q ^ M - q ^ (M - i.val)

def wM (a h : ℝ) (M n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n,
    ((j : ℝ)+h) * ((M : ℝ)-j) / (a*(j+1))

def weight (k l e : ℝ) (i : Count M) :=
  wM (l/k) (e/k) M i.val

def law (k l e : ℝ) (M : ℕ) (i : Count M) :=
  weight k l e i / ∑ j : Count M, weight k l e j

def mean (p : Count M → ℝ) := ∑ i, p i * A i

def second (p : Count M → ℝ) := ∑ i, p i * A i ^ 2

def cap (k l e : ℝ) := l/k + l/e

end SF

end

namespace CRNT

/-- Exclusions for stoichiometric rank at most one and for two-species bimolecular networks, paired
with existence of a `3`-species, `5`-complex, `3`-reaction bimolecular witness exhibiting `HasACR`
and isolated positive multistationarity (`IsFiniteMulti`). -/
theorem bimolecular_acr_multistationarity_sharp_threshold :
    (∀ {s c r} (N : CRN s c r) (i : Fin s),
      Module.finrank ℝ (W N) ≤ 1 → ¬ (HasACR N i ∧ IsFiniteMulti N)) ∧
    (∀ {c r} (N : CRN 2 c r) (i : Fin 2),
      ¬ (HasACR N i ∧ IsFiniteMulti N)) ∧
    (∃ N : CRN 3 5 3, HasACR N 0 ∧ IsFiniteMulti N) := by
  sorry

end CRNT

namespace SF

/-- Deterministic-vs-stochastic dichotomy (unique positive steady state in each class with
`T > l / k` vs boundary stationarity and uniformized Lyapunov drift at `e = 0`) and stationary
recovery with an explicit `O(1 / M)` stationary-mean error bound for `e > 0` on `M` molecules for
the Shinar--Feinberg bimolecular ACR network (`sfY`, `sfSrc`, `sfTgt`, rates `![k, l]`). -/
theorem stochastic_acr_extinction_and_basal_floor_recovery
    (k l e : ℝ) (hk : 0 < k) (hl : 0 < l) (he : 0 < e)
    (M : ℕ) (hM : 0 < M) :
    (∃ N : CRNT.CRN 2 4 2,
      N.y = sfY ∧ N.src = sfSrc ∧ N.tgt = sfTgt ∧ N.k = ![k, l] ∧
      CRNT.HasACR N 0 ∧
      ∀ T : ℝ, l/k < T → ∃! x,
        CRNT.PositiveSteadyState N x ∧ x 0 + x 1 = T) ∧
    (∀ p : Count M → ℝ, Stationary k l 0 p ↔
      p 0 = 1 ∧ ∀ i, 0 < i.val → p i = 0) ∧
    (tau k l M 0 = 0 ∧ (∀ i, 0 ≤ tau k l M i) ∧
      ∀ i : Count M, 0 < i.val →
        P k l 0 (tau k l M) i + 1 ≤ tau k l M i) ∧
    (∀ i, 0 < law k l e M i) ∧ DB k l e (law k l e M) ∧
    (∀ p : Count M → ℝ, Stationary k l e p ↔ p = law k l e M) ∧
    |mean (law k l e M) - l/k| ≤
      cap k l e * (cap k l e + 1 + (e+l)/k) / M := by
  sorry

end SF
