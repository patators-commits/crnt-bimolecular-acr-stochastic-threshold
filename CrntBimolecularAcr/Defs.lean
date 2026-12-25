module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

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
